# An UNREACHED aspect's class definitions are never forced by the graph read (README: class content is
# "evaluated only when the consuming NixOS evaluation imports it").
#
# The hazard: `graphCore`'s walk read every key of every aspect, class keys included, and reading a
# `deferredModule` class option merges its definitions, which forces each definition to WHNF. An
# aspect no node reaches, whose class value is a `throw` (or an `import`, or a costly expression),
# then aborted every `graphFacts` reader, and through it gen-delivery's `project`. The walk now skips
# class-category keys INSIDE an aspect (`walk.nix` `walkSkipping`): a class key's value holds neither
# a nested aspect nor a guard leaf, so the node set is unchanged. Channel and facet keys are skipped
# the same way (`declared-key-walk.nix`).
#
# The skip applies below the top level only: the registry's own keys are aspect NAMES, so an aspect
# named like a class key is still a node (`test-aspect-named-like-a-class-key-is-a-node`).
{
  lib,
  mkSchemaEval,
  aspects,
  ...
}:
let
  ks = {
    nixos = {
      category = "class";
    };
    src = {
      category = "class";
    };
  };
  factsOf =
    modules:
    aspects.graphFacts { keySemantics = ks; }
      (mkSchemaEval {
        fixtureKeySemantics = ks;
        inherit modules;
      }).config.aspects;

  # The gating fixture: `igloo` carries content; `unrelated`'s only class value throws at WHNF.
  poisonEval = mkSchemaEval {
    fixtureKeySemantics = ks;
    modules = [
      {
        config.aspects.igloo.src.my-data = "hello";
        config.aspects.igloo.nixos = { };
        config.aspects.unrelated.src = throw "POISON-WHNF";
      }
    ];
  };
  poisonFacts = aspects.graphFacts { keySemantics = ks; } poisonEval.config.aspects;
  poisonRead = builtins.tryEval (
    builtins.deepSeq poisonFacts.nodes (builtins.attrNames poisonFacts.nodeData)
  );

  # A tree with nested aspects, class content at both depths and guard leaves, read with the class
  # keys DECLARED (skipped) and with an empty cnf (no class key, so nothing skipped).
  hostGuard = aspects.guard (aspects.pred.has "host") { nixos.networking.hostName = "h"; };
  richModules = [
    {
      config.aspects.web.nixos.networking.hostName = "w";
      config.aspects.web.child.nixos.networking.domain = "d";
      config.aspects.web.child.src.v = 1;
      config.aspects.web.g = hostGuard;
      config.aspects.web.child.deeper.g2 = hostGuard;
      config.aspects.db.src.v = 2;
    }
  ];
  richEval = mkSchemaEval {
    fixtureKeySemantics = ks;
    modules = richModules;
  };
  sorted = lib.sort (a: b: a < b);
in
{
  flake.tests.unreached-class-whnf.test-unreached-throwing-class-value-is-not-forced = {
    expr = {
      readsCleanly = poisonRead.success;
      nodes = if poisonRead.success then sorted poisonFacts.nodes else null;
      # Positive control, same fixture: the poison IS reachable when the value is read.
      poisonReachable =
        !(builtins.tryEval (builtins.seq poisonEval.config.aspects.unrelated.src null)).success;
    };
    expected = {
      readsCleanly = true;
      nodes = [
        "igloo"
        "unrelated"
      ];
      poisonReachable = true;
    };
  };

  # The top-level hazard: the registry's keys are aspect names, never content keys, so an aspect named
  # `nixos` or `src` is a node even though both names are class keys inside an aspect.
  flake.tests.unreached-class-whnf.test-aspect-named-like-a-class-key-is-a-node = {
    expr =
      sorted
        (factsOf [
          {
            config.aspects.nixos.src.v = 1;
            config.aspects.src.nixos = { };
            config.aspects.web.nixos = { };
          }
        ]).nodes;
    expected = [
      "nixos"
      "src"
      "web"
    ];
  };

  # The node set is the skip-free walk's: the same tree read with no class key declared (nothing
  # skipped) and with the class keys declared (skipped) yields one node set, and `flatten` (the walk
  # with no skip) names the same positions.
  flake.tests.unreached-class-whnf.test-skipping-class-keys-keeps-the-node-set = {
    expr =
      let
        skipped = sorted (aspects.graphFacts { keySemantics = ks; } richEval.config.aspects).nodes;
      in
      {
        inherit skipped;
        unskippedAgrees = skipped == sorted (aspects.graphFacts { } richEval.config.aspects).nodes;
        flattenAgrees = skipped == sorted (builtins.attrNames (aspects.flatten richEval.config.aspects));
      };
    expected = {
      skipped = [
        "db"
        "web"
        "web/child"
        "web/child/deeper"
        "web/child/deeper/g2"
        "web/g"
      ];
      unskippedAgrees = true;
      flattenAgrees = true;
    };
  };
}
