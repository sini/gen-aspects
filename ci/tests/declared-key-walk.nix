# The graph read skips every DECLARED key inside an aspect: class, channel and facet (den-hoag-f4yqv).
#
# Two hazards the class-only skip left open, both at a declared channel or facet key:
#
# - FORCING. Reading a declared option merges it, and the merge forces each definition to WHNF. An
#   included aspect whose `settings` facet definition throws then aborted every `graphFacts` reader,
#   on a build that never reads `settings` (`test-throwing-facet-definition-is-not-forced`); a channel
#   definition did the same (`test-throwing-channel-definition-is-not-forced`).
# - MISCLASSIFICATION. The walk takes any attrset carrying `name` as a nested aspect (`walk.nix`
#   `isNestedAspect`), so a channel or facet VALUE with a `name` attribute became a node
#   (`test-name-carrying-declared-value-is-not-a-node`).
#
# A declared key is never freeform, so it never holds a nested aspect, and skipping it leaves the
# genuine node set unchanged (`test-genuine-nested-aspects-still-walk`). `flatten` takes no cnf, so it
# still visits the key; that residual is stated in `walk.nix`, not asserted here.
{
  lib,
  mkSchemaEval,
  aspects,
  genMerge,
  ...
}:
let
  ks = {
    nixos = {
      category = "class";
    };
    # A facet with a raw option: its merged value is the definition itself, the shape that forces.
    settings = {
      category = "facet";
      option = genMerge.mkOption {
        default = { };
        type = genMerge.types.raw;
      };
    };
    # A channel with the library's default option (raw passthrough).
    quirks = {
      category = "channel";
    };
  };
  evalOf =
    modules:
    mkSchemaEval {
      fixtureKeySemantics = ks;
      inherit modules;
    };
  factsOf = eval: aspects.graphFacts { keySemantics = ks; } eval.config.aspects;
  # A read that a forced throw turns into `null` rather than a crash of the suite.
  nodesOf =
    eval:
    let
      facts = factsOf eval;
      r = builtins.tryEval (builtins.deepSeq facts.nodes facts.nodes);
    in
    if r.success then lib.sort (a: b: a < b) r.value else null;

  # The gate's athrow arm (w8lug gate C1): an included aspect whose `settings` definition throws, and
  # nothing reads `settings`.
  athrowEval = evalOf [
    (
      { config, ... }:
      {
        config.aspects.microvm-host = {
          settings = throw "aspect-decl-fired";
          nixos.networking.hostName = "plain";
        };
        config.aspects.igloo.includes = [ config.aspects.microvm-host ];
      }
    )
  ];

  # The lazyw arm (125vw gate P2): the same forcing case at a declared CHANNEL key, its default raw option.
  lazywEval = evalOf [
    (
      { config, ... }:
      {
        config.aspects.attr-host = {
          quirks = throw "channel-decl-fired";
          nixos.networking.hostName = "plain";
        };
        config.aspects.igloo.includes = [ config.aspects.attr-host ];
      }
    )
  ];

  # f4yqv's arm: an attrset carrying `name` at a declared facet and at a declared channel.
  nameEval = evalOf [
    {
      config.aspects.web = {
        settings = {
          name = "nm";
          zvolParent = "tank";
        };
        quirks = {
          name = "q";
        };
        nixos.networking.hostName = "w";
      };
    }
  ];
in
{
  flake.tests.declared-key-walk.test-throwing-facet-definition-is-not-forced = {
    expr = {
      nodes = nodesOf athrowEval;
      # Positive control, same fixture: the throw IS reachable when `settings` is read.
      throwReachable =
        !(builtins.tryEval (builtins.seq athrowEval.config.aspects.microvm-host.settings null)).success;
    };
    expected = {
      nodes = [
        "igloo"
        "microvm-host"
      ];
      throwReachable = true;
    };
  };

  flake.tests.declared-key-walk.test-throwing-channel-definition-is-not-forced = {
    expr = {
      nodes = nodesOf lazywEval;
      # Positive control, same fixture: the throw IS reachable when `quirks` is read.
      throwReachable =
        !(builtins.tryEval (builtins.seq lazywEval.config.aspects.attr-host.quirks null)).success;
    };
    expected = {
      nodes = [
        "attr-host"
        "igloo"
      ];
      throwReachable = true;
    };
  };

  flake.tests.declared-key-walk.test-name-carrying-declared-value-is-not-a-node = {
    expr = {
      nodes = nodesOf nameEval;
      # Positive control, same fixture: the walk's own predicate takes both values for nested aspects,
      # so only the declared-key skip keeps them out of the node set.
      predicateFires = map (import ../../lib/walk.nix).isNestedAspect [
        nameEval.config.aspects.web.settings
        nameEval.config.aspects.web.quirks
      ];
    };
    expected = {
      nodes = [ "web" ];
      predicateFires = [
        true
        true
      ];
    };
  };

  # A declared facet that IS read still resolves, through the facts' node values.
  flake.tests.declared-key-walk.test-read-facet-still-resolves = {
    expr = (factsOf nameEval).nodeData.web.settings;
    expected = {
      name = "nm";
      zvolParent = "tank";
    };
  };

  # Genuine nested aspects (under undeclared keys) and guard leaves still walk, beside every declared
  # key, and the class key stays out of the node set as before.
  flake.tests.declared-key-walk.test-genuine-nested-aspects-still-walk = {
    expr = nodesOf (evalOf [
      {
        config.aspects.web = {
          settings.zvolParent = "tank";
          quirks = "raw";
          nixos.networking.hostName = "w";
          child.nixos.networking.domain = "d";
          child.deeper.g = aspects.guard (aspects.pred.has "host") { nixos.networking.hostName = "h"; };
        };
      }
    ]);
    expected = [
      "web"
      "web/child"
      "web/child/deeper"
      "web/child/deeper/g"
    ];
  };
}
