# The two published views over the one cnf-aware registry: `facts.registry` (G6) and
# `facts.references` (G1).
#
# `registry` is `flatten` without the misread: the walk's node entries by their container-relative walk
# key, over the walk that skips every declared key, so a declared value carrying `name` is not read as a
# node and a throwing declared value is not forced. `flatten` takes no cnf and still does both; each cell
# reads it beside the view as the control that the fixture discriminates.
#
# `references` is this library's instance of gen-prelude's `identifierOf` as data. Its verdicts are
# pinned ABSOLUTELY on the seven-case matrix, never only as "the view agrees with the include
# position": the include position reads the same binding, so a defect in the shared comparison moves
# both and a relative cell stays green (an `isCanonical` that accepts any stamp resolves `rekeyed` to
# `vz/pc` in both). The relative cell is kept as the pin that the include position reads the view.
{
  lib,
  mkSchemaEval,
  aspects,
  genMerge,
  prelude,
  ...
}:
let
  sortS = lib.sort (a: b: a < b);
  tryValue =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "REFUSED";
  ks = {
    nixos.category = "class";
    # A facet with a raw option: its merged value is the definition itself, the shape that forces.
    settings = {
      category = "facet";
      option = genMerge.mkOption {
        default = { };
        type = genMerge.types.raw;
      };
    };
    quirks.category = "channel";
  };
  cnf.keySemantics = ks;
  evalOf =
    modules:
    (mkSchemaEval {
      fixtureKeySemantics = ks;
      inherit modules;
    }).config.aspects;
  factsOf = aspects.projectionFacts cnf;

  # A name-carrying value at a declared facet and at a declared channel.
  nameTree = evalOf [
    {
      config.aspects.web = {
        settings = {
          name = "nm";
          zvolParent = "tank";
        };
        quirks.name = "q";
        nixos.networking.hostName = "w";
      };
    }
  ];
  # A throwing declared value on an included aspect that nothing reads.
  throwTree = evalOf [
    (
      { config, ... }:
      {
        config.aspects.microvm-host = {
          settings = throw "aspect-decl-fired";
          quirks = throw "channel-decl-fired";
          nixos.networking.hostName = "plain";
        };
        config.aspects.igloo.includes = [ config.aspects.microvm-host ];
      }
    )
  ];
  # An ordinary nested tree with no declared name-carrying value: here the view and `flatten` agree.
  plainTree = evalOf [
    (
      { config, ... }:
      {
        config.aspects.top = {
          nixos.marks = [ "top" ];
          deeper.wf.nixos.marks = [ "wf" ];
        };
        config.aspects.igloo.includes = [ config.aspects.top ];
      }
    )
  ];
  # A raw tree (no aspect type): a declared channel value below a name-carrying structural child.
  k3Cnf.keySemantics = {
    nixos.category = "class";
    chan.category = "channel";
  };
  k3Tree = {
    web = {
      name = "web";
      meta = {
        name = "m";
        chan = throw "k3-fired";
      };
      chan.name = "payload";
    };
  };

  # The seven-case reference matrix, and one host per include-expressible case for the include verdict.
  refTree = evalOf [
    (
      { config, ... }:
      let
        a = config.aspects;
      in
      {
        config.aspects.laptop.nixos.marks = [ "laptop" ];
        config.aspects.vz.pc.nixos.marks = [ "pc" ];
        config.aspects.h-byval.includes = [ a.laptop ];
        config.aspects.h-nested.includes = [ a.vz.pc ];
        config.aspects.h-rekeyed.includes = [ (a.laptop // { key = "vz/pc"; }) ];
        config.aspects.h-edited.includes = [ (a.laptop // { description = "edited"; }) ];
        config.aspects.h-string.includes = [ "laptop" ];
        config.aspects.h-unknown.includes = [ "nope" ];
      }
    )
  ];
  refCases = {
    byval = refTree.laptop;
    nested = refTree.vz.pc;
    rekeyed = refTree.laptop // {
      key = "vz/pc";
    };
    edited = refTree.laptop // {
      description = "edited";
    };
    stampless = {
      key = "laptop";
    };
    string = "laptop";
    unknown = "nope";
  };
  includeHostOf = {
    byval = "h-byval";
    nested = "h-nested";
    rekeyed = "h-rekeyed";
    edited = "h-edited";
    string = "h-string";
    unknown = "h-unknown";
  };
  refFacts = factsOf refTree;
  # The consumer binding: the resolver bound once per facts record.
  resolve = prelude.identifierOf refFacts.references.options refFacts.references.registry;
  viewOf = ref: tryValue refFacts.nodeIdOf.${resolve "gen-aspects.ci (published references)" ref};
  includeOf = n: tryValue (builtins.head refFacts.includesOf.${includeHostOf.${n}});
in
{
  flake.tests.published-registry-and-references = {
    test-registry-name-carrying-declared-value-is-not-a-node = {
      expr = {
        registry = sortS (builtins.attrNames (factsOf nameTree).registry);
        # Control, same tree: `flatten` reads both declared values as nodes.
        flatten = sortS (builtins.attrNames (aspects.flatten nameTree));
      };
      expected = {
        registry = [ "web" ];
        flatten = [
          "web"
          "web/quirks"
          "web/settings"
        ];
      };
    };

    test-registry-does-not-force-declared-values = {
      expr = {
        registryNames = tryValue (builtins.attrNames (factsOf throwTree).registry) != "REFUSED";
        registryEntryNames =
          tryValue (builtins.mapAttrs (_: builtins.attrNames) (factsOf throwTree).registry) != "REFUSED";
        # Controls, same tree: `flatten` forces a throwing value, and both throws are reachable.
        flattenNames = tryValue (builtins.attrNames (aspects.flatten throwTree)) != "REFUSED";
        settingsThrows = !(builtins.tryEval (builtins.seq throwTree.microvm-host.settings null)).success;
        quirksThrows = !(builtins.tryEval (builtins.seq throwTree.microvm-host.quirks null)).success;
      };
      expected = {
        registryNames = true;
        registryEntryNames = true;
        flattenNames = false;
        settingsThrows = true;
        quirksThrows = true;
      };
    };

    test-registry-is-flatten-on-an-ordinary-tree = {
      expr =
        let
          f = factsOf plainTree;
          fl = aspects.flatten plainTree;
        in
        {
          names = sortS (builtins.attrNames f.registry);
          equalNames = builtins.attrNames f.registry == builtins.attrNames fl;
          equalEntryNames =
            builtins.mapAttrs (_: builtins.attrNames) f.registry
            == builtins.mapAttrs (_: builtins.attrNames) fl;
          # One source: every registry key is a key the published key → id relation carries.
          keysInNodeIdOf = builtins.all (k: f.nodeIdOf ? ${k}) (builtins.attrNames f.registry);
        };
      expected = {
        names = [
          "igloo"
          "top"
          "top/deeper"
          "top/deeper/wf"
        ];
        equalNames = true;
        equalEntryNames = true;
        keysInNodeIdOf = true;
      };
    };

    test-registry-skips-a-declared-key-below-a-name-carrying-child = {
      expr = {
        registry = tryValue (sortS (builtins.attrNames (aspects.projectionFacts k3Cnf k3Tree).registry));
        # Control, same tree: `flatten` descends into `meta.chan` and forces its throw.
        flatten = tryValue (sortS (builtins.attrNames (aspects.flatten k3Tree)));
      };
      expected = {
        registry = [
          "web"
          "web/meta"
        ];
        flatten = "REFUSED";
      };
    };

    # ABSOLUTE verdicts on the seven-case matrix.
    test-references-absolute-verdicts = {
      expr = builtins.mapAttrs (_: viewOf) refCases;
      expected = {
        byval = "laptop";
        edited = "laptop";
        string = "laptop";
        nested = "vz/pc";
        rekeyed = "REFUSED";
        unknown = "REFUSED";
        stampless = "REFUSED";
      };
    };

    # The rebinding pin: on the six include-expressible cases the view's verdict is the include
    # position's. It cannot be the only cell: a shared defect moves both sides.
    test-references-agree-with-the-include-position = {
      expr = builtins.mapAttrs (n: _: viewOf refCases.${n} == includeOf n) includeHostOf;
      expected = builtins.mapAttrs (_: _: true) includeHostOf;
    };
  };
}
