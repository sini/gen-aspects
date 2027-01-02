# WHAT THE GRAPH OPENS. A nested aspect is a node wherever it stands, under `description` too, which is read as text
# only where it is no set.
#
# The `present-limit` cells pin what this version refuses and nixpkgs and the earlier main serve. A limit is not a
# rule: the refusal is there to be lifted. Beside each stands the nearest form that is served, and must stay so.
{
  aspects,
  genAlgebra,
  genIdentity,
  genMerge,
  mkSchemaEval,
  ...
}:
let
  inherit (aspects) guard pred;
  cnf.keySemantics.T.category = "class";
  m = x: { T.marks = [ x ]; };
  treeOf = modules: (mkSchemaEval (cnf // { inherit modules; })).config.aspects;
  base = treeOf [
    {
      aspects.q = m "q";
      aspects.n = m "n";
      aspects.o.sub = m "s";
    }
  ];
  foreign = treeOf [
    {
      aspects.z = m "z" // {
        sub = m "zs";
      };
    }
  ];
  read =
    tree:
    let
      facts = aspects.graphFacts cnf tree;
    in
    {
      inherit (facts) nodes;
      under = builtins.filter (i: facts.parentOf.${i} != null) facts.nodes;
    };
  beside =
    ed:
    read {
      inherit (base) q;
      inherit ed;
    };
  nodesIn =
    over: defs:
    let
      tree = (mkSchemaEval (over // { modules = map (d: { aspects.ed = d; }) defs; })).config.aspects;
      inherit (aspects.graphFacts over tree) nodes;
      r = builtins.tryEval (builtins.deepSeq nodes nodes);
    in
    if r.success then r.value else "refused";
  nodesOf = nodesIn cnf;
  # the same body from a plain definition beside a module function, from two plain sets, from the function alone, and
  # from the function beside a guard
  ways =
    body:
    let
      f = { lib, ... }: body;
    in
    builtins.mapAttrs (_: nodesOf) {
      besidePlain = [
        (m "p")
        f
      ];
      plainTwin = [
        (m "p")
        body
      ];
      alone = [ f ];
      besideGuard = [
        (guard (pred.has "host") (m "p"))
        f
      ];
    };
  boom = throw "unread";
  written =
    body:
    nodesOf [
      (m "p")
      ({ lib, ... }: body)
    ];
  # a context function, registered as the framework's door registers one (../fixtures/closure-door.nix)
  door = import ../fixtures/closure-door.nix {
    inherit aspects;
    T = genAlgebra.term genIdentity.hashIdentity;
  } { f = { host, ... }: { T = boom; }; };
  writtenContextFunction = nodesIn (cnf // { inherit (door) ref; }) [
    (m "p")
    ({ lib, ... }: { sub = door.nodes.f; })
  ];
  # an aspect module declares `tier`
  nodesWithTier = nodesIn (
    cnf
    // {
      aspectModules = [
        {
          options.tier = genMerge.mkOption {
            type = genMerge.types.str;
            default = "e";
          };
        }
      ];
    }
  );
  tierA = m "p" // {
    tier = "a";
  };
in
{
  flake.tests.what-the-graph-opens = {
    test-an-edited-aspect-under-description-is-a-node = {
      expr = read (treeOf [
        {
          aspects.q = m "q";
          aspects.n = m "n";
        }
        ({ config, ... }: {
          aspects.ed = config.aspects.q // {
            description = config.aspects.n;
          };
        })
      ]);
      expected = {
        nodes = [
          "ed"
          "ed/description"
          "n"
          "q"
        ];
        under = [ "ed/description" ];
      };
    };
    test-one-of-a-foreign-tree-too = {
      expr = beside (foreign.z // { description = foreign.z.sub; });
      expected = {
        nodes = [
          "ed"
          "ed/description"
          "ed/sub"
          "q"
        ];
        under = [
          "ed/description"
          "ed/sub"
        ];
      };
    };
    test-one-under-an-untyped-set-too = {
      expr = beside {
        name = "ed";
        grp = base.n // {
          description = base.o;
        };
      };
      expected = {
        nodes = [
          "ed"
          "ed/grp"
          "ed/grp/description"
          "ed/grp/description/sub"
          "q"
        ];
        under = [
          "ed/grp"
          "ed/grp/description"
          "ed/grp/description/sub"
        ];
      };
    };
    test-a-guard-under-description-is-a-node = {
      expr = beside (base.n // { description = guard (pred.has "host") (m "g"); });
      expected = {
        nodes = [
          "ed"
          "ed/description"
          "q"
        ];
        under = [ "ed/description" ];
      };
    };
    test-an-aspect-without-a-description-is-read = {
      expr = (read { q = removeAttrs base.q [ "description" ]; }).nodes;
      expected = [ "q" ];
    };
    # a nested key that throws is unknown, and who uses the aspect is refused (a-key-that-does-not-open.nix). A nested class
    # that throws is refused by this explicit read, which asks what delivers.
    test-present-limit-a-nested-class-that-throws = {
      expr = {
        key = ways { sub = boom; };
        class = ways { sub.T = boom; };
      };
      expected =
        let
          v = {
            besidePlain = "refused";
            plainTwin = "refused";
            alone = "refused";
            besideGuard = [ "ed" ];
          };
        in
        {
          key = builtins.mapAttrs (_: _: [ "ed" ]) v;
          class = v;
        };
    };
    # the ways out the README gives: the throw inside the class or an option of it, or in a context function
    test-a-throw-inside-the-class-or-in-a-context-function-is-served = {
      expr = {
        inClass = written { sub.T = _: { marks = boom; }; };
        inOption = written { sub.T.marks = boom; };
        inContextFunction = writtenContextFunction;
      };
      expected =
        let
          v = [
            "ed"
            "ed/sub"
          ];
        in
        {
          inClass = v;
          inOption = v;
          inContextFunction = v;
        };
    };
    # a guard around the throw leaves it unknown; the same guard around a value that does not throw is a node
    test-a-guard-around-a-throwing-nested-key-or-class-is-unknown = {
      expr = {
        key = written { sub = guard (pred.has "host") boom; };
        class = written { sub = guard (pred.has "host") { T = boom; }; };
        served = written { sub = guard (pred.has "host") (m "s"); };
      };
      expected = {
        key = [ "ed" ];
        class = [ "ed" ];
        served = [
          "ed"
          "ed/sub"
        ];
      };
    };
    test-two-values-for-an-option-nobody-reads-are-served = {
      expr = {
        option = nodesWithTier [
          tierA
          ({ lib, ... }: { tier = "b"; })
        ];
        name = nodesOf [
          (m "p" // { name = "a"; })
          ({ lib, ... }: { name = "b"; })
        ];
        optionThatThrows = nodesWithTier [
          (m "p")
          ({ lib, ... }: { tier = boom; })
        ];
        plainTwin = nodesWithTier [
          tierA
          { tier = "b"; }
        ];
        forced = nodesWithTier [
          tierA
          ({ lib, ... }: { tier = genMerge.mkForce "b"; })
        ];
        writtenOnce = nodesWithTier [
          tierA
          ({ lib, ... }: m "f")
        ];
        besideGuard = nodesWithTier [
          (guard (pred.has "host") (m "g"))
          tierA
          ({ lib, ... }: { tier = "b"; })
        ];
      };
      expected = {
        option = [ "ed" ];
        name = [ "ed" ];
        optionThatThrows = [ "ed" ];
        plainTwin = [ "ed" ];
        forced = [ "ed" ];
        writtenOnce = [ "ed" ];
        besideGuard = [ "ed" ];
      };
    };
  };
}
