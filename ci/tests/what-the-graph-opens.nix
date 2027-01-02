# WHAT THE GRAPH OPENS. A nested aspect is a node wherever it stands, under `description` too, which is read as text
# only where it is no set. A nested key or class that throws stops the graph, whoever writes it.
{
  aspects,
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
  nodesOf =
    defs:
    let
      inherit (aspects.graphFacts cnf (treeOf (map (d: { aspects.ed = d; }) defs))) nodes;
      r = builtins.tryEval (builtins.deepSeq nodes nodes);
    in
    if r.success then r.value else "refused";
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
    test-a-thrown-nested-key-or-class-stops-the-graph = {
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
          key = v;
          class = v;
        };
    };
    # the ways out the README gives
    test-a-throw-inside-the-class-or-behind-a-guard-is-served = {
      expr = {
        inClass = written { sub.T = _: { marks = boom; }; };
        inOption = written { sub.T.marks = boom; };
        behindGuard = written { sub = guard (pred.has "host") { T.marks = boom; }; };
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
          behindGuard = v;
        };
    };
  };
}
