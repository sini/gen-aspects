# A typed value revisiting an ancestor on its own walk path is an `alias` EDGE, never a second node
# (lib/walk.nix case 3; den-hoag-vt1wn spec v3). Every other tree walks as it did before case 3: an
# acyclic alias elsewhere, a shape-different copy below its own node and a value of another origin
# stay nodes. The cycles case 3 does not close (a raw named heap cycle, an `mkForce`-injected cycle,
# the unnamed Q7 shape) are open limitations, witnessed out of process (`ci/tests-process.nix`,
# `walk-exception`), and so is H3's finite answer (`walk-h3`).
#
# Each cell names the edit that reds it.
{
  lib,
  aspects,
  mkSchemaEval,
  genMerge,
  ...
}:
let
  inherit (aspects) graphFacts flatten childBundle;
  try =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "REFUSED";
  sorted = builtins.sort builtins.lessThan;
  facts = graphFacts { };
  edgeLines =
    f:
    map (e: "${e.at} --${e.kind}--> ${e.target}") (
      builtins.concatLists (builtins.attrValues f.treeEdgesOf)
    );
  # What every door answers over one tree: the registry's keys, the node set, and the tree edges.
  read =
    t:
    let
      f = facts t;
    in
    {
      flatten = builtins.attrNames (flatten t);
      nodes = f.nodes;
      edges = edgeLines f;
    };
  treeOf = modules: (mkSchemaEval { inherit modules; }).config.aspects;

  # N - 1 contributors to `parent`, then the shape's module first or last (N = 1..4, both orders).
  withN =
    n: late: m:
    let
      cs = builtins.genList (i: { config.aspects.parent.classOne."x${toString i}" = i; }) (n - 1);
    in
    if late then cs ++ [ m ] else [ m ] ++ cs;
  grid =
    f:
    lib.concatMap
      (
        n:
        map (late: f n late) [
          false
          true
        ]
      )
      [
        1
        2
        3
        4
      ];

  # S2: the typed alias cycle (the module route).
  aliasMod =
    { config, ... }:
    {
      config.aspects.parent.loop = config.aspects.parent;
    };
  # G4: an acyclic alias.
  aliasTwinMod =
    { config, ... }:
    {
      config.aspects.other = config.aspects.parent;
    };
  # G10: a shape-different copy below its own node.
  g10 = treeOf [
    (
      { config, ... }:
      {
        config.aspects.parent.child = removeAttrs config.aspects.parent [ "child" ];
      }
    )
  ];
  # G15: two identity-equal ancestors on one path; only the outer one has `back`'s shape.
  g15 = treeOf [
    (
      { config, ... }:
      {
        config.aspects.parent.child = removeAttrs config.aspects.parent [ "child" ] // {
          back = config.aspects.parent;
        };
      }
    )
  ];
  # G16: the one finite answer case 3 moves, a same-identity, same-shape copy below its own ancestor.
  g16 = treeOf [
    (
      { config, ... }:
      {
        config.aspects.parent.loop = config.aspects.parent // {
          loop = null;
        };
      }
    )
  ];
  g16L3 = treeOf [
    (
      { config, ... }:
      {
        config.aspects.parent.loop = config.aspects.parent // {
          loop = config.aspects.parent // {
            loop = null;
          };
        };
      }
    )
  ];
  # G17: a value of another origin at an equal `meta.loc`, `key` and shape (`mkEvalPP`'s pattern,
  # ci/tests/aspect-id-hash.nix).
  # G17's two trees share ONE schema (the phase-1 probe's: `classOne` and `classTwo`), so the
  # attribute-name premise holds and only the origin separates them.
  g17Eval =
    providerPrefix: modules:
    let
      schema = aspects.mkAspectSchema {
        keySemantics = {
          classOne.category = "class";
          classTwo.category = "class";
        };
      };
    in
    genMerge.evalModuleTree { } (
      [
        { options.schema = schema.schemaOption; }
        (schema.mkAspectModule { inherit providerPrefix; })
      ]
      ++ modules
    );
  prov =
    g17Eval
      [ "prov" ]
      [
        {
          config.aspects.parent = {
            classOne = { };
            sub.classOne = { };
          };
        }
      ];
  g17 =
    (g17Eval
      [ ]
      [
        {
          config.aspects.parent = {
            classOne = { };
            sub = prov.config.aspects.parent;
          };
        }
      ]
    ).config.aspects;
  # G3: an alias from outside into the S2 cycle.
  g3 =
    x:
    treeOf [
      aliasMod
      (
        { config, ... }:
        {
          config.aspects.x = x config;
        }
      )
    ];
  g3a = g3 (config: config.aspects.parent);
  g3b = g3 (config: config.aspects.parent.loop.loop);
  # G11: the reference routes to an edge position under S2.
  bundled = treeOf [
    (
      { config, ... }:
      {
        config.aspects = {
          parent.loop = config.aspects.parent;
          parent.own.classOne.o = true;
          user.includes = [ (childBundle { } config.aspects [ "parent" ]) ];
          byName.includes = [ "parent/loop" ];
        };
      }
    )
  ];
  bf = facts bundled;
  bundleId = builtins.head bf.includesOf.user;
  acyclic = treeOf [
    {
      config.aspects = {
        a.b.classOne = { };
        c.classOne = { };
      };
    }
  ];
  total =
    t:
    let
      f = facts t;
    in
    builtins.attrNames f.treeEdgesOf == sorted f.nodes;
in
{
  # G2: S2 closes at N = 1..4 in both orders: one node, one alias edge held by `parent`. RED: drop
  # case 3: the alias is descended and the walk overflows (M4).
  flake.tests.tree-edges.test-the-typed-alias-cycle-is-an-alias-edge = {
    expr = grid (n: late: read (treeOf (withN n late aliasMod)));
    expected = grid (
      _: _: {
        flatten = [ "parent" ];
        nodes = [ "parent" ];
        edges = [ "parent/loop --alias--> parent" ];
      }
    );
  };

  # G3: an alias from outside into the cycle is its own node, and its loop is an edge to it. Every
  # target is a node.
  flake.tests.tree-edges.test-an-alias-into-the-cycle-is-a-node-whose-loop-is-an-edge = {
    expr =
      map
        (
          t:
          let
            f = facts t;
          in
          {
            inherit (read t) nodes edges;
            targetsAreNodes = builtins.all (e: builtins.elem e.target f.nodes) (
              builtins.concatLists (builtins.attrValues f.treeEdgesOf)
            );
          }
        )
        [
          g3a
          g3b
        ];
    expected = builtins.genList (_: {
      nodes = [
        "parent"
        "x"
      ];
      edges = [
        "parent/loop --alias--> parent"
        "x/loop --alias--> x"
      ];
      targetsAreNodes = true;
    }) 2;
  };

  # G4: an acyclic alias stays a node with its own walk key, at N = 2..4 in both orders.
  flake.tests.tree-edges.test-an-acyclic-alias-stays-a-node = {
    expr =
      map
        (
          late:
          map (n: read (treeOf (withN n late aliasTwinMod))) [
            2
            3
            4
          ]
        )
        [
          false
          true
        ];
    expected = builtins.genList (
      _:
      builtins.genList (_: {
        flatten = [
          "other"
          "parent"
        ];
        nodes = [
          "other"
          "parent"
        ];
        edges = [ ];
      }) 3
    ) 2;
  };

  # G10: a shape-different copy below its own node stays a node. RED: drop the attribute-name
  # conjunct (M10): an edge replaces the node.
  flake.tests.tree-edges.test-a-shape-different-copy-stays-a-node = {
    expr = read g10;
    expected = {
      flatten = [
        "parent"
        "parent/child"
      ];
      nodes = [
        "parent"
        "parent/child"
      ];
      edges = [ ];
    };
  };

  # G15: the target is the unique ancestor passing every conjunct, here the outer `parent`, not the
  # nearer identity-equal `parent/child`. RED: test the nearest loc-equal ancestor only (M9): the
  # walk overflows.
  flake.tests.tree-edges.test-the-target-is-the-ancestor-passing-every-conjunct = {
    expr = read g15;
    expected = {
      flatten = [
        "parent"
        "parent/child"
      ];
      nodes = [
        "parent"
        "parent/child"
      ];
      edges = [ "parent/child/back --alias--> parent" ];
    };
  };

  # G16: the one moved finite answer (Artemis 01M915DZ): a same-identity, same-shape copy below its
  # own ancestor is an edge, at L = 1 and L = 3. RED: drop case 3: two and three nodes.
  flake.tests.tree-edges.test-a-same-identity-same-shape-copy-below-its-ancestor-is-an-edge = {
    expr = map read [
      g16
      g16L3
    ];
    expected = builtins.genList (_: {
      flatten = [ "parent" ];
      nodes = [ "parent" ];
      edges = [ "parent/loop --alias--> parent" ];
    }) 2;
  };

  # G17: a value of another origin at an equal `meta.loc`, `key` and shape stays a node, because
  # `id_hash` separates it. The fixture's preconditions are asserted with the answer. RED: drop the
  # identity conjunct (M3'): an edge `parent/sub -> parent` replaces the node.
  flake.tests.tree-edges.test-another-origin-at-an-equal-loc-and-shape-stays-a-node = {
    expr =
      let
        a = g17.parent;
        s = a.sub;
      in
      {
        locIsParent = s.meta.loc == [ "parent" ];
        keyEqual = s.key == a.key;
        idDiffers = s.id_hash != a.id_hash;
        namesEqual = builtins.attrNames s == builtins.attrNames a;
        read = read g17;
        noEdges = builtins.all (es: es == [ ]) (builtins.attrValues (facts g17).treeEdgesOf);
      };
    expected = {
      locIsParent = true;
      keyEqual = true;
      idDiffers = true;
      namesEqual = true;
      read = {
        flatten = [
          "parent"
          "parent/sub"
          "parent/sub/sub"
        ];
        nodes = [
          "parent"
          "parent/sub"
          "parent/sub/sub"
        ];
        edges = [ ];
      };
      noEdges = true;
    };
  };

  # G11: every reference route to an edge position resolves to its target: the bundle's keyRef, a bare
  # string and the key -> id relation. RED: drop the bare-string substitution in `local` (M6), or the
  # `nodeIdOf //` extension (M7).
  flake.tests.tree-edges.test-a-reference-to-an-edge-position-resolves-to-its-target = {
    expr = {
      bundleIncludes = try (sorted bf.includesOf.${bundleId});
      byName = try bf.includesOf.byName;
      nodeIdOf = try bf.nodeIdOf."parent/loop";
    };
    expected = {
      bundleIncludes = [
        "parent"
        "parent/own"
      ];
      byName = [ "parent" ];
      nodeIdOf = "parent";
    };
  };

  # G12: `treeEdgesOf` is total over the node set, and empty on an acyclic tree. RED: key it by the
  # holders only (M8).
  flake.tests.tree-edges.test-tree-edges-are-total-over-the-nodes = {
    expr = {
      total = map total [
        (treeOf [ aliasMod ])
        g3a
        g10
        g15
        g16
        g17
        acyclic
      ];
      acyclicEmpty = builtins.attrValues (facts acyclic).treeEdgesOf;
    };
    expected = {
      total = builtins.genList (_: true) 7;
      acyclicEmpty = [
        [ ]
        [ ]
        [ ]
      ];
    };
  };
}
