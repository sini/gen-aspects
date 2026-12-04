# A second reach at a tree position is an EDGE, never a second node (identity design §2, Q3 and Q5;
# lib/walk.nix cases 2 and 3). The shapes are the four that aborted the walk uncatchably, less the Q7
# shape (an unnamed raw self-referential value), which stays the declared exception and is witnessed
# out of process (`ci/tests-process.nix`, `walk-q7`).
#
# Each cell carries the arm that discriminates it: the `RED` comment names the edit that turns it.
{
  lib,
  aspects,
  mkSchemaEval,
  genMerge,
  typesInternals,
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
      f.rootTreeEdges ++ builtins.concatLists (builtins.attrValues f.treeEdgesOf)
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

  # N - 1 contributors to `parent`, then the shape's module first or last (H1: N = 1..4, both orders).
  withN =
    n: late: m:
    let
      cs = builtins.genList (i: { config.aspects.parent.classOne."x${toString i}" = i; }) (n - 1);
    in
    if late then cs ++ [ m ] else [ m ] ++ cs;
  shapeAt =
    n: late: m:
    (mkSchemaEval { modules = withN n late m; }).config.aspects;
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

  # ── the shapes ──
  # S1: a direct heap cycle of length k, raw, each node named.
  cyc =
    k:
    let
      node = i: {
        name = "n${toString i}";
        child = nodes.${toString (if i + 1 == k then 0 else i + 1)};
      };
      nodes = builtins.listToAttrs (
        builtins.genList (i: {
          name = toString i;
          value = node i;
        }) k
      );
    in
    nodes."0";
  # S2: an already-typed value at a second tree position (the module route).
  aliasMod =
    { config, ... }:
    {
      config.aspects.parent.loop = config.aspects.parent;
    };
  # S3: a raw, NAMED self-referential value injected by mkForce.
  l = {
    name = "l";
    self = l;
  };
  namedMod.config.aspects.parent.loop = genMerge.mkForce l;
  # Twins: the same routes with the cycle removed.
  aliasTwinMod =
    { config, ... }:
    {
      config.aspects.other = config.aspects.parent;
    };
  lTwin = {
    name = "l";
    classOne = { };
  };
  namedTwinMod.config.aspects.parent.loop = genMerge.mkForce lTwin;
  unnamedTwinMod.config.aspects.parent.loop = genMerge.mkForce { classOne = { }; };

  # A tree with an alias, a bundle of the node holding it, and a bare-string reference to it (C2).
  bundled =
    (mkSchemaEval {
      modules = [
        (
          { config, ... }:
          {
            config.aspects = {
              base.classOne.b = true;
              lib.alias = config.aspects.base;
              lib.own.classOne.o = true;
              user.includes = [ (childBundle { } config.aspects [ "lib" ]) ];
              byName.includes = [ "lib/alias" ];
            };
          }
        )
      ];
    }).config.aspects;
  bf = facts bundled;
  bundleId = builtins.head bf.includesOf.user;

  # The authored-value stamp (P2), its refusal, and H1's two arms (P6).
  authoredAt =
    defs:
    (mkSchemaEval { modules = map (d: { config.aspects.parent.pos = d; }) defs; })
    .config.aspects.parent.pos;
  hv = i: {
    name = "h";
    classOne."y${toString i}" = i;
  };
in
{
  # S1 closes: k nodes along `root/child/…`, one back edge to `root`. RED: drop case 3 from `classify`:
  # the walk overflows uncatchably and the cell aborts.
  flake.tests.tree-edges.test-a-direct-heap-cycle-is-one-back-edge = {
    expr = map (k: read { root = cyc k; }) [
      1
      2
      3
      4
    ];
    expected =
      map
        (
          k:
          let
            p = i: lib.concatStringsSep "/" ([ "root" ] ++ builtins.genList (_: "child") i);
          in
          {
            flatten = builtins.genList p k;
            nodes = builtins.genList p k;
            edges = [ "${p k} --back--> root" ];
          }
        )
        [
          1
          2
          3
          4
        ];
  };

  # S2 closes at N = 1..4 in both orders: one node, one alias edge held by `parent`. RED: drop case 2:
  # the alias is descended, and the walk overflows.
  flake.tests.tree-edges.test-a-module-route-alias-is-an-alias-edge = {
    expr = grid (n: late: read (shapeAt n late aliasMod));
    expected = grid (
      _: _: {
        flatten = [ "parent" ];
        nodes = [ "parent" ];
        edges = [ "parent/loop --alias--> parent" ];
      }
    );
  };

  # S3 closes at N = 1..4 in both orders, through the authored value the type stamps. RED: stop stamping
  # `meta.authored` (`isStampable` false): the tree child has no operand and the walk overflows.
  flake.tests.tree-edges.test-a-named-injected-cycle-is-a-back-edge = {
    expr = grid (n: late: read (shapeAt n late namedMod));
    expected = grid (
      _: _: {
        flatten = [
          "parent"
          "parent/loop"
        ];
        nodes = [
          "parent"
          "parent/loop"
        ];
        edges = [ "parent/loop/self --back--> parent/loop" ];
      }
    );
  };

  # The acyclic twins answer as before, except the alias twin, whose `other` position becomes a root-held
  # alias edge (C3: it has no holder, so it is `rootTreeEdges`'). aliasTwin starts at N = 2: with no
  # contributor there is no `parent` to alias.
  flake.tests.tree-edges.test-the-acyclic-twins-are-unchanged-but-the-alias = {
    expr = {
      direct = read {
        root = {
          name = "n0";
          child.name = "n1";
        };
      };
      named = grid (n: late: read (shapeAt n late namedTwinMod));
      unnamed = grid (n: late: read (shapeAt n late unnamedTwinMod));
      alias =
        map
          (
            n:
            map (late: read (shapeAt n late aliasTwinMod)) [
              false
              true
            ]
          )
          [
            2
            3
            4
          ];
      aliasRoot = map (e: e.kind) (facts (shapeAt 2 false aliasTwinMod)).rootTreeEdges;
    };
    expected = {
      direct = {
        flatten = [
          "root"
          "root/child"
        ];
        nodes = [
          "root"
          "root/child"
        ];
        edges = [ ];
      };
      named = grid (
        _: _: {
          flatten = [
            "parent"
            "parent/loop"
          ];
          nodes = [
            "parent"
            "parent/loop"
          ];
          edges = [ ];
        }
      );
      unnamed = grid (
        _: _: {
          flatten = [
            "parent"
            "parent/loop"
          ];
          nodes = [
            "parent"
            "parent/loop"
          ];
          edges = [ ];
        }
      );
      alias =
        map
          (
            _:
            map
              (_: {
                flatten = [ "parent" ];
                nodes = [ "parent" ];
                edges = [ "other --alias--> parent" ];
              })
              [
                false
                true
              ]
          )
          [
            2
            3
            4
          ];
      aliasRoot = [ "alias" ];
    };
  };

  # Every node's declared path is its walk position, in every module order at N = 2..4: the live
  # positive control that case 2 reads `meta.loc` correctly where no alias is. RED: compare `meta.loc`
  # with the parent's path in `isAlias`: every nested node becomes an alias.
  flake.tests.tree-edges.test-every-node-declared-path-is-its-walk-position = {
    expr =
      map
        (
          n:
          let
            mods = builtins.genList (i: {
              config.aspects.parent = {
                classOne."x${toString i}" = i;
                "c${toString i}".leaf.classOne = { };
              };
            }) n;
            reg = flatten (mkSchemaEval { modules = mods; }).config.aspects;
            regRev = flatten (mkSchemaEval { modules = lib.reverseList mods; }).config.aspects;
          in
          {
            count = builtins.length (builtins.attrNames reg);
            locIsKey = lib.all (k: lib.concatStringsSep "/" reg.${k}.meta.loc == k) (builtins.attrNames reg);
            orderFree = builtins.attrNames reg == builtins.attrNames regRev;
          }
        )
        [
          2
          3
          4
        ];
    expected =
      map
        (n: {
          count = 1 + 2 * n;
          locIsKey = true;
          orderFree = true;
        })
        [
          2
          3
          4
        ];
  };

  # C1: an alias resolves to its identity, or refuses by name. A hand-built container holding a node off
  # its declared path, a forged `meta.loc` and an include element placed at a tree position all refuse
  # through both doors, never answering `{ }`. RED: decide the alias on `meta.loc != path` alone: the
  # hand-built container flattens to `{ }`.
  flake.tests.tree-edges.test-an-alias-the-container-cannot-resolve-refuses = {
    expr =
      let
        t = (mkSchemaEval { modules = [ { config.aspects.loom.warp.classOne = { }; } ]; }).config.aspects;
        withInclude =
          (mkSchemaEval {
            modules = [
              (
                { config, ... }:
                {
                  config.aspects.host.includes = [ { name = "inc"; } ];
                  config.aspects.spot = builtins.head config.aspects.host.includes;
                }
              )
            ];
          }).config.aspects;
        forged =
          (mkSchemaEval {
            modules = [
              {
                config.aspects.a.classOne = { };
                config.aspects.b.meta.loc = genMerge.mkForce [ "a" ];
              }
            ];
          }).config.aspects;
      in
      {
        handBuiltFlatten = try (flatten {
          x = t.loom;
        });
        handBuiltFacts = try (facts { x = t.loom; }).nodes;
        includeAtTree = try (facts withInclude).nodes;
        forgedLoc = try (facts forged).nodes;
        # CONTROL: the same node in its own container answers.
        control = builtins.attrNames (flatten {
          inherit (t) loom;
        });
      };
    expected = {
      handBuiltFlatten = "REFUSED";
      handBuiltFacts = "REFUSED";
      includeAtTree = "REFUSED";
      forgedLoc = "REFUSED";
      control = [
        "loom"
        "loom/warp"
      ];
    };
  };

  # C2: a reference to an alias position resolves to the alias's target, by every route: a child
  # bundle's keyRef, a bare string, and the key → id relation. RED: drop `edgeTargetOf` from the keyRef
  # branch in `facts.nix`: the bundle's `lib/alias` reference dangles and the cell refuses.
  flake.tests.tree-edges.test-a-reference-to-an-alias-position-resolves-to-its-target = {
    expr = {
      bundleIncludes = try (sorted bf.includesOf.${bundleId});
      byName = try bf.includesOf.byName;
      nodeIdOf = try bf.nodeIdOf."lib/alias";
      aliasIsNoNode = builtins.elem "lib/alias" bf.nodes;
      heldBy = map (e: e.at) bf.treeEdgesOf.lib;
    };
    expected = {
      bundleIncludes = [
        "base"
        "lib/own"
      ];
      byName = [ "base" ];
      nodeIdOf = "base";
      aliasIsNoNode = false;
      heldBy = [ "lib/alias" ];
    };
  };

  # C3: `treeEdgesOf` is total over the node set (an edge-less node answers `[ ]`), its targets are node
  # ids, and an edge with no holder sits in `rootTreeEdges`. RED: key `treeEdgesOf` by `edgesByHolder`
  # alone: the domain is `[ "lib" ]` and `total` reads false.
  flake.tests.tree-edges.test-tree-edges-are-total-and-target-nodes = {
    expr = {
      total = sorted (builtins.attrNames bf.treeEdgesOf) == sorted bf.nodes;
      emptyAnswer = bf.treeEdgesOf.base;
      targetsAreNodes = lib.all (e: builtins.elem e.target bf.nodes) (
        bf.rootTreeEdges ++ builtins.concatLists (builtins.attrValues bf.treeEdgesOf)
      );
      noRootEdge = bf.rootTreeEdges;
    };
    expected = {
      total = true;
      emptyAnswer = [ ];
      targetsAreNodes = true;
      noRootEdge = [ ];
    };
  };

  # P2: the type stamps the authored value at a single-definition tree position, never at a merged one
  # nor at an include element; P6 / H1: N definitions at one position with one `mkForce` survive as ONE
  # (stamped), and without it as N (unstamped). RED: stamp at every attrset definition (`isStampable`
  # true for a merged position): `plain` reads true at N >= 2.
  flake.tests.tree-edges.test-the-authored-value-is-stamped-at-one-surviving-definition = {
    expr = {
      single = (authoredAt [ lTwin ]).meta.authored == lTwin;
      forced =
        map
          (
            n:
            (authoredAt ([ (genMerge.mkForce (hv 0)) ] ++ builtins.genList (i: hv (i + 1)) (n - 1))).meta
              ? authored
          )
          [
            2
            3
            4
          ];
      forcedIsTheWinner =
        (authoredAt [
          (genMerge.mkForce (hv 0))
          (hv 1)
        ]).meta.authored == hv 0;
      plain = map (n: (authoredAt (builtins.genList hv n)).meta ? authored) [
        2
        3
        4
      ];
      includeElem =
        let
          p =
            (mkSchemaEval { modules = [ { config.aspects.p.includes = [ { name = "inc"; } ]; } ]; })
            .config.aspects.p;
        in
        (builtins.head p.includes).meta ? authored;
    };
    expected = {
      single = true;
      forced = [
        true
        true
        true
      ];
      forcedIsTheWinner = true;
      plain = [
        false
        false
        false
      ];
      includeElem = false;
    };
  };

  # P2: a caller's `meta.authored` refuses by name, at a one-definition position, at a merged one, and
  # through a property wrapper (presence, never `==`). RED: drop the `writesAuthored` branch: the write
  # is read as the operand and every arm answers.
  flake.tests.tree-edges.test-an-authored-meta-authored-refuses = {
    expr = {
      single = try (authoredAt [ (lTwin // { meta.authored = { }; }) ]).name;
      merged =
        try
          (authoredAt [
            (hv 0)
            (hv 1 // { meta.authored = { }; })
          ]).name;
      wrapped = try (authoredAt [ (lTwin // { meta = genMerge.mkForce { authored = { }; }; }) ]).name;
      # CONTROL: another `meta` field is the caller's own.
      control = (authoredAt [ (lTwin // { meta.note = "n"; }) ]).meta.note;
    };
    expected = {
      single = "REFUSED";
      merged = "REFUSED";
      wrapped = "REFUSED";
      control = "n";
    };
  };

  # The two refusals' texts, on their renderers (a thrown message is not recoverable through `tryEval`).
  flake.tests.tree-edges.test-the-refusals-name-their-subject = {
    expr = {
      alias = (import ../../lib/walk.nix).aliasRefusal [ "x" ] [ "loom" ];
      authored = typesInternals.authoredRefusal [
        "aspects"
        "p"
      ];
    };
    expected = {
      alias = "gen-aspects: the aspect reached at `x' is a typed aspect declared at `loom', and the container this walk reads holds no node there carrying its identity. A typed value at a second position is an edge to the node it was declared as, so that node must be in the walked tree: walk the container the aspect was declared in (a whole `aspects` root, never a sub-tree or a hand-built set), or declare the aspect at this position.";
      authored = "gen-aspects: the option `aspects.p.meta.authored' is written by the aspect type (the authored value at a tree position); remove the definition.";
    };
  };
}
