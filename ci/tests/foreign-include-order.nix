# AN UNNAMED INCLUDE ELEMENT MOUNTED THROUGH UNMODIFIED nixpkgs IS ADDRESSED BY ITS POSITION IN THE HAND-OVER
# ORDER, AND HAS NO ID GUARANTEE ACROSS A MODULE REORDER (ADR-0025 item 1, its interoperability limit).
#
# nixpkgs' `lib.evalModules` hands the include member only `{ file; value; }` per definition and drops a
# module's `key`, so the export bridge's root anchors each seed by its index in that list (gen-merge
# `declAnchorOf`, the `a:<i>` arm under `nestedTreeAt`): keyed and path declaring modules do not reach the
# address there. Under gen's engine the same declarations keep their address under reorder. Named elements
# (a positioned `name`) and native nested aspects are keyed alike by both engines and do not move. The
# fixture is the rogbu identity probe's reversal pairs: each cell is evaluated in one order and its reverse.
#
# Read per element in list order, as `{ key; id_hash; }`:
#   follows    — every element keeps its ids across the reorder (matched by `description`);
#   positional — the ids, read slot by slot, are the same in both orders (the ids belong to the position);
#   distinct   — no two elements share a `key` or an `id_hash`, in each evaluation.
# The nixpkgs `positional` rows pin today's behaviour, not a guarantee: a change that makes them
# order-stable is a contract change, owed a ruling and an ADR-0025 amendment, not a fixture edit.
# Values and spellings are not pinned: the key carries a source path, so only relations are asserted.
#
# A bridge root over ONE definition (every stock `attrListOf` or `listOf` item, an option defined once) has a
# constant `a:1`, so gen-merge adds its seed's declaration coordinate, the source positions of the value's
# attributes (ADR-0025 item 1, amended for den-hoag-k74ja). So two DIFFERENT declarations at two `attrListOf`
# positions are two nodes, in each evaluation. One declaration reached twice is one node: a true duplicate, refused
# by `graphFacts`. A function value has no position, so it gets no coordinate and its pair stays the refusal, by
# name (the message is asserted on the error plane, `ci/tests-error.nix`). No id is promised across runs.
{
  lib,
  aspects,
  genMerge,
  ...
}:
let
  m = (aspects.mkAspectSchema { }).mkAspectModule { };
  d = f: x: {
    _file = f;
    config.aspects = x;
  };
  kd =
    k: f: x:
    (d f x) // { key = "m-${k}"; };
  inc = e: { stitch.includes = [ e ]; };
  u = s: { description = s; };
  nA = {
    name = "nA";
    description = "nA";
  };
  nB = {
    name = "nB";
    description = "nB";
  };
  pA = builtins.toFile "foreign-include-order-pA.nix" "{ config.aspects.stitch.includes = [ { description = \"i0\"; } ]; }";
  pB = builtins.toFile "foreign-include-order-pB.nix" "{ config.aspects.stitch.includes = [ { description = \"i1\"; } ]; }";
  engines = {
    gen = ms: genMerge.evalModuleTree { } ms;
    nixpkgs = ms: lib.evalModules { modules = ms; };
  };
  ids = e: { inherit (e) key id_hash; };
  # the elements of one evaluation, in list order
  includesOf =
    ev: ms:
    map (e: {
      d = e.description;
      ids = ids e;
    }) (ev ([ m ] ++ ms)).config.aspects.stitch.includes;
  # a native nested aspect at two owners, read by its path
  nativeOf =
    ev: ms:
    let
      as = (ev ([ m ] ++ ms)).config.aspects;
    in
    [
      {
        d = "stitch.sub";
        ids = ids as.stitch.sub;
      }
      {
        d = "thimble.sub";
        ids = ids as.thimble.sub;
      }
    ];
  byD = l: lib.listToAttrs (map (e: lib.nameValuePair e.d e.ids) l);
  distinct = l: f: lib.length (lib.unique (map (e: e.ids.${f}) l)) == lib.length l;
  reorder =
    read: ev: ms:
    let
      fwd = read ev ms;
      rev = read ev (lib.reverseList ms);
    in
    {
      follows = byD fwd == byD rev;
      positional = map (e: e.ids) fwd == map (e: e.ids) rev;
      distinct = lib.all (l: distinct l "key" && distinct l "id_hash") [
        fwd
        rev
      ];
    };
  both = read: ms: lib.mapAttrs (_: ev: reorder read ev ms) engines;
  # gen's engine and nixpkgs' give each element the same ids
  agree = read: ms: byD (read engines.gen ms) == byD (read engines.nixpkgs ms);
  keyed = [
    (kd "A" "def-1" (inc (u "i0")))
    (kd "B" "def-2" (inc (u "i1")))
  ];
  paths = [
    pA
    pB
  ];
  named = [
    (d "def-1" (inc nA))
    (d "def-2" (inc nB))
  ];
  native = [
    (d "def-1" { stitch.sub.description = "sub"; })
    (d "def-2" { thimble.sub.description = "sub2"; })
  ];
  moves = {
    follows = false;
    positional = true;
    distinct = true;
  };
  holds = {
    follows = true;
    positional = false;
    distinct = true;
  };
  # ── stock `attrListOf`: each item is a one-seed bridge root ──
  asp = aspects.aspectSubmodule { };
  nx =
    ty: ms:
    (lib.evalModules {
      modules = [
        {
          options.h = lib.mkOption {
            type = ty;
            default = { };
          };
        }
      ]
      ++ ms;
    }).config.h;
  item = k: { h = [ { inherit k; } ]; };
  pItem = item { includes = [ { description = "p"; } ]; };
  qItem = item { includes = [ { description = "q"; } ]; };
  listOfItems = ms: nx (lib.types.attrListOf asp) ms;
  inc0 = v: builtins.head v.k.includes;
  incs = l: map inc0 l;
  pub = e: {
    inherit (e) key id_hash name;
    loc = e.meta.loc;
  };
  apart = a: b: lib.all (f: (pub a).${f} != (pub b).${f}) (builtins.attrNames (pub a));
  same = a: b: pub a == pub b;
  oneHost = l: {
    k = (builtins.head l).k // {
      includes = lib.concatMap (v: v.k.includes) l;
    };
  };
  nodeCount = as: builtins.length (aspects.graphFacts { } as).nodes;
  refused = as: !(builtins.tryEval (builtins.deepSeq (aspects.graphFacts { } as).nodes true)).success;
  pq = listOfItems [
    pItem
    qItem
  ];
  # one declaration (one value) at two items
  shared = item { includes = [ { description = "s"; } ]; };
  sharedTwice = listOfItems [
    shared
    shared
  ];
  # function-valued items: no attribute position, so no coordinate
  fItem = s: item ({ ... }: { includes = [ { description = s; } ]; });
  funPair = listOfItems [
    (fItem "p")
    (fItem "q")
  ];
  # stock `attrsOf`: one module (one seed, coordinated) beside two modules (two seeds, `a:<i>` only)
  stockIncs = es: (nx (lib.types.attrsOf asp) (map (e: { h.k.includes = [ e ]; }) es)).k.includes;
in
{
  flake.tests.foreign-include-order = {
    # The limit: under nixpkgs an unnamed element of a keyed or a path module takes its hand-over slot's ids.
    # Under gen's engine the same elements keep theirs.
    # RED: a bridge root that orders its seeds by anything but nixpkgs' hand-over (gen-merge `nestedTreeAt`
    # sorting `site.defs` by `file`) turns the nixpkgs rows; a root anchor that drops the module key
    # (`declAnchorOf`'s `top` spelling every top-level module `a:<i>`) turns the gen rows.
    test-unnamed-foreign-include-ids-are-positional = {
      expr = {
        keyed = both includesOf keyed;
        paths = both includesOf paths;
      };
      expected = {
        keyed = {
          gen = holds;
          nixpkgs = moves;
        };
        paths = {
          gen = holds;
          nixpkgs = moves;
        };
      };
    };
    # The stable route: a named element and a native nested aspect keep their ids across the reorder in both
    # engines, and the two engines agree on them.
    # RED: the named element keyed as an unnamed one (gen-aspects `includeSite` always `unnamedSite`).
    test-named-and-native-ids-are-order-stable-in-both-engines = {
      expr = {
        named = both includesOf named;
        native = both nativeOf native;
        namedAgree = agree includesOf named;
        nativeAgree = agree nativeOf native;
      };
      expected = {
        named = {
          gen = holds;
          nixpkgs = holds;
        };
        native = {
          gen = {
            follows = true;
            positional = true;
            distinct = true;
          };
          nixpkgs = {
            follows = true;
            positional = true;
            distinct = true;
          };
        };
        namedAgree = true;
        nativeAgree = true;
      };
    };
    # Two unnamed includes declared at two stock `attrListOf` items are two declarations: both values are served,
    # their key, `id_hash`, `meta.loc` and default `name` differ, and `graphFacts` reads two nodes beside their host
    # (three on one host, four on two). RED: the coordinate dropped (gen-merge `nestedTreeAt`'s knot carrying no
    # `site`), when they mint one id and `graphFacts` refuses.
    test-unnamed-includes-at-two-attrListOf-items-are-two-nodes = {
      expr = {
        served = builtins.sort builtins.lessThan (map (e: e.description) (incs pq));
        apart = apart (inc0 (builtins.elemAt pq 0)) (inc0 (builtins.elemAt pq 1));
        oneHost = nodeCount (oneHost pq);
        twoHosts = nodeCount {
          k0 = (builtins.elemAt pq 0).k;
          k1 = (builtins.elemAt pq 1).k;
        };
      };
      expected = {
        served = [
          "p"
          "q"
        ];
        apart = true;
        oneHost = 3;
        twoHosts = 4;
      };
    };
    # One declaration is one id: read twice in one evaluation, or reached at two items (one value placed twice),
    # it mints once, and the second case placed on one host is a true duplicate, refused. A planted duplicate (an
    # include's own value appended to its host again) is refused likewise.
    # RED: a coordinate read off the walk (a counter or the item's position) rather than the declaration.
    test-one-declaration-reached-twice-mints-once = {
      expr = {
        replay = same (inc0 (builtins.elemAt pq 0)) (inc0 (builtins.elemAt pq 0));
        twoItems = same (inc0 (builtins.elemAt sharedTwice 0)) (inc0 (builtins.elemAt sharedTwice 1));
        twoItemsOneHostRefused = refused (oneHost sharedTwice);
        plantedRefused = refused {
          k = (builtins.elemAt pq 0).k // {
            includes = (builtins.elemAt pq 0).k.includes ++ [ (inc0 (builtins.elemAt pq 0)) ];
          };
        };
      };
      expected = {
        replay = true;
        twoItems = true;
        twoItemsOneHostRefused = true;
        plantedRefused = true;
      };
    };
    # Reordered, the two items' ids stay distinct in each evaluation; which id an item takes is not promised.
    # RED: the coordinate dropped.
    test-attrListOf-items-stay-distinct-under-reorder = {
      expr =
        let
          qp = listOfItems [
            qItem
            pItem
          ];
        in
        apart (inc0 (builtins.elemAt qp 0)) (inc0 (builtins.elemAt qp 1));
      expected = true;
    };
    # THE NEGATIVE FIXTURE: a function-valued item has no declaration coordinate, so two of them mint one id and
    # `graphFacts` refuses the pair (its text is pinned in `ci/tests-error.nix`): nothing is inferred from order,
    # name or value, and nothing is coalesced. RED: a coordinate inferred for a function seed.
    test-function-items-share-one-id-and-are-refused = {
      expr = {
        oneId = same (inc0 (builtins.elemAt funPair 0)) (inc0 (builtins.elemAt funPair 1));
        refused = refused (oneHost funPair);
      };
      expected = {
        oneId = true;
        refused = true;
      };
    };
    # A stock `attrsOf` defined by ONE module is the same one-seed call, so it carries the coordinate too: its key
    # extends the `a:1` prefix a two-module definition's key ends at. RED: the coordinate dropped (keys equal), or
    # given to every seed (the two-module key gains it too).
    test-a-one-module-attrsOf-include-carries-its-coordinate = {
      expr =
        let
          one = (builtins.head (stockIncs [ (u "q") ])).key;
          two = map (e: e.key) (stockIncs [
            (u "p")
            (u "q")
          ]);
          a1 = lib.findFirst (lib.hasSuffix ''["a:1","includes",0]'') "" two;
        in
        {
          twoAreIndexed =
            lib.all (lib.hasSuffix ''"includes",0]'') two && lib.any (lib.hasInfix ''"a:2"'') two;
          extends = a1 != "" && lib.hasPrefix (lib.removeSuffix ''"includes",0]'' a1) one && one != a1;
        };
      expected = {
        twoAreIndexed = true;
        extends = true;
      };
    };
  };
}
