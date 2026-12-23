# A guard carrier's survivors fold by the position's DECLARED law (lib/guard.nix `contentLaw`; ADR-0039,
# Artemis 01MAGVJFBS): a class key by its declared type, `includes` by its `listOf`, any other declared
# key by `anything`, an undeclared key (a nested aspect position) by the same law one level down.
#
# ★ THE REFERENCE IS T4, RUN IN THE CELL: the same modules with no guard, through the aspect type. Each
# cell holds both sides, `carrier` and `t4`, read with one selector.
#
# GATING: a declared channel's payload is not an aspect position, whatever key names it holds (RED: the
# `builtins.elem k declared` arm removed from `contentLaw`, the payload's `classOne` folded as class
# content); depth-0 class keys reach their declared type in T4's order and with T4's files (RED: the
# `reverseList` on a class key's definitions removed).
#
# KNOWN GAPS, pinned as they stand so that a repair reds the cell and moves it to the gating set: nested
# class order, `includes` order across fragments, and a throwing sibling forced when a class key is read.
# Two more are recorded beside the law in lib/guard.nix and not pinned here: typed channel/facet list
# order, and `mkBefore`/`mkAfter` on a typed fragment's `includes`.
{
  lib,
  aspects,
  mkSchemaEval,
  ...
}:
let
  keySemantics.chan.category = "channel";
  gv = aspects.mkGuardVocab { };
  mod = i: body: {
    _file = "m${toString i}.nix";
    config.aspects.dup = body;
  };
  t4Of =
    bodies:
    (mkSchemaEval {
      inherit keySemantics;
      modules = lib.imap0 mod bodies;
    }).config.aspects.dup;
  carrierOf =
    bodies:
    gv.applyGuard { thimble.name = "cortex"; } (
      (mkSchemaEval {
        inherit keySemantics;
        modules = lib.imap0 (i: b: mod i (gv.vocab.always b)) bodies;
      }).config.aspects.dup
    );
  try =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "THROWS";
  cell = sel: bodies: {
    carrier = try (sel (carrierOf bodies));
    t4 = try (sel (t4Of bodies));
  };
  # a class value read by a class that declares `x` a list of ints
  classX =
    m:
    lib.evalModules {
      modules = [
        { options.x = lib.mkOption { type = lib.types.listOf lib.types.int; }; }
      ]
      ++ lib.optional (m != null) m;
    };
  xOf = at: a: (classX (lib.attrByPath at null a)).config.x;
  filesOf = at: a: (classX (lib.attrByPath at null a)).options.x.files;
  names = map (e: e.name);
  threeX = [
    { classOne.x = [ 1 ]; }
    { classOne.x = [ 2 ]; }
    { classOne.x = [ 3 ]; }
  ];
  nestX = [
    { sub.classTwo.x = [ 1 ]; }
    { sub.classTwo.x = [ 2 ]; }
  ];
in
{
  flake.tests.guard-carrier-declared-law = {
    # A declared raw channel whose payload holds a key named like a class key, beside a class fragment:
    # the payload is carried as written, as T4 carries it.
    test-a-declared-channel-payload-is-not-an-aspect-position = {
      expr = cell (a: a.chan) [
        { chan.classOne.a = 1; }
        { classOne.x = [ 1 ]; }
      ];
      expected = {
        carrier.classOne.a = 1;
        t4.classOne.a = 1;
      };
    };
    # depth-0 class keys: the class's declared list folds in T4's order, each definition with its own file
    test-depth-0-class-order-and-files-are-t4s = {
      expr = {
        order = cell (xOf [ "classOne" ]) threeX;
        files = cell (filesOf [ "classOne" ]) threeX;
      };
      expected = {
        order = {
          carrier = [
            3
            2
            1
          ];
          t4 = [
            3
            2
            1
          ];
        };
        files = {
          carrier = [
            "m2.nix, via option dup.classOne"
            "m1.nix, via option dup.classOne"
            "m0.nix, via option dup.classOne"
          ];
          t4 = [
            "m2.nix, via option dup.classOne"
            "m1.nix, via option dup.classOne"
            "m0.nix, via option dup.classOne"
          ];
        };
      };
    };
    # KNOWN GAP: a class key at a nested position folds in the reverse of T4's order.
    test-known-gap-nested-class-order = {
      expr = {
        order = cell (xOf [
          "sub"
          "classTwo"
        ]) nestX;
        files = cell (filesOf [
          "sub"
          "classTwo"
        ]) nestX;
      };
      expected = {
        order = {
          carrier = [
            2
            1
          ];
          t4 = [
            1
            2
          ];
        };
        files = {
          carrier = [
            "m1.nix, via option dup.sub.classTwo"
            "m0.nix, via option dup.sub.classTwo"
          ];
          t4 = [
            "m0.nix, via option dup.sub.classTwo"
            "m1.nix, via option dup.sub.classTwo"
          ];
        };
      };
    };
    # KNOWN GAP: `includes` from two guarded fragments concatenate in the reverse of T4's order.
    test-known-gap-includes-order-across-fragments = {
      expr = cell (a: names a.includes) [
        { includes = [ { name = "a"; } ]; }
        { includes = [ { name = "b"; } ]; }
      ];
      expected = {
        carrier = [
          "b"
          "a"
        ];
        t4 = [
          "a"
          "b"
        ];
      };
    };
    # KNOWN GAP: reading a class key forces a sibling that throws at WHNF, at a class key or a nested
    # position alike, where T4 serves the read key.
    test-known-gap-a-throwing-sibling-is-forced = {
      expr = {
        classSibling = cell (xOf [ "classOne" ]) [
          {
            classOne.x = [ 1 ];
            classTwo = throw "sibling";
          }
          { classOne.x = [ 2 ]; }
        ];
        nestedSibling = cell (xOf [ "classOne" ]) [
          {
            classOne.x = [ 1 ];
            sub = throw "sibling";
          }
          { classOne.x = [ 2 ]; }
        ];
      };
      expected = {
        classSibling = {
          carrier = "THROWS";
          t4 = [
            2
            1
          ];
        };
        nestedSibling = {
          carrier = "THROWS";
          t4 = [
            2
            1
          ];
        };
      };
    };
  };
}
