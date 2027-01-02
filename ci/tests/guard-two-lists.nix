# Guarded definitions of one key follow the same key laws as unguarded ones: two lists at an undeclared key are joined,
# as the aspect type joins them with no guard there. `strict` is this library over a merge library whose `anything`
# refuses two lists, as nixpkgs' does, so the join is this library's own and nothing it borrows from `anything`. Each
# answer stands beside its twin written without a guard. The order of the joined list is not promised.
{
  genMerge,
  genSchema,
  genIdentity,
  genAlgebra,
  prelude,
  ...
}:
let
  inherit (genMerge) types;
  merge = genMerge // {
    types = types // {
      anything = types.anything // {
        merge =
          loc: defs:
          if builtins.length defs != 1 && builtins.all (d: builtins.isList d.value) defs then
            throw "two lists at `${genMerge.showOption loc}'"
          else
            types.anything.merge loc defs;
      };
    };
  };
  strict = import ../../lib {
    inherit prelude merge;
    schema = genSchema;
    identity = genIdentity;
    algebra = genAlgebra;
  };
  gv = strict.mkGuardVocab { };
  on = gv.vocab.whenEq [ "host" "name" ] "a";
  off = gv.vocab.whenEq [ "host" "name" ] "b";
  context.host.name = "a";
  place =
    bodies:
    let
      schema = strict.mkAspectSchema { };
    in
    (genMerge.evalModuleTree { } (
      [
        { options.schema = schema.schemaOption; }
        (schema.mkAspectModule { })
      ]
      ++ map (body: { config.aspects.main = body; }) bodies
    )).config.aspects.main;
  fire = bodies: gv.applyGuard context (place bodies);
  read =
    v:
    let
      r = builtins.tryEval (
        let
          x = if builtins.isList v then builtins.sort builtins.lessThan v else v;
        in
        builtins.deepSeq x x
      );
    in
    if r.success then r.value else "REFUSED";
  # `wrap` is given to each value; the twin is the same definitions with no guard
  both = at: guarded: plain: {
    guarded = read (at (fire guarded));
    plain = read (at (place plain));
  };
  same = v: {
    guarded = v;
    plain = v;
  };
  trim = a: a.trim;
  one.trim = [ 1 ];
  two.trim = [ 2 ];
  three.trim = [ 3 ];
in
{
  flake.tests.guard-two-lists = {
    # RED with `anything` as the whole leaf law: refused under the guards, served without.
    test-two-guards = {
      expr = both trim [ (on one) (on two) ] [ one two ];
      expected = same [
        1
        2
      ];
    };
    test-two-guards-at-the-key = {
      expr = read (
        gv.applyGuard context
          (place [
            { trim = on [ 1 ]; }
            { trim = on [ 2 ]; }
          ]).trim
      );
      expected = [
        1
        2
      ];
    };
    test-a-guard-beside-a-plain-definition = {
      expr = {
        first = both trim [ (on one) two ] [ one two ];
        last = both trim [ one (on two) ] [ one two ];
      };
      expected = {
        first = same [
          1
          2
        ];
        last = same [
          1
          2
        ];
      };
    };
    test-three = {
      expr = both trim [ (on one) two (on three) ] [ one two three ];
      expected = same [
        1
        2
        3
      ];
    };
    # A list below an undeclared key reaches nobody: refused under a guard as it is with none.
    test-below-a-nested-key-refused-as-without-a-guard = {
      expr =
        both (a: a.sub.trim)
          [
            (on { sub = one; })
            { sub = two; }
          ]
          [
            { sub = one; }
            { sub = two; }
          ];
      expected = same "REFUSED";
    };
    # A guard that does not hold says nothing.
    test-beside-a-guard-that-does-not-hold = {
      expr = both trim [ (on one) (off two) three ] [ one three ];
      expected = same [
        1
        3
      ];
    };
    # Equal lists are joined too, as with no guard: the law is the aspect type's, not `anything`'s one copy.
    test-equal-lists = {
      expr = both trim [ (on one) (on one) ] [ one one ];
      expected = same [
        1
        1
      ];
    };
    # What is not all lists is refused as before.
    test-a-list-beside-a-scalar-is-refused = {
      expr = {
        scalar =
          both trim
            [
              (on one)
              (on { trim = "x"; })
            ]
            [
              one
              { trim = "x"; }
            ];
        beside =
          both trim
            [
              (on one)
              two
              (on { trim = 1; })
            ]
            [
              one
              two
              { trim = 1; }
            ];
        set = read (
          trim (fire [
            (on one)
            (on { trim.a = 1; })
          ])
        );
      };
      expected = {
        scalar = same "REFUSED";
        beside = same "REFUSED";
        set = "REFUSED";
      };
    };
    test-two-unequal-strings-under-guards-are-refused = {
      expr = read (
        trim (fire [
          (on { trim = "x"; })
          (on { trim = "y"; })
        ])
      );
      expected = "REFUSED";
    };
    # A carrier edited by hand: what is added stands beside the joined list, and a fragment added is joined.
    test-an-edited-carrier = {
      expr =
        let
          carrier = place [
            (on one)
            (on two)
          ];
          fired = v: read (trim (gv.applyGuard context v));
        in
        {
          beside = fired (carrier // { extra = [ 4 ]; });
          fragments = fired (
            carrier
            // {
              fragments = carrier.fragments ++ [ (builtins.head carrier.fragments) ];
              meta = carrier.meta // {
                files = [
                  "a"
                  "b"
                  "c"
                ];
              };
            }
          );
        };
      expected = {
        beside = [
          1
          2
        ];
        fragments = [
          1
          2
          2
        ];
      };
    };
    # The substitute refuses what these cells rely on it to refuse.
    test-control-the-merge-library-refuses-two-lists = {
      expr = read (
        merge.types.anything.merge
          [ "k" ]
          [
            { value = [ 1 ]; }
            { value = [ 2 ]; }
          ]
      );
      expected = "REFUSED";
    };
  };
}
