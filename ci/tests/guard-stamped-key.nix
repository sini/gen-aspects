# The type writes `key` and `id_hash`. A caller's write of the stamped value itself is served, plain or
# under a property, on a guarded aspect as on an unguarded one: the definitions are discharged first, and
# every one left must equal the stamped value.
{
  aspects,
  genMerge,
  lib,
  ...
}:
let
  inherit (genMerge) mkIf mkForce;
  v = aspects.mkGuardVocab { };
  tree =
    opts: name: bodies:
    (genMerge.evalModuleTree { } (
      [ { options.aspects = (aspects.mkAspectSchema { }).mkAspectOption opts; } ]
      ++ map (body: { config.aspects.${name} = body; }) bodies
    )).config.aspects.${name};
  guarded =
    opts: name: bodies:
    v.applyGuard { } (tree opts name (map v.vocab.always bodies));
  # the first definition guarded, the others plain
  beside =
    opts: name: bodies:
    v.applyGuard { } (
      tree opts name ([ (v.vocab.always (builtins.head bodies)) ] ++ builtins.tail bodies)
    );

  plain = own: own;
  forced = own: mkForce own;
  onTrue = own: mkIf true own;
  offOther = _: mkIf false "wrong";
  offOwn = own: mkIf false own;
  other = _: "wrong";
  forcedOther = _: mkForce "wrong";

  served = {
    plain-two = [
      plain
      plain
    ];
    forced-two = [
      forced
      forced
    ];
    forced-beside-plain = [
      plain
      forced
    ];
    true-two = [
      onTrue
      onTrue
    ];
    true-beside-plain = [
      onTrue
      plain
    ];
    false-beside-true = [
      offOther
      onTrue
    ];
    all-false = [
      offOwn
      offOther
    ];
    forced-over-other = [
      forced
      other
    ];
    plain-three = [
      plain
      plain
      plain
    ];
    mixed-three = [
      forced
      plain
      onTrue
    ];
    false-forced-true-three = [
      offOther
      forced
      onTrue
    ];
  };
  refused = {
    other-two = [
      plain
      other
    ];
    both-other = [
      other
      other
    ];
    forced-other = [
      forcedOther
      plain
    ];
    false-beside-other = [
      offOwn
      other
    ];
    other-three = [
      plain
      plain
      other
    ];
  };

  cells =
    opts: field: name:
    let
      own = (tree opts name [ { } ]).${field};
      read =
        build: writes: builtins.tryEval (build opts name (map (w: { ${field} = w own; }) writes)).${field};
      check = expected: writes: {
        expr = {
          guarded = read guarded writes;
          unguarded = read tree writes;
          beside = read beside writes;
        };
        expected = {
          guarded = expected;
          unguarded = expected;
          beside = expected;
        };
      };
      named =
        expected: cases:
        lib.mapAttrs' (n: writes: lib.nameValuePair "test-${field}-${n}" (check expected writes)) cases;
    in
    named {
      success = true;
      value = own;
    } served
    // named {
      success = false;
      value = false;
    } refused;

  # one aspect below another: the stamped value is that of the nested position
  nested =
    field:
    let
      own = (tree { } "ex" [ { sub = { }; } ]).sub.${field};
    in
    {
      expr =
        (guarded { } "ex" [
          { sub.${field} = mkForce own; }
          { sub.${field} = own; }
        ]).sub.${field};
      expected = own;
    };
  origin = {
    providerPrefix = [ "acme" ];
  };
in
{
  flake.tests.guard-stamped-key =
    cells { } "key" "ex"
    // cells { } "id_hash" "ex"
    // {
      test-key-escaped = {
        expr =
          (guarded { } "x/y" [
            { key = "x%2Fy"; }
            { key = mkForce "x%2Fy"; }
          ]).key;
        expected = "x%2Fy";
      };
      # the id is minted under the tree's own `providerPrefix`, which the guard vocabulary does not carry
      test-id_hash-origin = (cells origin "id_hash" "ex").test-id_hash-forced-two;
      test-id_hash-origin-beside = (cells origin "id_hash" "ex").test-id_hash-true-beside-plain;
      test-id_hash-origin-differs = {
        expr = (tree origin "ex" [ { } ]).id_hash != (tree { } "ex" [ { } ]).id_hash;
        expected = true;
      };
      test-key-nested = nested "key";
      test-id_hash-nested = nested "id_hash";
    };
}
