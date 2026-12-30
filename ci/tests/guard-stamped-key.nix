{ aspects, genMerge, ... }:
let
  v = aspects.mkGuardVocab { };
  run =
    wrap: name: keys:
    let
      tree =
        (genMerge.evalModuleTree { } (
          [
            { options.aspects = (aspects.mkAspectSchema { }).mkAspectOption { }; }
          ]
          ++ map (key: { config.aspects.${name} = wrap { inherit key; }; }) keys
        )).config.aspects;
    in
    tree.${name};
  check = name: keys: {
    expr = builtins.tryEval (v.applyGuard { } (run v.vocab.always name keys)).key;
    expected = builtins.tryEval (run (x: x) name keys).key;
  };
in
{
  flake.tests.guard-stamped-key = {
    test-equal = check "ex" [
      "ex"
      "ex"
    ];
    test-escaped = check "x/y" [
      "x%2Fy"
      "x%2Fy"
    ];
    test-conflict = check "ex" [
      "ex"
      "wrong"
    ];
    test-wrong = check "ex" [
      "wrong"
      "wrong"
    ];
  };
}
