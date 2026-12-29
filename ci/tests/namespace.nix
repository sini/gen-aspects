{
  aspects,
  genMerge,
  lib,
  ...
}:
let
  cases = import ../fixtures/namespace.nix { inherit aspects genMerge lib; };
  tests = group: lib.mapAttrs' (name: lib.nameValuePair "test-${group}-${name}");
in
{
  flake.tests.namespace =
    tests "publication" cases.publication
    // tests "metadata" (
      removeAttrs cases.metadata [
        "cycle"
        "slash"
      ]
    )
    // tests "edits" cases.edits
    # A regression in the recursive cases aborts the evaluator. Exercise those in tests-process.
    // tests "demand" (
      removeAttrs cases.demand [
        "sibling"
        "from"
        "nested"
      ]
    )
    // tests "evidence" (removeAttrs cases.evidence [ "exists" ])
    // tests "mounted" cases.mounted
    // {
      test-export-size = cases.size;
    };
}
