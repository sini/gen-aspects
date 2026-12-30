{ ... }@args:
let
  inherit (import ../fixtures/guard-copy.nix args) read bodies places;
  test = expr: expected: { inherit expr expected; };
in
{
  flake.tests.guard-copy = {
    test-catchable = test (map (
      p:
      builtins.mapAttrs (_: body: (builtins.tryEval (builtins.deepSeq (read p body) true)).success) bodies
    ) places) (map (_: builtins.mapAttrs (_: _: false) bodies) places);
    test-unreached = test (read "unread" (throw "unused copy")) [ [ "g" ] ];
    test-old-location = test (read "oldLocation" (throw "unused copy")) [ [ "g" ] ];
    test-reference = test (read "reference" (throw "reference opened")) [ [ "g" ] ];
    test-untouched = test (read "unchanged" null) [ [ "h" ] ];
    test-lone = test (read "lone" null) [ [ "h" ] ];
    test-rebuild = test (read "rebuilt" { description = "fresh"; }) "fresh";
  };
}
