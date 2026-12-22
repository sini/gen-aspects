# Read the caller argument on the aspect type itself. Root arguments do not reach this nested inlet.
{ aspects, genMerge, ... }:
let
  position =
    args:
    let
      node =
        (genMerge.evalModuleTree { } [
          {
            options.aspects = genMerge.mkOption {
              type = genMerge.types.attrsOf ((aspects.aspectSubmodule { }).withArgs args);
            };
            config.aspects.stitch.description = "same";
          }
        ]).config.aspects.stitch;
    in
    {
      inherit (node) key id_hash;
      inherit (node.meta) loc;
    };
  actual = position { };
  supplied = [
    "aspects"
    "caller"
  ];
in
{
  flake.tests.prefix-position = {
    test-position-is-the-declared-path = {
      expr = { inherit (actual) key loc; };
      expected = {
        key = "aspects/stitch";
        loc = [
          "aspects"
          "stitch"
        ];
      };
    };
    test-bare-prefix-does-not-move-identity = {
      expr = position { prefix = supplied; } == actual;
      expected = true;
    };
    test-explicit-structural-override-follows-special-args = {
      expr = (position { _prefix = supplied; }).loc;
      expected = supplied;
    };
  };
}
