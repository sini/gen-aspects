# THE NODES A LOADER LIFTED FROM AN ASPECT'S CLASS KEYS (a mounted table's `handed` field, lib/place-lifted.nix), placed in `includes`. The
# entries are written by hand here, with guard terms for nodes, so this file needs no lowering; gen-rules' `lifted-place`
# pins that its loader writes them.
#
# RED before the reader: `includes` holds no node.
{
  aspects,
  genMerge,
  mkSchemaEval,
  ...
}:
let
  inherit (aspects) guard pred tableMount;
  inherit (genMerge) mkBefore mkDefault mkForce;
  # the framework chooses the name; a definition's entries are joined
  mount = {
    key = tableMount;
    options.loom = genMerge.mkOption {
      type = genMerge.types.defineType {
        name = "table";
        mergeDefs = _: defs: { handed = builtins.concatMap (d: d.value.handed or [ ]) defs; };
      };
      default = { };
    };
  };
  # one definition as a loader hands it over: its `includes` as written, and beside it the entry
  D = nodes: includes: {
    inherit includes;
    loom.handed = [
      {
        nodes = map (n: guard (pred.has n) { } // { slot = n; }) nodes;
        inherit includes;
      }
    ];
  };
  eval =
    defs:
    (mkSchemaEval {
      aspectModules = [ mount ];
      modules = map (d: { config.aspects.main = d; }) defs;
    }).config.aspects.main;
  # a node is told by the identifier it was handed over with, which its address holds
  name =
    x:
    if builtins.isString x then
      x
    else
      "[${
        (builtins.head (builtins.fromJSON (builtins.elemAt x.meta.loc (builtins.length x.meta.loc - 1))))
        .lifted
      }]";
  list = defs: map name (eval defs).includes;
in
{
  flake.tests.lifted-nodes = {
    test-a-node-stands-after-its-own-definitions-list = {
      expr = {
        order = list [
          (D [ "h" ] [ "a" ])
          (D [ "k" "l" ] [ "b" ])
        ];
        before = list [
          (D [ "h" ] [ "a" ])
          (D [ ] (mkBefore [ "b" ]))
        ];
        force = list [
          (D [ "h" ] [ "a" ])
          (D [ ] (mkForce [ "b" ]))
        ];
        default = list [
          (D [ "h" ] (mkDefault [ "a" ]))
          (D [ ] (mkDefault [ "b" ]))
        ];
        # a definition no loader handed over: its element keeps its place
        foreign = list [
          (D [ "h" ] [ "a" ])
          { includes = [ "b" ]; }
        ];
      };
      expected = {
        order = [
          "a"
          "[h]"
          "b"
          "[k]"
          "[l]"
        ];
        before = [
          "b"
          "a"
          "[h]"
        ];
        force = [
          "[h]"
          "b"
        ];
        default = [
          "a"
          "[h]"
          "b"
        ];
        foreign = [
          "a"
          "[h]"
          "b"
        ];
      };
    };
    # with a guard among the definitions the content law folds the same entries
    test-beside-a-guard = {
      expr =
        let
          a = eval [
            (D [ "h" ] [ "a" ])
            (guard pred.always { includes = mkForce [ "b" ]; })
          ];
          f =
            (aspects.mkGuardVocab {
              keySemantics = {
                classOne.category = "class";
                classTwo.category = "class";
              };
            }).applyGuard
              { }
              a;
        in
        {
          elements = map (x: if builtins.isString x then x else "node") f.includes;
          leftOver = f ? loom;
        };
      expected = {
        elements = [
          "node"
          "b"
        ];
        leftOver = false;
      };
    };
    # CONTROL: with no mount there is no reader, and an aspect has no such key
    test-no-mount-no-key = {
      expr =
        (mkSchemaEval { modules = [ { config.aspects.main.includes = [ "a" ]; } ]; }).config.aspects.main
          ? loom;
      expected = false;
    };
  };
}
