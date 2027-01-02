# Option groups declared in aspectModules are walked to their leaf options under guards,
# including options named `isDefined` or `type`, while undeclared keys are refused.
{
  lib,
  aspects,
  genMerge,
  ...
}:
let
  M = genMerge;
  L = M.types.listOf M.types.str;
  cnf = {
    nodeKinds = [ "host" ];
    keySemantics.nixos.category = "class";
    aspectModules = [
      {
        options.grp = {
          h = M.mkOption {
            type = L;
            default = [ ];
          };
          nested = {
            isDefined = M.mkOption {
              type = L;
              default = [ ];
            };
            type = M.mkOption {
              type = L;
              default = [ ];
            };
          };
        };
      }
      { grp.h = [ "M1" ]; }
    ];
  };
  S = aspects.mkAspectSchema cnf;
  V = aspects.mkGuardVocab cnf;
  g = V.guard (V.pred.has "host");
  evalEd =
    defs:
    let
      ev =
        (M.evalModuleTree { } (
          [
            { options.schema = S.schemaOption; }
            (S.mkAspectModule { })
          ]
          ++ map (d: { config.aspects.ed = d; }) defs
        )).config.aspects.ed;
    in
    V.applyGuardWith {
      context.host.name = "igloo";
      sources = null;
      scope = { };
    } ev;
  readGrp =
    mod:
    let
      npL = lib.mkOption {
        type = lib.types.listOf lib.types.str;
        default = [ ];
      };
    in
    (lib.evalModules {
      modules = [
        {
          options.grp = {
            h = npL;
            nested = {
              isDefined = npL;
              type = npL;
            };
          };
        }
        mod
      ];
    }).config.grp;
in
{
  flake.tests.option-group-guarded.test-undeclared-group-key-without-guard-refused = {
    expr =
      let
        ev =
          (M.evalModuleTree { } [
            { options.schema = S.schemaOption; }
            (S.mkAspectModule { })
            { config.aspects.ed.grp.bogus = [ "x" ]; }
          ]).config.aspects.ed;
      in
      (builtins.tryEval (builtins.deepSeq ev.grp true)).success;
    expected = false;
  };

  flake.tests.option-group-guarded.test-guarded-group-walks-leaf-options = {
    expr =
      readGrp
        (evalEd [
          (g {
            grp.h = [ "d0" ];
            grp.nested.isDefined = [ "id1" ];
            grp.nested.type = [ "ty1" ];
          })
        ]).grp;
    expected = {
      h = [
        "d0"
        "M1"
      ];
      nested = {
        isDefined = [ "id1" ];
        type = [ "ty1" ];
      };
    };
  };

  flake.tests.option-group-guarded.test-guarded-group-beside-plain = {
    expr =
      readGrp
        (evalEd [
          (g { grp.h = [ "d0" ]; })
          { grp.nested.isDefined = [ "p1" ]; }
        ]).grp;
    expected = {
      h = [
        "d0"
        "M1"
      ];
      nested = {
        isDefined = [ "p1" ];
        type = [ ];
      };
    };
  };
}
