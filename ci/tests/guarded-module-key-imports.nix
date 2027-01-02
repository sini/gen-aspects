# A fired guard's module-key { imports = ...; } output inside a nested guard with mkForce/mkIf
# passes, while a user's own undeclared `imports` leaf stays refused.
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
        options.ml = M.mkOption {
          type = L;
          default = [ ];
        };
      }
    ];
  };
  S = aspects.mkAspectSchema cnf;
  V = aspects.mkGuardVocab cnf;
  g = V.guard (V.pred.has "host");
  fire =
    x:
    if builtins.isAttrs x && x.__guard or false then
      fire (
        V.applyGuardWith {
          context.host.name = "igloo";
          sources = null;
          scope = { };
        } x
      )
    else
      x;
  evalEd =
    defs:
    (M.evalModuleTree { } (
      [
        { options.schema = S.schemaOption; }
        (S.mkAspectModule { })
      ]
      ++ map (d: { config.aspects.ed = d; }) defs
    )).config.aspects.ed;
  readMl =
    mod:
    (lib.evalModules {
      modules = [
        {
          options.ml = lib.mkOption {
            type = lib.types.listOf lib.types.str;
            default = [ ];
          };
        }
        mod
      ];
    }).config.ml;
in
{
  flake.tests.guarded-module-key-imports.test-user-undeclared-imports-refused = {
    expr =
      let
        ev = evalEd [
          {
            sub.low = M.mkForce (g {
              bogus.imports = [ 1 ];
            });
          }
          (g { sub.low.nixos.x = 1; })
        ];
        fired = fire ev;
      in
      (builtins.tryEval (builtins.deepSeq (fire (fire fired.sub).low) true)).success;
    expected = false;
  };

  flake.tests.guarded-module-key-imports.test-two-levels-mkforce-and-plain = {
    expr =
      let
        ev = evalEd [
          {
            sub = M.mkForce (g {
              ml = [ "d0" ];
            });
          }
          (g { sub.nixos.x = 1; })
          { sub.nixos.y = 1; }
        ];
        sub = fire (fire ev).sub;
      in
      readMl sub.ml;
    expected = [ "d0" ];
  };

  flake.tests.guarded-module-key-imports.test-three-levels-mkif-and-mkforce = {
    expr =
      let
        ev = evalEd [
          {
            sub.low = M.mkIf true (
              M.mkForce (g {
                ml = [ "d1" ];
              })
            );
          }
          (g { sub.low.nixos.x = 1; })
          { sub.low.nixos.y = 1; }
        ];
        sub = fire (fire ev).sub;
        low = fire sub.low;
      in
      readMl low.ml;
    expected = [ "d1" ];
  };
}
