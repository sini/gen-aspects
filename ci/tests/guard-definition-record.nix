{ aspects, genMerge, ... }:
let
  option = genMerge.mkOption { type = genMerge.types.listOf genMerge.types.int; };
  cnf.keySemantics.typ = {
    category = "channel";
    inherit option;
  };
  guards = aspects.mkGuardVocab cnf;
  always = guards.vocab.always;
  never = guards.vocab.whenEq [ "enabled" ] false;
  own = genMerge.mkDefinition {
    file = "own";
    value = [ 1 ];
  };
  place =
    defs:
    (genMerge.evalModuleTree { } (
      [
        { options.aspects = (aspects.mkAspectSchema cnf).mkAspectOption { }; }
      ]
      ++ map (ex: { config.aspects.ex = ex; }) defs
    )).config.aspects.ex;
  check =
    first: active:
    let
      extra.typ = [ 2 ];
      plain = place ([ { typ = first; } ] ++ (if active then [ extra ] else [ ]));
      fired = guards.applyGuard { enabled = true; } (place [
        (always { typ = first; })
        ((if active then always else never) extra)
      ]);
      result = genMerge.evalModuleTree { } [
        { options.typ = option; }
        { config.typ = fired.typ; }
      ];
    in
    {
      expr = {
        value = result.config.typ;
        file = builtins.head result.options.typ.files;
      };
      expected = {
        value = plain.typ;
        file = "own";
      };
    };
in
{
  flake.tests.guard-definition-record = {
    test-both = check own true;
    test-sole-survivor = check own false;
    test-inside-merge = check (genMerge.mkMerge [ own ]) true;
  };
}
