# TWO CONFIGURATIONS OVER ONE CONTAINER, BESIDE A GUARD. A type knows once, for its own configuration, what its aspect
# modules add; where two declarations join, both module lists stand in one type, so that has to be read anew. RED (the
# joined type keeping what the first one knew): `saw` is 3 where the first declaration has no module that reads `config`.
{ aspects, genMerge, ... }:
let
  t = genMerge.types;
  int =
    default:
    genMerge.mkOption {
      type = t.int;
      inherit default;
    };
  base = {
    nodeKinds = [ "host" ];
    keySemantics.nixos.category = "class";
  };
  # `up` is computed from the aspect's own `two`, and a second module reads it
  loud = base // {
    aspectModules = [
      { options.two = int 2; }
      ({ config, ... }: { options.up = int (config.two + 1); })
      ({ config, ... }: { config.meta.saw = config.up; })
    ];
  };
  quiet = base // {
    aspectModules = [ { config.description = genMerge.mkDefault "q"; } ];
  };
  saw =
    cnfs:
    ((aspects.mkGuardVocab base).applyGuard { host.name = "igloo"; }
      (genMerge.evalModuleTree { } (
        map (c: { options.aspects = genMerge.mkOption { type = aspects.aspectsRoot c; }; }) cnfs
        ++ [
          { aspects.ed.two = 5; }
          { aspects.ed = aspects.guard (aspects.pred.has "host") { nixos.z = 1; }; }
        ]
      )).config.aspects.ed
    ).meta.saw;
in
{
  flake.tests.joined-lists-beside-a-guard.test-a-joined-type-reads-both-lists = {
    expr = map saw [
      [ loud ]
      [
        loud
        base
      ]
      [
        base
        loud
      ]
      [
        loud
        quiet
      ]
      [
        quiet
        loud
      ]
    ];
    expected = [
      6
      6
      6
      6
      6
    ];
  };
}
