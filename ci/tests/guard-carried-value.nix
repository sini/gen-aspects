{ aspects, genMerge, ... }:
let
  numbers = genMerge.types.defineType {
    name = "numbers";
    check = x: builtins.isInt x || builtins.isFloat x;
    mergeDefs = _: ds: map (d: builtins.typeOf d.value) ds;
  };
  option = genMerge.mkOption { type = numbers; };
  facet.options.fac = genMerge.mkOption { type = genMerge.types.listOf genMerge.types.int; };
  cnf.keySemantics = {
    classOne.category = "class";
    num = {
      category = "channel";
      inherit option;
    };
    fac = {
      category = "facet";
      module = facet;
    };
  };
  v = aspects.mkGuardVocab cnf;
  inherit (v.vocab) always;
  fire = v.applyGuard { enabled = true; };
  tree =
    mods:
    (genMerge.evalModuleTree { } (
      [
        { options.aspects = (aspects.mkAspectSchema cnf).mkAspectOption { }; }
        { config.aspects.other.classOne.x = [ 5 ]; }
        { config.aspects.car = always { num = 1; }; }
        { config.aspects.car = always { num = 1.0; }; }
      ]
      ++ mods
    )).config.aspects;
  alias = f: { config, ... }: { config.aspects.ex = f config.aspects; };
  place =
    wrap: f:
    (tree [
      { config.aspects.ex = wrap { num = 2; }; }
      (alias f)
    ]).ex;
  sub = a: { sub = a.other; };
  plain = (place (x: x) sub).sub;
  guarded = place always sub;
  carried = (fire guarded).sub;
  byValue = a: { sub = a.car; };
  carrier = (fire (place always byValue)).sub;
  read =
    c:
    (genMerge.evalModuleTree { } [
      { options.num = option; }
      { config.num = (fire c).num; }
    ]).config.num;
  direct = (tree [ ]).car;
  unplaced = _: { sub = always { fac = [ 9 ]; }; };
  nested = (fire (place always unplaced)).sub;
in
{
  flake.tests.guard-carried-value = {
    test-key = {
      expr = carried.key;
      expected = plain.key;
    };
    test-aspect-key = {
      expr = aspects.aspectKey carried;
      expected = aspects.aspectKey plain;
    };
    test-id = {
      expr = carried.id_hash;
      expected = plain.id_hash;
    };
    test-instance = {
      expr =
        (aspects.instanceOf cnf { } {
          aspect = "x";
          context.enabled = true;
          sources = { };
        } guarded).entry.sub.key;
      expected = plain.key;
    };
    test-sole-survivor = {
      expr =
        (fire
          (tree [
            { config.aspects.ex = v.vocab.whenEq [ "enabled" ] false { num = 2; }; }
            (alias (a: a.other))
          ]).ex
        ).key;
      expected = (tree [ (alias (a: a.other)) ]).ex.key;
    };
    test-carrier-loc = {
      expr = carrier.meta.loc or [ ];
      expected = direct.meta.loc;
    };
    test-carrier-key = {
      expr = aspects.aspectKey carrier;
      expected = aspects.aspectKey direct;
    };
    test-carrier-numbers = {
      expr = read carrier;
      expected = read (place (x: x) byValue).sub;
    };
    test-unplaced-facet = {
      expr =
        (genMerge.evalModuleTree { } [
          facet
          (fire nested).fac
        ]).config.fac;
      expected = [ 9 ];
    };
  };
}
