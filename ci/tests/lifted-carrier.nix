# THE LIFTED CARRIER'S READER (den-hoag-0f82s, lib/types.nix `liftedIncludes`). A framework's loader
# writes the door nodes it lifts from class keys into the table it mounts inside the aspect, under
# `liftCarrierKey`, one definition per lifting module; the `includes` reader places each lifted
# definition as a definition of its own module at default order, exempt from the override filter that
# ranks `includes`. The mount here is a stand-in keyed as gen-rules' (`liftMountKey`), so the reader is
# exercised without a loader; gen-rules' ci carries the loader's cells. Lifted nodes are guard records.
# RED at gen-aspects c15649c: no reader, so every lifted node is absent from `includes`.
{
  genMerge,
  aspects,
  mkSchemaEval,
  prelude,
  ...
}:
let
  M = genMerge;
  ck = aspects.liftCarrierKey or "__lifted";
  mount = {
    key = "gen-rules.lambdasMount";
    # the mount asks for its definitions' module ordinals, as gen-rules' does
    options.lambdas = M.mkOption {
      type = M.lazyAttrsOf M.raw;
      default = { };
      modIndex = true;
    };
  };
  node = d: aspects.guard aspects.pred.always { description = d; };
  q = {
    description = "q";
  };
  r = {
    description = "r";
  };
  # the lifted nodes of definition "1" stand under class `classOne`, of "2" under `classTwo`, so a
  # stamped node is told apart by the class its declaration address names
  def = inc: lifts: {
    config.aspects.main = {
      includes = inc;
      lambdas.${ck} = builtins.listToAttrs (
        map (l: {
          name = if l == "1" then "classOne" else "classTwo";
          value = [ (node l) ];
        }) lifts
      );
    };
  };
  idOf =
    e:
    if e.__guard or false then
      let
        seg = builtins.fromJSON (prelude.last e.meta.loc);
      in
      "L:${if builtins.elem "classOne" seg then "1" else "2"}"
    else
      e.description;
  incOf =
    cnf: mods:
    let
      r = builtins.tryEval (
        let
          v =
            map idOf
              (mkSchemaEval (
                {
                  fixtureKeySemantics = {
                    classOne.category = "class";
                    classTwo.category = "class";
                  };
                  modules = mods;
                }
                // cnf
              )).config.aspects.main.includes;
        in
        builtins.deepSeq v v
      );
    in
    if r.success then r.value else "THROW";
  mounted = {
    aspectModules = [ mount ];
  };
  two = [
    (def [ q ] [ "1" ])
    (def [ r ] [ "2" ])
  ];
in
{
  flake.tests.lifted-carrier = {
    # main's order: each lifted definition after its own module's authored ones
    test-lifted-definitions-stand-in-definition-order = {
      expr = incOf mounted two;
      expected = [
        "q"
        "L:1"
        "r"
        "L:2"
      ];
    };
    # an authored priority on `includes` ranks authored definitions only
    test-a-priority-on-includes-never-ranks-a-lifted-node = {
      expr = {
        force = incOf mounted [
          (def (M.mkForce [ q ]) [ "1" ])
          (def [ r ] [ "2" ])
        ];
        default = incOf mounted [
          (def (M.mkDefault [ q ]) [ "1" ])
          (def [ r ] [ "2" ])
        ];
      };
      expected = {
        force = [
          "q"
          "L:1"
          "L:2"
        ];
        default = [
          "L:1"
          "r"
          "L:2"
        ];
      };
    };
    # the bit gates the reader: true or unsupplied reads it, false leaves `includes` as the merge served it
    test-the-has-lift-bit-gates-the-reader = {
      expr = {
        unsupplied = incOf mounted two;
        at = incOf (mounted // { hasLift = p: p == [ "main" ]; }) two;
        elsewhere = incOf (mounted // { hasLift = p: p == [ "other" ]; }) two;
      };
      expected = {
        unsupplied = [
          "q"
          "L:1"
          "r"
          "L:2"
        ];
        at = [
          "q"
          "L:1"
          "r"
          "L:2"
        ];
        elsewhere = [
          "q"
          "r"
        ];
      };
    };
    # a cnf mounting no carrier table has no reader
    test-no-mount-no-reader = {
      expr = incOf { } [
        { config.aspects.main.includes = [ q ]; }
        { config.aspects.main.includes = [ r ]; }
      ];
      expected = [
        "q"
        "r"
      ];
    };
  };
}
