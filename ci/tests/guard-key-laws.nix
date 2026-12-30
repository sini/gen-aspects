{
  aspects,
  genMerge,
  lib,
  mkSchemaEval,
  ...
}:
let
  list = genMerge.mkOption { type = genMerge.types.listOf genMerge.types.int; };
  facet.options.entries = list;
  keySemantics = {
    entries = {
      category = "facet";
      module = facet;
    };
    values = {
      category = "channel";
      option = list;
    };
  };
  guards = aspects.mkGuardVocab { inherit keySemantics; };
  place =
    wrap: bodies:
    (mkSchemaEval {
      inherit keySemantics;
      modules = lib.imap0 (i: body: {
        _file = "source-${toString i}.nix";
        config.aspects.example = wrap body;
      }) bodies;
    }).config.aspects.example;
  guarded = place guards.vocab.always;
  fire = bodies: guards.applyGuard { } (guarded bodies);
  plain = place (body: body);
  typed = [
    { values = genMerge.mkIf true [ 1 ]; }
    {
      values = genMerge.mkMerge [
        [ 2 ]
        [ 3 ]
      ];
    }
  ];
  read =
    key: modules:
    let
      e = genMerge.evalModuleTree { } modules;
    in
    {
      value = e.config.${key};
      files = e.options.${key}.files;
    };
  rebuiltStamp =
    overrides:
    let
      f = (aspects.aspectType { inherit keySemantics; }).functor;
      type = f.type (f.payload // { modules = f.payload.modules // overrides; });
    in
    (genMerge.evalModuleTree { } [
      { options.sample = genMerge.mkOption { inherit type; }; }
      { config.sample = guards.vocab.always { values = [ 1 ]; }; }
    ]).config.sample.meta.keyLaws;
  one = {
    entries = [ 1 ];
  };
  two = {
    entries = [ 2 ];
  };
in
{
  flake.tests.guard-key-laws = {
    test-rebuild-keeps-vocabulary = {
      expr = rebuiltStamp { aspectModules = [ { options.extra = list; } ]; };
      expected = {
        entries = "module";
        values = "typed";
      };
    };
    test-rebuild-changes-vocabulary = {
      expr = rebuiltStamp { keySemantics.values.category = "channel"; };
      expected = {
        values = "raw";
      };
    };
    test-module-at-one = {
      expr = read "entries" [
        facet
        (fire [ one ]).entries
      ];
      expected = {
        value = [ 1 ];
        files = [ "source-0.nix" ];
      };
    };
    test-module-at-many = {
      expr = read "entries" [
        facet
        (fire [
          one
          two
        ]).entries
      ];
      expected = {
        value =
          (plain [
            one
            two
          ]).entries;
        files = [
          "source-0.nix"
          "source-1.nix"
        ];
      };
    };
    test-nested-module-at-one = {
      expr = read "entries" [
        facet
        (fire [ { child = one; } ]).child.entries
      ];
      expected = {
        value = [ 1 ];
        files = [ "source-0.nix" ];
      };
    };
    test-typed-definitions = {
      expr = read "values" [
        { options.values = list; }
        { config.values = (fire typed).values; }
      ];
      expected = {
        value = (plain typed).values;
        files = [
          "source-0.nix"
          "source-1.nix"
          "source-1.nix"
        ];
      };
    };
    test-law-stamps = {
      expr = map (bs: (guarded bs).meta.keyLaws) [
        [ one ]
        [
          one
          two
        ]
      ];
      expected =
        let
          laws = {
            classOne = "class";
            classTwo = "class";
            entries = "module";
            values = "typed";
          };
        in
        [
          laws
          laws
        ];
    };
  };
}
