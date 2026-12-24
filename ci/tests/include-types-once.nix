# THE INCLUDE-LIST TYPES ARE BUILT ONCE PER CONFIGURATION, AND NO CONFIGURATION SEES ANOTHER'S.
#
# `aspectSubmoduleAt` builds the two list types of `includes` once per cnf (the keyed core's, whose module
# lists are stated empty, and the framework's own), and `cnfRelation` joins a core with a partner by handing
# back the partner. What must hold is value-level: every include element carries exactly the options its own
# framework declares, wherever it is written and whatever else is evaluated beside it.
#
# `read` keeps an element's declared options alone, so an expected value names what each element offers. An
# undeclared key is a nested aspect, never an int, so a lost option cannot read as a kept one. The cost half
# is `include-types` in `ci/tests-process.nix`.
{
  lib,
  aspects,
  genMerge,
  ...
}:
let
  t = genMerge.types;
  inherit (aspects) guard pred;
  onHost = guard (pred.has "host");
  int = n: d: {
    options.${n} = genMerge.mkOption {
      type = t.int;
      default = d;
    };
  };
  base = {
    keySemantics.nixos.category = "class";
    nodeKinds = [
      "host"
      "user"
    ];
  };
  one = base // {
    aspectModules = [ (int "one" 1) ];
  };
  two = base // {
    aspectModules = [ (int "two" 2) ];
  };
  optionOf = c: (aspects.mkAspectSchema c).mkAspectOption { };
  first = c: { options.aspects = optionOf c; };
  # a later declaration of the container states its type alone (two stated defaults are refused)
  later = c: { options.aspects = genMerge.mkOption { inherit (optionOf c) type; }; };
  engines = {
    gen = ms: (genMerge.evalModuleTree { } ms).config;
    nixpkgs = ms: (lib.evalModules { modules = ms; }).config;
  };
  force =
    x:
    let
      r = builtins.tryEval (builtins.deepSeq x x);
    in
    if r.success then r.value else "REFUSED";
  ints = lib.filterAttrs (_: builtins.isInt);
  fired = g: (aspects.mkGuardVocab one).applyGuard { host.name = "h"; } g;
  read =
    x:
    if builtins.isString x then
      x
    else if x.__guard or false then
      { fires = read (fired x); }
    else
      ints x;
  includesOf = ev: ms: force (map read (ev ms).aspects.a.includes);
  elements = [
    "s"
    { }
    { one = 5; }
    { two = 6; }
  ];
  body.aspects.a.includes = elements;

  elementOf = c: ((aspects.aspectSubmodule c).getSubOptions [ ]).includes.type.nestedTypes.elemType;
  # `v` read through a list of the element type `e` alone
  through =
    e: v:
    force (
      map read
        (genMerge.evalModuleTree { } [
          { options.mine = genMerge.mkOption { type = t.listOf e; }; }
          { mine = v; }
        ]).config.mine
    );

  # Every declared option of an answer, to a fixed depth, a refusal in place: what one framework says.
  show =
    d: v:
    if d == 0 then
      "…"
    else if builtins.isFunction v then
      "<fn>"
    else if builtins.isList v then
      map (x: force (show (d - 1) x)) v
    else if builtins.isAttrs v then
      builtins.mapAttrs (_: x: force (show (d - 1) x)) (
        removeAttrs v [
          "_module"
          "sighting"
        ]
      )
    else
      v;
  answer = x: builtins.toJSON (force (show 9 x));
  withArgs = names: one // { moduleArgs = lib.genAttrs names (_: true); };
  withApply =
    f:
    one
    // {
      keySemantics = base.keySemantics // {
        facet = {
          category = "facet";
          option = genMerge.mkOption {
            type = t.int;
            default = 1;
            apply = f;
          };
        };
      };
    };
  pairs = {
    module-lists = [
      (
        one
        // {
          metaModules = [ (int "w" 1) ];
        }
      )
      (
        base
        // {
          aspectModules = [
            (int "one" 100)
            (int "two" 2)
          ];
          metaModules = [ (int "w" 100) ];
        }
      )
    ];
    vocabularies = [
      one
      (
        one
        // {
          closedKeys = true;
          freeformKeys = [ "k" ];
          keySemantics = {
            nixos.category = "channel";
            darwin.category = "class";
          };
        }
      )
    ];
    apply-functions = [
      (withApply (x: x + 1))
      (withApply (x: x + 100))
    ];
    module-arguments = [
      (withArgs [ "config" ])
      (withArgs [
        "config"
        "host"
      ])
    ];
    foreign-option-types = [
      one
      (
        base
        // {
          aspectModules = [
            {
              options.one = lib.mkOption {
                type = lib.types.int;
                default = 100;
              };
              options.sub = lib.mkOption {
                default = { };
                type = lib.types.submodule {
                  options.inner = lib.mkOption {
                    default = [ ];
                    type = lib.types.listOf lib.types.str;
                  };
                };
              };
            }
          ];
        }
      )
    ];
  };
  everyShape.a.includes = [
    "s"
    { nixos.m = 1; }
    { one = 5; }
    { two = 6; }
    { meta.w = "bad"; }
    { facet = 3; }
    { zzz.x = 1; }
    { k.includes = [ { one = 7; } ]; }
    (onHost {
      one = 8;
      includes = [ { nixos.m = 2; } ];
    })
    ({ config, ... }: { nixos.m = config.name; })
    ({ host, ... }: { nixos.m = 3; })
  ];
  mount = at: c: { options.${at} = optionOf c; };
  isolation =
    pair:
    let
      x = builtins.elemAt pair 0;
      y = builtins.elemAt pair 1;
      alone =
        ev: at: c:
        answer
          (ev [
            (mount at c)
            # an unnamed element is keyed by its module's position, so the body keeps the one it has below
            { }
            { ${at} = everyShape; }
          ]).${at};
      beside =
        ev: l: r:
        let
          both = ev [
            (mount "fw" l)
            (mount "fv" r)
            {
              fw = everyShape;
              fv = everyShape;
            }
          ];
        in
        [
          (answer both.fw)
          (answer both.fv)
        ];
      same =
        ev: l: r:
        beside ev l r == [
          (alone ev "fw" l)
          (alone ev "fv" r)
        ];
    in
    {
      besideEqualsAlone = {
        gen = same engines.gen x y;
        genReversed = same engines.gen y x;
        nixpkgs = same engines.nixpkgs x y;
      };
      # the control: at one mount the two answer differently, so either one's types reaching the other shows
      answersDiffer = alone engines.gen "fw" x != alone engines.gen "fw" y;
      # one option both declare
      joined =
        includesOf engines.gen [
          (first x)
          (later y)
          { aspects.a.includes = [ "s" ]; }
        ] == [ "s" ];
    };
  isolated = joined: {
    besideEqualsAlone = {
      gen = true;
      genReversed = true;
      nixpkgs = true;
    };
    answersDiffer = true;
    inherit joined;
  };
in
{
  flake.tests.include-types-once = {
    # Two frameworks with different module lists declare one container: every element offers both lists'
    # options, in either order and beside a third declaration with no list.
    test-two-frameworks-lists-reach-every-element = {
      expr = lib.mapAttrs (_: ev: {
        forward = includesOf ev [
          (first one)
          (later two)
          body
        ];
        reversed = includesOf ev [
          (first two)
          (later one)
          body
        ];
        besideNone = includesOf ev [
          (first base)
          (later two)
          (later one)
          body
        ];
        alone = includesOf ev [
          (first one)
          { aspects.a.includes = lib.take 3 elements; }
        ];
      }) engines;
      expected =
        let
          both = [
            "s"
            {
              one = 1;
              two = 2;
            }
            {
              one = 5;
              two = 2;
            }
            {
              one = 1;
              two = 6;
            }
          ];
        in
        lib.genAttrs [ "gen" "nixpkgs" ] (_: {
          forward = both;
          reversed = both;
          besideNone = both;
          alone = [
            "s"
            { one = 1; }
            { one = 5; }
          ];
        });
    };

    # An option added through the schema extension (`mkAspectModule`) is offered by an aspect, a nested
    # aspect, an inline include and a guard's body, with and without the framework's own module list.
    test-schema-extension-reaches-every-position =
      let
        at =
          c: ev:
          let
            schema = aspects.mkAspectSchema c;
            tree =
              (ev [
                { options.schema = schema.schemaOption; }
                (schema.mkAspectModule { })
                {
                  config.schema.aspect.options.priority = genMerge.mkOption {
                    type = t.int;
                    default = 10;
                  };
                }
                {
                  aspects.a = {
                    priority = 1;
                    includes = [
                      { }
                      { priority = 2; }
                      (onHost { priority = 3; })
                    ];
                    kid.includes = [ { priority = 4; } ];
                  };
                }
              ]).aspects;
          in
          force {
            aspect = tree.a.priority;
            nested = tree.a.kid.priority;
            includes = map read tree.a.includes;
            nestedIncludes = map read tree.a.kid.includes;
          };
        # `own`: what the framework's own list adds to every element
        offered = own: {
          aspect = 1;
          nested = 10;
          includes = [
            ({ priority = 10; } // own)
            ({ priority = 2; } // own)
            { fires.priority = 3; }
          ];
          nestedIncludes = [ ({ priority = 4; } // own) ];
        };
      in
      {
        expr = lib.mapAttrs (_: ev: {
          plain = at base ev;
          withLists = at one ev;
        }) engines;
        expected = lib.genAttrs [ "gen" "nixpkgs" ] (_: {
          plain = offered { };
          withLists = offered { one = 1; };
        });
      };

    # The module lists read from the enclosing evaluation's `config` (ADR-0033): a relation that read a list
    # to decide the join would force `config` while the declarations fold, an infinite recursion.
    test-lists-read-from-config =
      let
        listsIn = {
          options = lib.genAttrs [ "extra" "more" ] (
            _:
            genMerge.mkOption {
              type = t.listOf t.raw;
              default = [ ];
            }
          );
        };
        readsExtra = { config, ... }: first (base // { aspectModules = config.extra; });
        readsMore = { config, ... }: later (base // { aspectModules = config.more; });
        lists = {
          extra = [ (int "one" 1) ];
          more = [ (int "two" 2) ];
        };
      in
      {
        expr = {
          one = includesOf engines.gen [
            listsIn
            readsExtra
            { aspects.a.includes = lib.take 3 elements; }
            { config = { inherit (lists) extra; }; }
          ];
          two = includesOf engines.gen [
            listsIn
            readsExtra
            readsMore
            body
            { config = lists; }
          ];
        };
        expected = {
          one = [
            "s"
            { one = 1; }
            { one = 5; }
          ];
          two = [
            "s"
            {
              one = 1;
              two = 2;
            }
            {
              one = 5;
              two = 2;
            }
            {
              one = 1;
              two = 6;
            }
          ];
        };
      };

    # A framework that redeclares `includes` with the element type under its own check keeps that check
    # through the join with the core's declaration.
    test-a-copied-element-types-own-check-holds =
      let
        redeclared =
          e:
          includesOf engines.gen [
            (first (
              one
              // {
                aspectModules = one.aspectModules ++ [
                  { options.includes = genMerge.mkOption { type = t.listOf e; }; }
                ];
              }
            ))
            { aspects.a.includes = lib.take 3 elements; }
          ];
        # the vocabulary's element type with no list of its own, so no option is declared twice
        e = elementOf base;
      in
      {
        expr = {
          unchanged = redeclared e;
          checked = redeclared (e // { check = _: false; });
          verified = redeclared (e // { verify = v: if builtins.isString v then "no strings" else null; });
        };
        expected = {
          unchanged = [
            "s"
            { one = 1; }
            { one = 5; }
          ];
          checked = "REFUSED";
          verified = "REFUSED";
        };
      };

    # `functor.type` rebuilds from the payload it is given, the nixpkgs protocol's way to rebuild a type:
    # a payload whose module lists were replaced answers with the replacement.
    test-functor-type-reads-an-edited-payload =
      let
        f = (elementOf one).functor;
        rebuilt = p: through (f.type p) [ { } ];
      in
      {
        expr = {
          asPublished = rebuilt f.payload;
          edited = rebuilt (
            f.payload
            // {
              modules = {
                aspectModules = [ (int "two" 2) ];
                metaModules = [ ];
              };
            }
          );
        };
        expected = {
          asPublished = [ { one = 1; } ];
          edited = [ { two = 2; } ];
        };
      };

    # The core's statement is the library's own: a caller's `__core` is refused at the door.
    test-a-callers-core-statement-is-refused = {
      expr = map (c: (builtins.tryEval (builtins.seq (aspects.aspectType c) true)).success) [
        one
        (one // { __core = true; })
      ];
      expected = [
        true
        false
      ];
    };

    # Five pairs of frameworks in one evaluation. Each answers beside the other exactly as it does alone,
    # and a container both declare is joined or refused by the vocabulary, never by the shortcut.
    test-isolated-module-lists = {
      expr = isolation pairs.module-lists;
      expected = isolated true;
    };
    test-isolated-vocabularies = {
      expr = isolation pairs.vocabularies;
      expected = isolated false;
    };
    test-isolated-apply-functions = {
      expr = isolation pairs.apply-functions;
      expected = isolated false;
    };
    test-isolated-module-arguments = {
      expr = isolation pairs.module-arguments;
      expected = isolated false;
    };
    test-isolated-foreign-option-types = {
      expr = isolation pairs.foreign-option-types;
      expected = isolated true;
    };
  };
}
