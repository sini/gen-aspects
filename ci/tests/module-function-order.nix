# WHERE A MODULE FUNCTION'S CONTENT STANDS: where nixpkgs' `submodule` imports it. Every program runs in nixpkgs' module system
# beside gen, without a guard and with one. A letter is a definition: `p` plain, `g` plain or under the guard, `f` a function
# at the aspect, `o` a function above it (nested only: it writes the nested key), `h` a guard at the nested key itself. `m` is what an aspect module writes.
# Read are a declared list and the class content, at an aspect and at a nested one.
#
# RED on the rule before, where a function stood where it was written: every cell. Mutants, each red here: lib/types.nix
# `placedEntry` not importing; the aspect's modules not mounted lower (`lowered`); lib/guard.nix one depth for an
# aspect module at every position; `depths` left out (`h`); the parts of a module's `mkMerge` not turned.
{
  aspects,
  genMerge,
  lib,
  mkSchemaEval,
  ...
}:
let
  strings =
    M: t:
    M.mkOption {
      type = t.listOf t.str;
      default = [ ];
    };
  keySemantics = {
    nixos.category = "class";
    list = {
      category = "channel";
      option = strings genMerge genMerge.types;
    };
  };
  gv = aspects.mkGuardVocab { inherit keySemantics; };
  fire = v: if v.__guard or false then gv.applyGuard { thimble.name = "cortex"; } v else v;
  content = n: {
    list = [ n ];
    nixos.l = [ n ];
  };
  nixpkgsAspect =
    modules:
    lib.types.submodule (
      { name, ... }:
      {
        freeformType = lib.types.lazyAttrsOf (nixpkgsAspect modules);
        imports = modules;
        options.list = strings lib lib.types;
        options.nixos = lib.mkOption {
          type = lib.types.nullOr lib.types.deferredModule;
          default = null;
        };
      }
    );
  class =
    m:
    (lib.evalModules {
      modules = [
        { options.l = strings lib lib.types; }
        m
      ];
    }).config.l;
  read =
    nested: aspect:
    let
      a = if nested then fire (fire aspect).sub else fire aspect;
    in
    builtins.concatStringsSep " " a.list + " | " + builtins.concatStringsSep " " (class a.nixos);
  definition =
    guard: nested: i: k:
    let
      v = content "${k}${toString i}";
      at = x: if nested then { sub = x; } else x;
    in
    if k == "f" then
      at ({ lib, ... }: v)
    else if k == "o" then
      { lib, ... }: at v
    else if k == "g" then
      guard (at v)
    else if k == "h" then
      at (guard v)
    else
      at v;
  # the three readings of one program
  arms =
    modules: nested: guard: letters:
    let
      defs = g: lib.imap0 (definition g nested) (lib.stringToCharacters letters);
      gen =
        g:
        read nested
          (mkSchemaEval {
            inherit keySemantics;
            aspectModules = modules;
            modules = map (d: { config.aspects.ed = d; }) (defs g);
          }).config.aspects.ed;
    in
    {
      nixpkgs =
        read nested
          (lib.evalModules {
            modules = [
              {
                options.aspects = lib.mkOption {
                  type = lib.types.lazyAttrsOf (nixpkgsAspect modules);
                };
              }
            ]
            ++ map (d: { aspects.ed = d; }) (defs (x: x));
          }).config.aspects.ed;
      free = gen (x: x);
      guarded = gen guard;
    };
  own = [ ({ name, ... }: lib.mkIf (name == "ed" || name == "sub") (content "m")) ];
  # the programs whose readings are not one
  apart =
    modules: nested: guard:
    builtins.filter (
      letters:
      let
        r = arms modules nested guard letters;
      in
      !(r.free == r.nixpkgs && r.guarded == r.nixpkgs)
    );
  always = gv.vocab.always;
  top = [
    "gp"
    "fg"
    "gf"
    "gfp"
    "fgp"
    "pfg"
    "gff"
  ];
  below = top ++ [
    "go"
    "og"
    "opg"
    "gof"
    "hf"
    "fh"
    "hfp"
    "hpf"
    "hfg"
    "ghf"
  ];
in
{
  flake.tests.module-function-order = {
    test-as-nixpkgs-reads-it = {
      expr = {
        aspect = apart [ ] false always top;
        nested = apart [ ] true always below;
        aspectBesideAModule = apart own false always top;
        nestedBesideAModule = apart own true always below;
        guardInAGuard = apart own true (b: always (always b)) below;
      };
      expected = {
        aspect = [ ];
        nested = [ ];
        aspectBesideAModule = [ ];
        nestedBesideAModule = [ ];
        guardInAGuard = [ ];
      };
    };
    # the same three programs written out, so that both sides cannot move at once
    test-its-place-written-out = {
      expr = {
        plainThenFunction = arms [ ] false always "gf";
        aspect = arms own false always "gfp";
        nested = arms own true always "gfp";
      };
      expected =
        let
          same = v: {
            nixpkgs = v;
            free = v;
            guarded = v;
          };
        in
        {
          plainThenFunction = same "f1 g0 | g0 f1";
          aspect = same "m f1 g0 p2 | p2 g0 f1 m";
          nested = same "f1 m p2 g0 | g0 p2 m f1";
        };
    };
    # the parts of a module's own `mkMerge`, and a module that module imports
    test-inside-an-aspect-module = {
      expr =
        let
          parts = [
            (
              { name, ... }:
              {
                imports = [ (lib.mkIf (name == "ed" || name == "sub") (content "i")) ];
                config = lib.mkIf (name == "ed" || name == "sub") (
                  lib.mkMerge [
                    (content "a")
                    (content "b")
                  ]
                );
              }
            )
            ({ name, ... }: lib.mkIf (name == "ed" || name == "sub") (content "c"))
          ];
        in
        {
          aspect = apart parts false always top;
          nested = apart parts true always below;
        };
      expected = {
        aspect = [ ];
        nested = [ ];
      };
    };
    # The programs of the cells that pin a function's place elsewhere, in nixpkgs alone. The values are those cells': a change
    # of one side is seen here. `class` and `list` say what is read; a lifted class function is an element of its
    # definition's list.
    test-the-other-cells-programs-in-nixpkgs = {
      expr =
        let
          fn = body: { lib, ... }: body;
          C = n: { nixos.l = [ n ]; };
          I = list: { inherit list; };
          evaluated =
            modules: definitions:
            (lib.evalModules {
              modules = [
                {
                  options.aspects = lib.mkOption {
                    type = lib.types.lazyAttrsOf (nixpkgsAspect modules);
                  };
                }
              ]
              ++ definitions;
            }).config.aspects;
          stock = modules: defs: (evaluated modules (map (d: { aspects.ed = d; }) defs)).ed;
          at = pick: defs: class (pick (stock [ ] defs)).nixos;
          list = pick: defs: (pick (stock [ ] defs)).list;
          here = a: a;
          sub = a: a.sub;
          keyed =
            own:
            fn {
              imports = [ (C "x" // { key = "K"; }) ];
              config = C own;
            };
        in
        {
          module-function-place = {
            after-a-plain-definition = at here [
              (C "p")
              (fn (C "m"))
            ];
            two-functions-import-under-one-key = at here [
              (keyed "m")
              (C "p")
              (keyed "n")
              { }
            ];
            a-returned-import = at here [
              (C "g")
              (fn {
                imports = [ (C "i") ];
                config = C "m";
              })
              (C "p")
            ];
            a-returned-import-at-a-nested-key = at sub [
              { sub = C "p"; }
              {
                sub = fn {
                  imports = [
                    {
                      imports = [ (C "ii") ];
                      config = C "i";
                    }
                  ];
                  config = C "m";
                };
              }
              { sub = C "g"; }
            ];
            config-and-name = at here [
              (C "p")
              ({ name, ... }: C name)
              (C "g")
            ];
            at-a-nested-key-beside-a-guard = at sub [
              { sub = fn (C "m"); }
              { sub = C "p"; }
              { sub = C "g"; }
            ];
          };
          channel-switched-off-random =
            (stock
              [ (I [ "r" ]) ]
              [
                { sub = { }; }
                { sub = fn (I [ "l" ]); }
              ]
            ).sub.list;
          gen-rules = {
            # copied-class-function `moduleFunction`, `below`, `whole`, `slash`
            a-function-after = list here [
              (I [ "[h]" ])
              (fn (I [ "a" ]))
            ];
            whole-configuration = list here [
              (I [ "a" ])
              (fn { config = I [ "[h]" ]; })
            ];
            by-function-below = list sub [
              { sub = I [ "[h]" ]; }
              (fn { sub = I [ "a" ]; })
            ];
            # `main` takes the finished value of `other`, in a module that another imports
            a-carrier-is-spliced =
              (evaluated
                [ ]
                [
                  { aspects.other = { }; }
                  { aspects.other = fn (I [ "T-x" ]); }
                  {
                    imports = [ ({ config, ... }: { aspects.ed = config.aspects.other; }) ];
                  }
                  { aspects.ed = I [ "Q" ]; }
                ]
              ).ed.list;
          };
          gen-delivery-split-aspect = at here [
            (C "attr")
            (fn (C "fn"))
          ];
        };
      expected = {
        module-function-place = {
          after-a-plain-definition = [
            "p"
            "m"
          ];
          two-functions-import-under-one-key = [
            "p"
            "n"
            "m"
            "x"
          ];
          a-returned-import = [
            "p"
            "g"
            "m"
            "i"
          ];
          a-returned-import-at-a-nested-key = [
            "p"
            "g"
            "m"
            "i"
            "ii"
          ];
          config-and-name = [
            "g"
            "p"
            "ed"
          ];
          at-a-nested-key-beside-a-guard = [
            "p"
            "g"
            "m"
          ];
        };
        channel-switched-off-random = [
          "l"
          "r"
        ];
        gen-rules = {
          a-function-after = [
            "a"
            "[h]"
          ];
          whole-configuration = [
            "[h]"
            "a"
          ];
          by-function-below = [
            "[h]"
            "a"
          ];
          a-carrier-is-spliced = [
            "Q"
            "T-x"
          ];
        };
        gen-delivery-split-aspect = [
          "attr"
          "fn"
        ];
      };
    };
    # a function that writes the nested key, and a function at that key, beside a module: no guard anywhere
    test-two-functions-meet-at-a-nested-key = {
      expr = (arms own true (x: x) "of").free;
      expected = (arms own true (x: x) "of").nixpkgs;
    };
  };
}
