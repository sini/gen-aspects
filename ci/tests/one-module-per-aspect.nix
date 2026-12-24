# WHAT A FRAMEWORK ADDS TO EVERY ASPECT IS TYPED ONCE, AND NOTHING IT ADDS IS LOST.
#
# With a module list, the payload module alone types the free-form slot and `includes` (lib/types.nix
# `aspectSubmoduleAt`); with none, the keyed core does. The cost half is `include-types` in
# `ci/tests-process.nix`.
{
  lib,
  aspects,
  genMerge,
  ...
}:
let
  t = genMerge.types;
  int =
    d:
    genMerge.mkOption {
      type = t.int;
      default = d;
    };
  base.keySemantics.nixos.category = "class";
  adds = l: base // { aspectModules = l; };
  one = adds [ { options.one = int 1; } ];
  engines = {
    gen = genMerge.evalModuleTree { };
    nixpkgs = ms: lib.evalModules { modules = ms; };
  };
  force =
    x:
    let
      r = builtins.tryEval (builtins.deepSeq x x);
    in
    if r.success then r.value else "REFUSED";
  each = f: lib.mapAttrs (_: f) engines;
  same = x: {
    gen = x;
    nixpkgs = x;
  };
  # aspect `a` under one configuration
  aspectOf =
    c: v: ev:
    (ev [
      { options.aspects = (aspects.mkAspectSchema c).mkAspectOption { }; }
      { aspects.a = v; }
    ]).config.aspects.a;
  # one submodule option declared over two configurations
  twice =
    x: y: ev:
    (ev [
      { options.p = genMerge.mkOption { type = aspects.aspectSubmodule x; }; }
      { options.p = genMerge.mkOption { type = aspects.aspectSubmodule y; }; }
      {
        p = {
          includes = [
            { }
            "s"
          ];
          kid = { };
        };
      }
    ]).config.p;
  ints = lib.filterAttrs (_: builtins.isInt);
  offered =
    p:
    force {
      own = ints p;
      meta = ints p.meta;
      kid = ints p.kid;
      element = ints (builtins.head p.includes);
    };
  reach = own: meta: {
    inherit own meta;
    kid = own;
    element = own;
  };
in
{
  flake.tests.one-module-per-aspect = {
    # Two declarations of one submodule, each with its own lists: both reach the aspect, its `meta`, a nested
    # aspect and an include element, in either order, and beside a declaration with no list.
    test-both-declarations-lists-reach-every-position =
      let
        two = adds [ { options.two = int 2; } ] // {
          metaModules = [ { options.w = int 5; } ];
        };
      in
      {
        expr = each (ev: {
          forward = offered (twice one two ev);
          reversed = offered (twice two one ev);
          besideNone = offered (twice base two ev);
          noneAfter = offered (twice two base ev);
        });
        expected = same rec {
          forward = reach {
            one = 1;
            two = 2;
          } { w = 5; };
          reversed = forward;
          besideNone = reach { two = 2; } { w = 5; };
          noneAfter = besideNone;
        };
      };
    # `metaModules` alone, with no `aspectModules`.
    test-meta-list-alone = {
      expr = each (ev: offered (twice base (base // { metaModules = [ { options.w = int 5; } ]; }) ev));
      expected = same (reach { } { w = 5; });
    };
    # A nested option under `meta` is admitted only where every declaration of `meta` states a type.
    test-an-option-under-meta = {
      expr = each (
        ev: force (ints (aspectOf (adds [ { options.meta.w = int 5; } ]) { meta.tag = 1; } ev).meta)
      );
      expected = same {
        tag = 1;
        w = 5;
      };
    };
    # With no list, with `aspectModules` and with `metaModules` alone, `includes` and the free-form slot are
    # typed: a value that is no list, a stray nested leaf and, under `closedKeys`, an undeclared key are
    # refused; a nested key and an include element are aspects, so each has a key, a switched-off nested key too.
    test-the-slots-are-typed-either-way =
      let
        ask = c: ev: {
          includes = force (aspectOf c { includes = 5; } ev).includes;
          leaf = force (aspectOf c { x.y = 3; } ev).x.y;
          kid = force (aspectOf c { kid.nixos.d = 1; } ev).kid.key;
          element = force (builtins.head (aspectOf c { includes = [ { name = "n"; } ]; } ev).includes ? key);
          # switched off, a nested aspect is the empty one: the slot's other property
          off = force (aspectOf c { kid = genMerge.mkIf false { nixos.d = 1; }; } ev).kid.key;
          closed = force (aspectOf (c // { closedKeys = true; }) { stray.nixos.d = 1; } ev).stray.key;
        };
        typed = {
          includes = "REFUSED";
          leaf = "REFUSED";
          kid = "a/kid";
          off = "a/kid";
          element = true;
          closed = "REFUSED";
        };
      in
      {
        expr = each (ev: {
          none = ask base ev;
          one = ask one ev;
          meta = ask (base // { metaModules = [ { options.w = int 5; } ]; }) ev;
        });
        expected = same {
          none = typed;
          one = typed;
          meta = typed;
        };
      };
    # What an added module writes keeps its order and priority.
    test-added-definitions-keep-order-and-priority = {
      expr = each (
        ev:
        let
          a =
            aspectOf
              (adds [
                { config.includes = genMerge.mkBefore [ "first" ]; }
                ({ config, ... }: {
                  config.includes = [ config.name ];
                  options.up = genMerge.mkOption {
                    type = t.str;
                    default = config.key;
                  };
                })
                {
                  config.includes = genMerge.mkAfter [ "last" ];
                  config.description = genMerge.mkForce "forced";
                }
              ])
              {
                includes = [ "own" ];
                description = "mine";
              }
              ev;
        in
        force {
          up = a.up or "ABSENT";
          inherit (a) description includes;
        }
      );
      expected = same {
        up = "a";
        description = "forced";
        includes = [
          "first"
          "a"
          "own"
          "last"
        ];
      };
    };
    # The options tree names both declaring modules of `includes` and `meta` with a list, and one without.
    test-declarations-are-as-published = {
      expr =
        lib.mapAttrs
          (
            _: c:
            let
              o = (aspects.aspectSubmodule c).getSubOptions [ ];
            in
            map (k: builtins.length o.${k}.declarations) [
              "includes"
              "meta"
              "name"
            ]
          )
          {
            none = base;
            inherit one;
          };
      expected = {
        none = [
          1
          1
          1
        ];
        one = [
          2
          2
          1
        ];
      };
    };
  };
}
