# A module function is a definition of its aspect: beside other definitions it gives what its body gives when
# written plain, in priority and value, with or without a guard among them, and it stands after the plain ones, as
# nixpkgs imports it (`module-function-order.nix`). Each cell that can
# be, is compared with that plain twin (`f` the identity); the literal beside it keeps both from moving at once.
#
# RED at gen-aspects 2a3bc6d5: every cell but those marked CONTROL. There the function became an unnamed include of
# the aspect, so its content was a child's.
{
  aspects,
  genMerge,
  lib,
  mkSchemaEval,
  ...
}:
let
  inherit (aspects) guard pred mkGuardVocab;
  inherit (genMerge)
    mkBefore
    mkDefault
    mkForce
    mkIf
    mkMerge
    mkOption
    types
    ;
  keySemantics.nixos.category = "class";
  fn = body: { lib, ... }: body;
  id = body: body;
  L = n: { nixos.l = [ n ]; };
  evalWith =
    aspectModules: defs:
    (mkSchemaEval {
      inherit aspectModules keySemantics;
      modules = map (d: { config.aspects.main = d; }) defs;
    }).config.aspects.main;
  aspect = evalWith [ ];
  g = guard (pred.has "host");
  fired =
    a:
    if a.__guard or false then
      (mkGuardVocab { inherit keySemantics; }).applyGuard { host.name = "x"; } a
    else
      a;
  list =
    m:
    if m == null then
      [ ]
    else
      (lib.evalModules {
        modules = [
          {
            options.l = lib.mkOption {
              type = lib.types.listOf lib.types.str;
              default = [ ];
            };
          }
          m
        ];
      }).config.l;
  own = defs: list ((fired (aspect defs)).nixos or null);
  incs = defs: (fired (aspect defs)).includes;
  sub = defs: list ((fired (aspect defs)).sub.nixos or null);
  # the program, and its plain twin
  both = read: program: {
    function = read (program fn);
    plain = read (program id);
  };
  same = v: {
    function = v;
    plain = v;
  };
in
{
  flake.tests.module-function-place = {
    test-before-a-plain-definition = {
      expr = both own (f: [
        (f (L "m"))
        (L "p")
      ]);
      expected = same [
        "p"
        "m"
      ];
    };
    # the function is imported one level lower, so it stands after the plain definition wherever it is written
    test-after-a-plain-definition = {
      expr = both own (f: [
        (L "p")
        (f (L "m"))
      ]);
      expected = {
        function = [
          "p"
          "m"
        ];
        plain = [
          "m"
          "p"
        ];
      };
    };
    test-beside-a-guard = {
      expr = both own (f: [
        (f (L "m"))
        (g (L "g"))
        (L "p")
      ]);
      expected = same [
        "p"
        "g"
        "m"
      ];
    };
    # What an aspect module writes stands where nixpkgs' `submodule` puts it: after a plain definition, and before a
    # function ALONE at a nested key, which is imported one level lower. At the aspect itself the two forms agree. RED
    # before: `[ "f" "m" ]` for the nested function.
    test-an-aspect-modules-place-beside-a-lone-definition =
      let
        module =
          { name, ... }:
          {
            nixos.l = lib.optional (name == "main" || name == "sub") "m";
          };
        at = read: defs: list (read (evalWith [ module ] defs)).nixos;
        top = at (a: a);
        nested = at (a: a.sub);
      in
      {
        expr = {
          top = both top (f: [ (f (L "f")) ]);
          nested = both nested (f: [ { sub = f (L "f"); } ]);
        };
        expected = {
          top = same [
            "f"
            "m"
          ];
          nested = {
            function = [
              "m"
              "f"
            ];
            plain = [
              "f"
              "m"
            ];
          };
        };
      };
    test-its-list-priorities-count = {
      expr = {
        before = both incs (f: [
          (f { includes = mkBefore [ "m" ]; })
          { includes = [ "p" ]; }
          (g { includes = [ "g" ]; })
        ]);
        force = both incs (f: [
          (f { includes = mkForce [ "m" ]; })
          { includes = [ "p" ]; }
        ]);
      };
      expected = {
        before = same [
          "m"
          "p"
          "g"
        ];
        force = same [ "m" ];
      };
    };
    test-config-and-name-are-the-aspects = {
      expr = own [
        (L "p" // { description = "D"; })
        ({ config, aspect, ... }: L "${aspect.name}-${config.description}")
        (g (L "g"))
      ];
      expected = [
        "g"
        "p"
        "main-D"
      ];
    };
    test-a-returned-import-stands-after-every-definition = {
      expr = own [
        (g (L "g"))
        (fn {
          imports = [ (L "i") ];
          config = L "m";
        })
        (L "p")
      ];
      expected = [
        "p"
        "g"
        "m"
        "i"
      ];
    };
    test-an-option-it-declares-takes-a-siblings-value = {
      expr = own [
        (
          { config, ... }:
          {
            options.foo = mkOption {
              type = types.int;
              default = 3;
            };
            config = L "foo${toString config.foo}";
          }
        )
        (L "p" // { foo = 4; })
        (g (L "g"))
      ];
      expected = [
        "g"
        "p"
        "foo4"
      ];
    };
    test-at-a-nested-key-beside-a-guard = {
      expr = {
        among = both sub (f: [
          { sub = f (L "m"); }
          { sub = L "p"; }
          (g { sub = L "g"; })
        ]);
        # the function's condition fails, or it stands alone under a low priority
        off = both sub (f: [
          (L "p" // { sub = mkIf false (f (L "m")); })
          (g { sub = L "g"; })
        ]);
        default = both sub (f: [
          (L "p" // { sub = mkDefault (f (L "m")); })
          (g (L "g"))
        ]);
      };
      expected = {
        among = {
          function = [
            "p"
            "g"
            "m"
          ];
          plain = [
            "m"
            "p"
            "g"
          ];
        };
        off = same [ "g" ];
        default = same [ "m" ];
      };
    };
    # A property left standing once a definition's priority is taken off: the content law reads the aspect under
    # it, never the property record. RED before: `sub` was the record's own keys, and its content was lost.
    test-a-stacked-property-at-a-nested-key-beside-a-guard = {
      expr =
        let
          under =
            wrap:
            both sub (f: [
              { sub = wrap (f (L "m")); }
              (g (L "g"))
            ]);
        in
        {
          forceMerge = under (v: mkForce (mkMerge [ v ]));
          forceIf = under (v: mkForce (mkIf true v));
          defaultMerge = under (v: mkDefault (mkMerge [ v ]));
        };
      expected = {
        forceMerge = same [ "m" ];
        forceIf = same [ "m" ];
        defaultMerge = same [ "m" ];
      };
    };
    # `returned` stands where the function stands, so its reader asks no list above it
    test-what-a-function-returned-stands-at-its-position = {
      expr =
        let
          p = aspects.carrierPositions (aspect [
            { sub = fn (L "m"); }
            { includes = throw "the aspect's own list was read"; }
            (g (L "g"))
          ]);
        in
        {
          above = p.returned;
          there = map builtins.attrNames p.nested.sub.returned;
        };
      expected = {
        above = [ ];
        there = [ [ "nixos" ] ];
      };
    };
    test-alone-beside-an-aspect-module = {
      expr = both (defs: list (evalWith [ (L "am") ] defs).nixos) (f: [ (f (L "m")) ]);
      expected = same [
        "m"
        "am"
      ];
    };
    # CONTROL: reading the fragments of a carrier applies no function
    test-listing-a-carriers-fragments-applies-no-function = {
      expr =
        map (f: f.kind)
          (aspect [
            (L "p")
            (fn (throw "applied"))
            (g (L "g"))
          ]).fragments;
      expected = [
        "record"
        "unconditional"
        "unconditional"
      ];
    };
    # A returned import stands after every definition of its position, at every level, and one two functions
    # share arrives once. RED before (a nested position): the import stood ahead of its importer.
    test-a-returned-import-stands-last-at-a-nested-key = {
      expr =
        let
          imp = fn {
            imports = [
              {
                imports = [ (L "ii") ];
                config = L "i";
              }
            ];
            config = L "m";
          };
          at =
            guarded:
            [
              { sub = L "p"; }
              { sub = imp; }
            ]
            ++ lib.optional guarded (g {
              sub = L "g";
            });
          low = defs: list ((fired (aspect defs)).sub.low.nixos or null);
        in
        {
          alone = sub (at false);
          guarded = sub (at true);
          deeper = low [
            { sub.low = imp; }
            (g (L "g"))
          ];
        };
      expected = {
        alone = [
          "p"
          "m"
          "i"
          "ii"
        ];
        guarded = [
          "p"
          "g"
          "m"
          "i"
          "ii"
        ];
        deeper = [
          "m"
          "i"
          "ii"
        ];
      };
    };
    # CONTROL: one module two functions import under one key arrives once, beside a guard as without one
    test-a-module-two-functions-import-under-one-key-arrives-once = {
      expr =
        let
          keyed =
            own:
            fn {
              imports = [ (L "x" // { key = "K"; }) ];
              config = L own;
            };
          defs = [
            (keyed "m")
            (L "p")
            (keyed "n")
          ];
        in
        {
          alone = own defs;
          guarded = own (defs ++ [ (g { }) ]);
        };
      expected =
        let
          v = [
            "p"
            "n"
            "m"
            "x"
          ];
        in
        {
          alone = v;
          guarded = v;
        };
    };
    # What a module may not say is refused beside a guard as without one. RED before: it was gone, with no message.
    test-what-a-module-may-not-say-is-refused-beside-a-guard = {
      expr =
        let
          refused = v: !(builtins.tryEval (builtins.deepSeq v null)).success;
          each = defs: {
            alone = refused (own defs);
            guarded = refused (own (defs ++ [ (g (L "g")) ]));
          };
        in
        {
          beside-options = each [
            (fn (
              L "m"
              // {
                options.foo = mkOption {
                  type = types.int;
                  default = 3;
                };
              }
            ))
            (L "p")
          ];
          beside-config = each [
            (fn {
              config = L "m";
              confg = L "z";
            })
            (L "p")
          ];
          control = each [
            (fn (L "m"))
            (L "p")
          ];
        };
      expected =
        let
          both' = v: {
            alone = v;
            guarded = v;
          };
        in
        {
          beside-options = both' true;
          beside-config = both' true;
          control = both' false;
        };
    };
    # The arguments are those of the aspect the function stands in, at every level, with every unconditional
    # definition in them, and the same with a guard as without
    test-a-functions-arguments-are-its-own-aspects = {
      expr =
        let
          say =
            { config, aspect, ... }:
            L "${aspect.name}:${config.description}:${toString (builtins.length config.includes)}:${toString (config.foo or "-")}";
          defs = [
            say
            { sub = say; }
            { sub.low = say; }
            {
              sub = { lib, ... }: {
                options.foo = mkOption {
                  type = types.int;
                  default = 3;
                };
              };
            }
            {
              description = "top";
              includes = [ { name = "a"; } ];
              sub.description = "mid";
              sub.low.description = "low";
              sub.low.includes = [
                { name = "b"; }
                { name = "c"; }
              ];
            }
          ];
          read =
            defs:
            let
              a = fired (aspect defs);
            in
            map (v: list (v.nixos or null)) [
              a
              (a.sub or { })
              (a.sub.low or { })
            ];
        in
        {
          alone = read defs;
          guarded = read (defs ++ [ (g { includes = [ ]; }) ]);
        };
      expected =
        let
          v = [
            [ "main:top:1:-" ]
            [ "sub:mid:0:3" ]
            [ "low:low:2:-" ]
          ];
        in
        {
          alone = v;
          guarded = v;
        };
    };
    # What an ASPECT MODULE defines reaches an aspect with a guard as it reaches one without (den-hoag-32jgz, OQ-B1 "A as
    # content"): a declared key, and class content beside a module function or a plain definition, each the value of the
    # same program with the guard written plain (T4). A stronger definition still decides alone. RED before: on main,
    # handed out short with no message; on joint-5086bf83, refused by name.
    test-an-aspect-modules-contribution-is-never-dropped-in-silence =
      let
        ks = keySemantics // {
          chan = {
            category = "channel";
            option = mkOption {
              type = types.listOf types.str;
              default = [ ];
            };
          };
        };
        read =
          contribution: k: defs:
          builtins.tryEval (
            let
              v =
                (
                  (mkGuardVocab {
                    keySemantics = ks;
                    aspectModules = [ contribution ];
                  }).applyGuard
                    { host.name = "x"; }
                    (mkSchemaEval {
                      keySemantics = ks;
                      aspectModules = [ contribution ];
                      modules = map (d: { config.aspects.main = d; }) (defs ++ [ (g (L "g")) ]);
                    }).config.aspects.main
                ).${k};
              r = if k == "nixos" then list v else v;
            in
            builtins.deepSeq r r
          );
        chan = { name, ... }: { config.chan = [ "m-${name}" ]; };
        mild = { name, ... }: { config.chan = mkDefault [ "m-${name}" ]; };
      in
      {
        expr = {
          declared = both (d: (read chan "chan" d).value) (f: [ (f { chan = [ "l" ]; }) ]);
          outranked = both (d: (read chan "chan" d).value) (f: [ (f { chan = mkForce [ "l" ]; }) ]);
          default = both (d: (read mild "chan" d).value) (f: [ (f { chan = [ "l" ]; }) ]);
          class = both (d: (read (L "am") "nixos" d).value) (f: [ (f (L "m")) ]);
          other = both (d: (read chan "nixos" d).value) (f: [ (f (L "m")) ]);
        };
        expected = {
          # the module's channel definition before the aspect's own, as T4 orders them
          declared = same [
            "m-main"
            "l"
          ];
          outranked = same [ "l" ];
          default = same [ "l" ];
          # the module's class content after the aspect's own; the plain form, short on main, is whole too
          class = same [
            "g"
            "m"
            "am"
          ];
          other = same [
            "g"
            "m"
          ];
        };
      };
    # The same at a NESTED aspect, and for a module the SCHEMA declares (`schema.aspect`), which only the aspect's own
    # type knows: applied at the nested aspect, with its own name, as T4 applies it. RED before: on main `[ "l" ]`,
    # without the module's part and without a message; on joint-5086bf83, refused by name.
    # `off`: below a guard, a lone nested guard whose declared key is switched off reads the option's default, as without the
    # guards; before, the raw `mkIf` came out.
    test-a-nested-aspect-says-what-it-would-lose =
      let
        ks = keySemantics // {
          chan = {
            category = "channel";
            option = mkOption {
              type = types.listOf types.str;
              default = [ ];
            };
          };
        };
        read =
          {
            contribution ? { },
            schema ? { },
          }:
          k: defs:
          let
            fire =
              a:
              if a.__guard or false then
                (mkGuardVocab { keySemantics = ks; }).applyGuard { host.name = "x"; } a
              else
                a;
            main =
              (mkSchemaEval {
                keySemantics = ks;
                aspectModules = [ contribution ];
                modules = [ { config.schema.aspect = schema; } ] ++ map (d: { config.aspects.main = d; }) defs;
              }).config.aspects.main;
            v = (fire (fire main).sub).${k};
          in
          builtins.tryEval (builtins.deepSeq v v);
        nested = k: f: [
          (g (L "g"))
          (f { sub.${k} = [ "l" ]; })
          { sub = g (L "h"); }
        ];
        contribution = { name, ... }: { config.chan = [ "m-${name}" ]; };
        schema =
          { name, ... }:
          {
            options.own = mkOption {
              type = types.listOf types.str;
              default = [ ];
            };
            config.own = [ "s-${name}" ];
          };
      in
      {
        expr = {
          module = both (d: (read { inherit contribution; } "chan" d).value) (nested "chan");
          schema = both (d: (read { inherit schema; } "own" d).value) (nested "own");
          neither = both (d: (read { } "chan" d).value) (nested "chan");
          off =
            map
              (
                h:
                (read { } "chan" [
                  (h (L "g"))
                  (L "a")
                  { sub = h { chan = mkIf false [ "l" ]; }; }
                ]).value
              )
              [
                g
                id
              ];
        };
        expected = {
          module = same [
            "m-sub"
            "l"
          ];
          schema = same [
            "s-sub"
            "l"
          ];
          neither = same [ "l" ];
          off = [
            [ ]
            [ ]
          ];
        };
      };
    # An aspect module beside a guard reads a NESTED aspect the instance holds as the aspect type reads it: a key no
    # definition sets there is that position's declared default, as in the program with the guard written plain and in
    # nixpkgs' module system. Live, switched off at the top, in a lone guard, and deeper. `set` is the control: a key
    # the definitions do set. RED before (den-hoag-32jgz content half): "nosub", the nested position without defaults.
    test-a-module-reads-a-nested-aspects-default-beside-a-guard =
      let
        ks = keySemantics // {
          lst = {
            category = "channel";
            option = mkOption {
              type = types.listOf types.str;
              default = [ "d" ];
            };
          };
          w = {
            category = "channel";
            option = mkOption {
              type = types.raw;
              default = "none";
            };
          };
        };
        peek = { config, ... }: {
          config.w = {
            sub = config.sub.lst or "nosub";
            deep = config.sub.deep.lst or "nosub";
            name = config.sub.name or "noname";
          };
        };
        read =
          defs:
          let
            a =
              (mkSchemaEval {
                keySemantics = ks;
                aspectModules = [ peek ];
                modules = map (d: { config.aspects.main = d; }) defs;
              }).config.aspects.main;
          in
          (
            if a.__guard or false then
              (mkGuardVocab {
                keySemantics = ks;
                aspectModules = [ peek ];
              }).applyGuard
                { host.name = "x"; }
                a
            else
              a
          ).w;
        program = h: {
          live = read [
            { sub.deep.nixos.a = 1; }
            (h (L "g"))
          ];
          off = read [
            {
              w = mkIf false { };
              sub.deep.nixos.a = 1;
            }
            (h (L "g"))
          ];
          lone = read [ (h (L "g" // { sub.deep.nixos.b = 1; })) ];
          set = read [
            {
              sub.lst = [ "a" ];
              sub.deep.lst = [ "b" ];
            }
            (h (L "g"))
          ];
        };
      in
      {
        expr = {
          guarded = program g;
          plain = program id;
        };
        expected =
          let
            d = {
              sub = [ "d" ];
              deep = [ "d" ];
              name = "sub";
            };
            v = {
              live = d;
              off = d;
              lone = d;
              set = d // {
                sub = [ "a" ];
                deep = [ "b" ];
              };
            };
          in
          {
            guarded = v;
            plain = v;
          };
      };
    # The arguments an aspect module beside a guard is applied with: the plain values the aspect modules set in
    # `_module.args`, as without a guard; one nobody sets is refused by name where it is read, catchably, and a read
    # of another key does not meet it. RED before: "called without required argument", an abort past `tryEval`.
    test-a-module-beside-a-guard-takes-the-module-args =
      let
        ks = keySemantics // {
          lst.category = "channel";
          w = {
            category = "channel";
            option = mkOption {
              type = types.raw;
              default = "none";
            };
          };
          v = {
            category = "channel";
            option = mkOption {
              type = types.raw;
              default = "none";
            };
          };
        };
        mods = [
          { config._module.args.held = "H"; }
          ({ held, ... }: { config.w = held; })
          ({ unset, ... }: { config.v = unset; })
        ];
        read =
          k: defs:
          let
            a =
              (mkSchemaEval {
                keySemantics = ks;
                aspectModules = mods;
                modules = map (d: { config.aspects.main = d; }) defs;
              }).config.aspects.main;
            t = builtins.tryEval (
              builtins.deepSeq
                (
                  if a.__guard or false then
                    (mkGuardVocab {
                      keySemantics = ks;
                      aspectModules = mods;
                    }).applyGuard
                      { host.name = "x"; }
                      a
                  else
                    a
                ).${k}
                true
            );
          in
          if t.success then
            (
              if a.__guard or false then
                (mkGuardVocab {
                  keySemantics = ks;
                  aspectModules = mods;
                }).applyGuard
                  { host.name = "x"; }
                  a
              else
                a
            ).${k}
          else
            "refused";
        program = h: {
          untouched = read "lst" [
            { lst = [ "l" ]; }
            (h (L "g"))
          ];
          held = read "w" [
            { lst = [ "l" ]; }
            (h (L "g"))
          ];
          unset = read "v" [
            { lst = [ "l" ]; }
            (h (L "g"))
          ];
        };
      in
      {
        expr = {
          guarded = program g;
          plain = program id;
        };
        expected =
          let
            v = {
              untouched = [ "l" ];
              held = "H";
              unset = "refused";
            };
          in
          {
            guarded = v;
            plain = v;
          };
      };
    # A module beside a guard that READS a declared key whose definitions leave no value (`mkForce (mkIf false ..)`)
    # is refused by name, catchably, as the aspect without a guard refuses that key; a module that does not read it
    # is served. RED before: the raw property record was handed to the reader, an abort past `tryEval`.
    test-a-module-reading-a-key-with-no-value-is-refused-by-name =
      let
        ks = keySemantics // {
          chan = {
            category = "channel";
            option = mkOption {
              type = types.listOf types.str;
              default = [ "d" ];
            };
          };
          chanRaw = {
            category = "channel";
            option = mkOption {
              type = types.raw;
              default = "none";
            };
          };
        };
        reader = { config, ... }: { config.nixos.l = [ "r${toString (builtins.length config.chan)}" ]; };
        # a raw-typed key: no type merge refuses the property record, so only the view's own refusal stands
        # between the reader and a silent `true`
        rawReader = { config, ... }: {
          config.nixos.l = [ (if builtins.isAttrs config.chanRaw then "attrs" else "value") ];
        };
        other = _: { config.nixos.l = [ "o" ]; };
        read =
          m: defs:
          let
            a =
              (mkSchemaEval {
                keySemantics = ks;
                aspectModules = [ m ];
                modules = map (d: { config.aspects.main = d; }) defs;
              }).config.aspects.main;
            f =
              if a.__guard or false then
                (mkGuardVocab {
                  keySemantics = ks;
                  aspectModules = [ m ];
                }).applyGuard
                  { host.name = "x"; }
                  a
              else
                a;
            t = builtins.tryEval (
              let
                r = list (f.nixos or null);
              in
              builtins.deepSeq r r
            );
          in
          if t.success then t.value else "refused";
        program = h: {
          reader = read reader [
            (L "p" // { chan = mkForce (mkIf false [ "o" ]); })
            (h (L "g"))
          ];
          other = read other [
            (L "p" // { chan = mkForce (mkIf false [ "o" ]); })
            (h (L "g"))
          ];
        };
      in
      {
        expr = {
          guarded = program g;
          plain = program id;
          # guarded only: without a guard gen-merge hands a raw key's unresolved property record to the reader
          raw = read rawReader [
            (L "p" // { chanRaw = mkForce (mkIf false "o"); })
            (g (L "g"))
          ];
        };
        expected =
          let
            v = {
              reader = "refused";
              other = [
                "g"
                "p"
                "o"
              ];
            };
          in
          {
            guarded = v;
            plain = v;
            raw = "refused";
          };
      };
    # A module's `includes` and class content stand where they stand without a guard, at the instance and at a nested
    # authored position: the `includes` value is the module's then the author's, as in T4 and in nixpkgs' submodule,
    # and class content the author's then the module's. RED before: beside a guard the `includes` came author-first,
    # so the delivered order was `a x` where T4 and nixpkgs deliver `x a`; at a nested position class content too.
    test-a-modules-includes-stand-where-they-stand-without-a-guard =
      let
        m =
          { name, ... }:
          {
            config.includes = [ "a-${name}" ];
            config.nixos.l = [ "m-${name}" ];
          };
        read =
          defs:
          let
            a =
              (mkSchemaEval {
                inherit keySemantics;
                aspectModules = [ m ];
                modules = map (d: { config.aspects.main = d; }) defs;
              }).config.aspects.main;
            fire =
              x:
              if x.__guard or false then
                (mkGuardVocab {
                  inherit keySemantics;
                  aspectModules = [ m ];
                }).applyGuard
                  { host.name = "x"; }
                  x
              else
                x;
            f = fire a;
          in
          {
            top = f.includes;
            sub = (fire f.sub).includes;
            subClass = list ((fire f.sub).nixos or null);
          };
        program =
          h:
          read [
            {
              includes = [ "x" ];
              sub = L "s" // {
                includes = [ "y" ];
              };
            }
            (h (L "g"))
          ];
      in
      {
        expr = {
          guarded = program g;
          plain = program id;
        };
        expected =
          let
            v = {
              top = [
                "a-main"
                "x"
              ];
              sub = [
                "a-sub"
                "y"
              ];
              subClass = [
                "s"
                "m-sub"
              ];
            };
          in
          {
            guarded = v;
            plain = v;
          };
      };
    # A module beside a guard that reads a GUARD HELD BY VALUE inside a key's value (in a list, an attrset, a
    # function's result) is refused by name: that guard fires on its own, so its value is not known here. Without any
    # guard the same reading is served. RED before (den-hoag-32jgz F6): the raw guard record was read, a silent "no".
    test-a-module-reading-a-guard-held-by-value-is-refused-by-name =
      let
        raw = {
          category = "channel";
          option = mkOption {
            type = types.raw;
            default = "none";
          };
        };
        ks = keySemantics // {
          hold = raw;
          w = raw;
          lst = {
            category = "channel";
            option = mkOption {
              type = types.listOf types.str;
              default = [ ];
            };
          };
        };
        no = x: x.lst or "no";
        read =
          h: put: f:
          let
            m = { config, ... }: { config.w = f config; };
            cfg =
              (mkSchemaEval {
                keySemantics = ks;
                aspectModules = [ m ];
                modules = [
                  { config.aspects.two.lst = [ "a" ]; }
                  { config.aspects.two = h { lst = [ "g" ]; }; }
                  ({ config, ... }: { config.aspects.main = put config.aspects.two; })
                  { config.aspects.main = h (L "g"); }
                ];
              }).config.aspects;
            a = cfg.main;
            fired =
              if a.__guard or false then
                (mkGuardVocab {
                  keySemantics = ks;
                  aspectModules = [ m ];
                }).applyGuard
                  { host.name = "x"; }
                  a
              else
                a;
            t = builtins.tryEval (builtins.deepSeq fired.w fired.w);
          in
          if t.success then t.value else "refused";
        program = h: {
          list = read h (two: { hold = [ two ]; }) (c: map no c.hold);
          attrs = read h (two: { hold.x = two; }) (c: no c.hold.x);
          function = read h (two: { hold = _: two; }) (c: no (c.hold 1));
        };
      in
      {
        expr = {
          guarded = program g;
          plain = program id;
        };
        expected = {
          guarded = {
            list = "refused";
            attrs = "refused";
            function = "refused";
          };
          plain = {
            list = [
              [
                "a"
                "g"
              ]
            ];
            attrs = [
              "a"
              "g"
            ];
            function = [
              "a"
              "g"
            ];
          };
        };
      };
    # A module beside a guard reads a declared key as its option gives it: a submodule option's defaulted field is
    # there, as in nixpkgs' module system (`nixpkgs` row, the oracle) and in the aspect without a guard. RED before
    # (den-hoag-32jgz F7): the raw definition `{ a = "x"; }` was handed over, "attribute 'b' missing", an abort.
    test-a-module-reads-a-submodule-options-default-field-beside-a-guard =
      let
        sfOpt =
          M:
          M.mkOption {
            type = M.types.submodule {
              options.a = M.mkOption {
                type = M.types.str;
                default = "A";
              };
              options.b = M.mkOption {
                type = M.types.str;
                default = "B";
              };
            };
            default = { };
          };
        ks = keySemantics // {
          sf = {
            category = "channel";
            option = sfOpt genMerge;
          };
          w = {
            category = "channel";
            option = mkOption {
              type = types.raw;
              default = "none";
            };
          };
        };
        m = { config, ... }: { config.w = "${config.sf.a}/${config.sf.b}"; };
        read =
          defs:
          let
            a =
              (mkSchemaEval {
                keySemantics = ks;
                aspectModules = [ m ];
                modules = map (d: { config.aspects.main = d; }) defs;
              }).config.aspects.main;
            t = builtins.tryEval (
              let
                v =
                  (
                    if a.__guard or false then
                      (mkGuardVocab {
                        keySemantics = ks;
                        aspectModules = [ m ];
                      }).applyGuard
                        { host.name = "x"; }
                        a
                    else
                      a
                  ).w;
              in
              builtins.deepSeq v v
            );
          in
          if t.success then t.value else "refused";
        nixpkgs =
          (lib.evalModules {
            modules = [
              {
                options.sf = sfOpt lib;
                options.w = lib.mkOption { type = lib.types.raw; };
              }
              m
              { sf.a = "x"; }
            ];
          }).config.w;
      in
      {
        expr = {
          guarded = read [
            { sf.a = "x"; }
            (g (L "g"))
          ];
          lone = read [ (g (L "g" // { sf.a = "x"; })) ];
          plain = read [
            { sf.a = "x"; }
            (L "g")
          ];
          inherit nixpkgs;
        };
        expected = {
          guarded = "x/B";
          lone = "x/B";
          plain = "x/B";
          nixpkgs = "x/B";
        };
      };
    # An option an aspect module declares, whose `apply` reads the module's `name`, is read beside a guard with the
    # aspect's own name, as without a guard and in nixpkgs' submodule. RED before: the view took the option's type and
    # `apply` from the aspect type's records, declared at the placeholder name, so `apply` gave the silent `t-‹name›`.
    test-a-declared-options-apply-reads-the-aspects-own-name =
      let
        decl =
          M:
          { name, ... }:
          {
            options.tag = M.mkOption {
              type = M.types.listOf M.types.str;
              default = [ "d-${name}" ];
              apply = x: x ++ [ "t-${name}" ];
            };
          };
        wOpt =
          M:
          M.mkOption {
            type = M.types.raw;
            default = "none";
          };
        ks = keySemantics // {
          w = {
            category = "channel";
            option = wOpt genMerge;
          };
        };
        rdTag = { config, ... }: { config.w = config.tag; };
        read =
          m: defs:
          let
            mods = [
              (decl genMerge)
              m
            ];
            a =
              (mkSchemaEval {
                keySemantics = ks;
                aspectModules = mods;
                modules = map (d: { config.aspects.main = d; }) defs;
              }).config.aspects.main;
            t = builtins.tryEval (
              let
                v =
                  (
                    if a.__guard or false then
                      (mkGuardVocab {
                        keySemantics = ks;
                        aspectModules = mods;
                      }).applyGuard
                        { host.name = "x"; }
                        a
                    else
                      a
                  ).w;
              in
              builtins.deepSeq v v
            );
          in
          if t.success then t.value else "refused";
        nixpkgs =
          m: def:
          (lib.evalModules {
            modules = [
              {
                options.aspects = lib.mkOption {
                  type = lib.types.attrsOf (
                    lib.types.submodule [
                      (decl lib)
                      { options.w = wOpt lib; }
                      m
                    ]
                  );
                };
                config.aspects.main = def;
              }
            ];
          }).config.aspects.main.w;
        program = h: {
          set = read rdTag [
            { tag = [ "l" ]; }
            (h (L "g"))
          ];
          unset = read rdTag [
            (L "p")
            (h (L "g"))
          ];
          lone = read rdTag [ (h (L "g" // { tag = [ "l" ]; })) ];
        };
      in
      {
        expr = {
          guarded = program g;
          plain = program id;
          nixpkgs = {
            set = nixpkgs rdTag { tag = [ "l" ]; };
            unset = nixpkgs rdTag { };
          };
        };
        expected =
          let
            v = {
              set = [
                "l"
                "t-main"
              ];
              unset = [
                "d-main"
                "t-main"
              ];
              lone = [
                "l"
                "t-main"
              ];
            };
          in
          {
            guarded = v;
            plain = v;
            nixpkgs = removeAttrs v [ "lone" ];
          };
      };
    # A module beside a guard reads each argument it names from `_module.args`, as the module system passes it: a
    # formal's default is never used, a module function's own `_module.args` count, and a property there (`mkDefault`)
    # is resolved as the module system resolves it. None is served silently. RED before: an optional formal took its
    # default ("D" where the aspect without a guard reads "H", or refuses), a value a module function set was not read,
    # and a property was either dropped or handed on as its record.
    test-a-module-beside-a-guard-reads-each-argument-from-module-args =
      let
        ks = keySemantics // {
          w = {
            category = "channel";
            option = mkOption {
              type = types.raw;
              default = "none";
            };
          };
        };
        opt =
          {
            held ? "D",
            ...
          }:
          {
            config.w = held;
          };
        req = { held, ... }: { config.w = held; };
        read =
          mods: defs:
          let
            a =
              (mkSchemaEval {
                keySemantics = ks;
                aspectModules = mods;
                modules = map (d: { config.aspects.main = d; }) defs;
              }).config.aspects.main;
            t = builtins.tryEval (
              let
                v =
                  (
                    if a.__guard or false then
                      (mkGuardVocab {
                        keySemantics = ks;
                        aspectModules = mods;
                      }).applyGuard
                        { host.name = "x"; }
                        a
                    else
                      a
                  ).w;
              in
              builtins.deepSeq v v
            );
          in
          if t.success then t.value else "refused";
        nixpkgs =
          mods:
          (lib.evalModules {
            modules = mods ++ [
              {
                options.w = lib.mkOption {
                  type = lib.types.raw;
                  default = "none";
                };
              }
            ];
          }).config.w;
        on = h: [
          (L "p")
          (h (L "g"))
        ];
        rows = {
          optUnset = [ opt ];
          optPlainSet = [
            { config._module.args.held = "H"; }
            opt
          ];
          optFnSet = [
            (_: { config._module.args.held = "H"; })
            opt
          ];
          reqFnSet = [
            (_: { config._module.args.held = "H"; })
            req
          ];
          fnReadsArg = [
            { config._module.args.x = "X"; }
            ({ x, ... }: { config._module.args.held = "H-${x}"; })
            req
          ];
          noFormals = [
            { config._module.args.held = "H"; }
            (a: { config.w = a.held or "none"; })
          ];
          optDefaultSet = [
            { config._module.args.held = mkDefault "H"; }
            opt
          ];
          # the property handed on as its record would read as an attribute set, silently
          propertyInspect = [
            { config._module.args.held = mkDefault "H"; }
            ({ held, ... }: { config.w = builtins.isAttrs held; })
          ];
        };
        program = h: builtins.mapAttrs (_: mods: read mods (on h)) rows;
      in
      {
        expr = {
          guarded = program g;
          plain = program id;
          nixpkgs = builtins.mapAttrs (_: nixpkgs) {
            inherit (rows)
              optPlainSet
              optFnSet
              fnReadsArg
              noFormals
              optDefaultSet
              propertyInspect
              ;
          };
        };
        expected =
          let
            v = {
              optUnset = "refused";
              optPlainSet = "H";
              optFnSet = "H";
              reqFnSet = "H";
              fnReadsArg = "H-X";
              noFormals = "none";
              optDefaultSet = "H";
              propertyInspect = false;
            };
          in
          {
            guarded = v;
            plain = v;
            nixpkgs = removeAttrs v [
              "optUnset"
              "reqFnSet"
            ];
          };
      };
    # An argument two definitions set in `_module.args` is refused by name where read, as the module system refuses
    # it, whichever modules set it (two modules, an import and its importer, a module function, equal values); one
    # outranked by `mkForce`, or outranking a `mkDefault` (the ordinary shape, either order), is not a second definition,
    # as the module system keeps only the strongest priority; two at one priority refuse even when equal; `mkIf false`
    # and `mkMerge` are discharged. Another argument stays served. RED before: the last definition won, a silent "B" (and "A" over `mkForce "B"`).
    test-a-module-beside-a-guard-refuses-an-argument-set-twice =
      let
        ks = keySemantics // {
          w = {
            category = "channel";
            option = mkOption {
              type = types.raw;
              default = "none";
            };
          };
        };
        req = { held, ... }: { config.w = held; };
        read =
          mods: defs:
          let
            a =
              (mkSchemaEval {
                keySemantics = ks;
                aspectModules = mods;
                modules = map (d: { config.aspects.main = d; }) defs;
              }).config.aspects.main;
            t = builtins.tryEval (
              let
                v =
                  (
                    if a.__guard or false then
                      (mkGuardVocab {
                        keySemantics = ks;
                        aspectModules = mods;
                      }).applyGuard
                        { host.name = "x"; }
                        a
                    else
                      a
                  ).w;
              in
              builtins.deepSeq v v
            );
          in
          if t.success then t.value else "refused";
        nixpkgs =
          mods:
          let
            t = builtins.tryEval (
              (lib.evalModules {
                modules = mods ++ [
                  {
                    options.w = lib.mkOption {
                      type = lib.types.raw;
                      default = "none";
                    };
                  }
                ];
              }).config.w
            );
          in
          if t.success then t.value else "refused";
        on = h: [
          (L "p")
          (h (L "g"))
        ];
        rows = {
          twoModules = [
            { config._module.args.held = "A"; }
            { config._module.args.held = "B"; }
            req
          ];
          importer = [
            {
              config._module.args.held = "A";
              imports = [ { config._module.args.held = "B"; } ];
            }
            req
          ];
          function = [
            { config._module.args.held = "A"; }
            (_: { config._module.args.held = "B"; })
            req
          ];
          equal = [
            { config._module.args.held = "A"; }
            { config._module.args.held = "A"; }
            req
          ];
          other = [
            { config._module.args.other = "A"; }
            { config._module.args.other = "B"; }
            { config._module.args.held = "H"; }
            req
          ];
          forced = [
            { config._module.args.held = "A"; }
            { config._module.args.held = mkForce "B"; }
            req
          ];
          # the ordinary shape: a `mkDefault` beside one plain definition, in either order, resolved by priority
          defaultBeside = [
            { config._module.args.held = mkDefault "A"; }
            { config._module.args.held = "B"; }
            req
          ];
          besideDefault = [
            { config._module.args.held = "B"; }
            { config._module.args.held = mkDefault "A"; }
            req
          ];
          twoDefaults = [
            { config._module.args.held = mkDefault "A"; }
            { config._module.args.held = mkDefault "A"; }
            req
          ];
          offBeside = [
            { config._module.args.held = mkIf false "X"; }
            { config._module.args.held = "P"; }
            req
          ];
          merged = [
            { config._module.args = mkMerge [ { held = "M"; } ]; }
            req
          ];
          # a property under `mkForce`: the override is stripped and what stands inside is handed over as written,
          # as nixpkgs hands it (a `mkMerge` becomes the reader's definition; a `mkIf false` stays a record)
          forceMerge = [
            { config._module.args.held = mkForce (mkMerge [ "a" ]); }
            req
          ];
          forceOffBeside = [
            { config._module.args.held = mkForce (mkIf false "X"); }
            { config._module.args.held = "P"; }
            ({ held, ... }: { config.w = if builtins.isAttrs held then held._type or "attrs" else held; })
          ];
        };
        program = h: builtins.mapAttrs (_: mods: read mods (on h)) rows;
      in
      {
        expr = {
          guarded = program g;
          plain = program id;
          nixpkgs = builtins.mapAttrs (_: nixpkgs) rows;
        };
        expected =
          let
            v = {
              twoModules = "refused";
              importer = "refused";
              function = "refused";
              equal = "refused";
              other = "H";
              forced = "B";
              defaultBeside = "B";
              besideDefault = "B";
              twoDefaults = "refused";
              offBeside = "P";
              merged = "M";
              forceMerge = "a";
              forceOffBeside = "if";
            };
          in
          {
            guarded = v;
            plain = v;
            nixpkgs = v;
          };
      };
    # An option an aspect module declares, whose `apply` or `default` reads `config`, reads the INSTANCE's config
    # beside a guard (the declarations are evaluated per position with the module view as their `config`), as without
    # a guard and in nixpkgs' submodule. RED before: the declaration-time config, `other`'s default "o1" where the
    # instance sets "o2".
    test-a-declared-options-apply-reads-the-instances-config =
      let
        # `form` writes the declaring module: with a named `config` formal, through an @-pattern, or with no formals
        forms = {
          named = body: { config, ... }: body config;
          atPattern = body: { ... }@a: body a.config;
          namedAt = body: { name, ... }@a: body a.config;
          bare = body: a: body a.config;
        };
        declAs =
          form: M:
          forms.${form} (config: {
            options.other = M.mkOption {
              type = M.types.listOf M.types.str;
              default = [ "o1" ];
            };
            options.tag = M.mkOption {
              type = M.types.listOf M.types.str;
              default = [ "d" ];
              apply = x: x ++ config.other;
            };
            options.dflt = M.mkOption {
              type = M.types.listOf M.types.str;
              default = [ "d" ] ++ config.other;
            };
          });
        decl = declAs "named";
        wOpt =
          M:
          M.mkOption {
            type = M.types.raw;
            default = "none";
          };
        ks = keySemantics // {
          w = {
            category = "channel";
            option = wOpt genMerge;
          };
        };
        rdTag = { config, ... }: { config.w = config.tag; };
        rdDflt = { config, ... }: { config.w = config.dflt; };
        rdSub = { config, ... }: { config.w = config.sub.tag; };
        readAs =
          form: m: defs:
          let
            mods = [
              (declAs form genMerge)
              m
            ];
            a =
              (mkSchemaEval {
                keySemantics = ks;
                aspectModules = mods;
                modules = map (d: { config.aspects.main = d; }) defs;
              }).config.aspects.main;
            t = builtins.tryEval (
              let
                v =
                  (
                    if a.__guard or false then
                      (mkGuardVocab {
                        keySemantics = ks;
                        aspectModules = mods;
                      }).applyGuard
                        { host.name = "x"; }
                        a
                    else
                      a
                  ).w;
              in
              builtins.deepSeq v v
            );
          in
          if t.success then t.value else "refused";
        read = readAs "named";
        nixpkgsAs =
          form: m: def:
          (lib.evalModules {
            modules = [
              {
                options.aspects = lib.mkOption {
                  type = lib.types.attrsOf (
                    lib.types.submodule [
                      (declAs form lib)
                      { options.w = wOpt lib; }
                      m
                    ]
                  );
                };
                config.aspects.main = def;
              }
            ];
          }).config.aspects.main.w;
        nixpkgs = nixpkgsAs "named";
        program =
          h:
          {
            set = read rdTag [
              {
                tag = [ "l" ];
                other = [ "o2" ];
              }
              (h (L "g"))
            ];
            unset = read rdTag [
              (L "p" // { other = [ "o2" ]; })
              (h (L "g"))
            ];
            lone = read rdTag [
              (h (
                L "g"
                // {
                  tag = [ "l" ];
                  other = [ "o2" ];
                }
              ))
            ];
            default = read rdDflt [
              (L "p" // { other = [ "o2" ]; })
              (h (L "g"))
            ];
            nested = read rdSub [
              {
                sub = {
                  tag = [ "l" ];
                  other = [ "o2" ];
                };
              }
              (h (L "g"))
            ];
            # a declaring module that reaches `config` without a named formal (RED before the wrap covered it: "o1")
          }
          // builtins.listToAttrs (
            map
              (form: {
                name = form;
                value = readAs form rdTag [
                  {
                    tag = [ "l" ];
                    other = [ "o2" ];
                  }
                  (h (L "g"))
                ];
              })
              [
                "atPattern"
                "namedAt"
                "bare"
              ]
          );
      in
      {
        expr = {
          guarded = program g;
          plain = program id;
          nixpkgs = {
            atPattern = nixpkgsAs "atPattern" rdTag {
              tag = [ "l" ];
              other = [ "o2" ];
            };
            bare = nixpkgsAs "bare" rdTag {
              tag = [ "l" ];
              other = [ "o2" ];
            };
            set = nixpkgs rdTag {
              tag = [ "l" ];
              other = [ "o2" ];
            };
            unset = nixpkgs rdTag { other = [ "o2" ]; };
            default = nixpkgs rdDflt { other = [ "o2" ]; };
          };
        };
        expected =
          let
            v = {
              set = [
                "l"
                "o2"
              ];
              unset = [
                "d"
                "o2"
              ];
              lone = [
                "l"
                "o2"
              ];
              default = [
                "d"
                "o2"
              ];
              nested = [
                "l"
                "o2"
              ];
              atPattern = [
                "l"
                "o2"
              ];
              namedAt = [
                "l"
                "o2"
              ];
              bare = [
                "l"
                "o2"
              ];
            };
          in
          {
            guarded = v;
            plain = v;
            nixpkgs = removeAttrs v [
              "lone"
              "nested"
              "namedAt"
            ];
          };
      };
    # A declared key reaches a module's `config` through its option's `apply` exactly ONCE, whichever way the value
    # arrives (a definition beside the guard, the default, the lone guard's body, the guard body beside a plain
    # definition, a nested aspect's default, a submodule option's value): an `apply` that appends "z" shows one "z", as
    # without a guard and in nixpkgs. RED if any path hands a finished value through `apply` again, a key with all its
    # definitions switched off included (`offTop`, `offInBody`, `offKs`): its value comes finished from its default.
    test-a-declared-options-apply-runs-once-per-value =
      let
        decl =
          M:
          { ... }:
          {
            options.tag = M.mkOption {
              type = M.types.listOf M.types.str;
              default = [ "d" ];
              apply = x: x ++ [ "z" ];
            };
            options.sf = M.mkOption {
              type = M.types.submodule {
                options.a = M.mkOption {
                  type = M.types.str;
                  default = "A";
                };
              };
              default = { };
              apply = x: x // { a = x.a + "z"; };
            };
          };
        wOpt =
          M:
          M.mkOption {
            type = M.types.raw;
            default = "none";
          };
        ks = keySemantics // {
          w = {
            category = "channel";
            option = wOpt genMerge;
          };
          kt = {
            category = "channel";
            option = mkOption {
              type = types.listOf types.str;
              default = [ "d" ];
              apply = x: x ++ [ "z" ];
            };
          };
        };
        rdKt = { config, ... }: { config.w = config.kt; };
        rdTag = { config, ... }: { config.w = config.tag; };
        rdSub = { config, ... }: { config.w = config.sub.tag; };
        rdSf = { config, ... }: { config.w = config.sf.a; };
        read =
          m: defs:
          let
            mods = [
              (decl genMerge)
              m
            ];
            a =
              (mkSchemaEval {
                keySemantics = ks;
                aspectModules = mods;
                modules = map (d: { config.aspects.main = d; }) defs;
              }).config.aspects.main;
            t = builtins.tryEval (
              let
                v =
                  (
                    if a.__guard or false then
                      (mkGuardVocab {
                        keySemantics = ks;
                        aspectModules = mods;
                      }).applyGuard
                        { host.name = "x"; }
                        a
                    else
                      a
                  ).w;
              in
              builtins.deepSeq v v
            );
          in
          if t.success then t.value else "refused";
        nixpkgs =
          m: def:
          (lib.evalModules {
            modules = [
              {
                options.aspects = lib.mkOption {
                  type = lib.types.attrsOf (
                    lib.types.submodule [
                      (decl lib)
                      { options.w = wOpt lib; }
                      m
                    ]
                  );
                };
                config.aspects.main = def;
              }
            ];
          }).config.aspects.main.w;
        program = h: {
          set = read rdTag [
            { tag = [ "l" ]; }
            (h (L "g"))
          ];
          unset = read rdTag [
            (L "p")
            (h (L "g"))
          ];
          lone = read rdTag [ (h (L "g" // { tag = [ "l" ]; })) ];
          inBody = read rdTag [
            (L "p")
            (h (L "g" // { tag = [ "l" ]; }))
          ];
          nested = read rdSub [
            { sub.nixos.l = [ "s" ]; }
            (h (L "g"))
          ];
          submodule = read rdSf [
            { sf.a = "x"; }
            (h (L "g"))
          ];
          # every author definition switched off: the key's value is its default, through `apply` once
          offTop = read rdTag [
            (L "p" // { tag = mkIf false [ "x" ]; })
            (h (L "g"))
          ];
          offInBody = read rdTag [
            (L "p")
            (h (L "g" // { tag = mkIf false [ "x" ]; }))
          ];
          offKs = read rdKt [
            (L "p" // { kt = mkIf false [ "x" ]; })
            (h (L "g"))
          ];
        };
      in
      {
        expr = {
          guarded = program g;
          plain = program id;
          nixpkgs = {
            set = nixpkgs rdTag { tag = [ "l" ]; };
            unset = nixpkgs rdTag { };
            submodule = nixpkgs rdSf { sf.a = "x"; };
          };
        };
        expected =
          let
            v = {
              set = [
                "l"
                "z"
              ];
              unset = [
                "d"
                "z"
              ];
              lone = [
                "l"
                "z"
              ];
              inBody = [
                "l"
                "z"
              ];
              nested = [
                "d"
                "z"
              ];
              submodule = "xz";
              offTop = [
                "d"
                "z"
              ];
              offInBody = [
                "d"
                "z"
              ];
              offKs = [
                "d"
                "z"
              ];
            };
          in
          {
            guarded = v;
            plain = v;
            nixpkgs = {
              inherit (v) set unset submodule;
            };
          };
      };
    # A guard at an `includes` position that is taken by value into another aspect says so: gen-delivery drops a class
    # function with its slot only in the aspect that wrote it.
    test-a-guard-placed-again-is-marked = {
      expr =
        let
          all =
            (mkSchemaEval {
              inherit keySemantics;
              modules = [
                { config.aspects.other.includes = [ (g (L "g")) ]; }
                ({ config, ... }: { config.aspects.main = { inherit (config.aspects.other) includes; }; })
              ];
            }).config.aspects;
          marked = a: (builtins.head a.includes).meta ? copied;
        in
        {
          other = marked all.other;
          main = marked all.main;
        };
      expected = {
        other = false;
        main = true;
      };
    };
    # A guard and another definition at ONE nested key, beside a guard above: each is delivered, as with none above.
    # RED before, at main for the plain form: the two were one record, and `p` was gone.
    test-a-nested-guard-beside-a-definition-keeps-both = {
      expr =
        let
          at =
            above:
            both (defs: list ((fired ((fired (aspect defs)).sub)).nixos or null)) (f: [
              above
              (f { sub = g (L "s"); })
              { sub = L "p"; }
              { sub = g (L "t"); }
            ]);
        in
        {
          guarded = at (g (L "g"));
          alone = at (L "g");
        };
      expected =
        let
          v = same [
            "s"
            "p"
            "t"
          ];
        in
        {
          guarded = v;
          alone = v;
        };
    };
    # A definition that loses on priority, or stands under a false condition, is never applied: a guard, a plain
    # definition or another function above it, whatever the level. RED before: the function was applied to register its
    # closures, so its throw, or the lack of an aspect to take arguments from, refused the reading.
    test-a-function-that-does-not-stand-is-never-applied = {
      expr =
        let
          bad = fn (throw "applied");
          at = defs: list ((fired ((fired (aspect defs)).sub)).nixos or null);
          above = g (L "g");
          each = v: strong: {
            guarded = at [
              above
              { sub = v; }
              { sub = strong; }
            ];
            alone = at [
              { sub = v; }
              { sub = strong; }
            ];
          };
        in
        {
          under-a-guard = each bad (mkForce (g (L "s")));
          under-a-plain = each bad (mkForce (L "s"));
          under-a-function = each bad (mkForce (fn (L "s")));
          mild = each bad (genMerge.mkOverride 60 (g (L "s")));
          by-default = each (mkDefault bad) (L "s");
          false-condition = each (mkIf false bad) (L "s");
          false-under-a-priority = each (mkDefault (mkIf false bad)) (L "s");
          deeper = {
            guarded = at [
              above
              { sub = fn { low = bad; }; }
              { sub = mkForce (L "s"); }
            ];
            alone = at [
              { sub = fn { low = bad; }; }
              { sub = mkForce (L "s"); }
            ];
          };
        };
      expected =
        lib.genAttrs
          [
            "under-a-guard"
            "under-a-plain"
            "under-a-function"
            "mild"
            "by-default"
            "false-condition"
            "false-under-a-priority"
            "deeper"
          ]
          (_: {
            guarded = [ "s" ];
            alone = [ "s" ];
          });
    };
    # The evaluation a function's arguments come from shows no name of its own. RED before: one name more in
    # `config` and in `options` beside a guard.
    test-a-function-sees-the-same-names-beside-a-guard = {
      expr =
        let
          names =
            {
              config,
              options,
              aspect,
              ...
            }:
            L (
              lib.concatStringsSep " " (
                builtins.attrNames config
                ++ builtins.attrNames options
                ++ builtins.attrNames aspect
                ++ builtins.attrNames config.sub
              )
            );
          defs = [
            names
            { sub.description = "S"; }
          ];
        in
        own (defs ++ [ (g { }) ]) == own (defs ++ [ { } ]);
      expected = true;
    };
    # Under a priority, conditions and merges are resolved first, beside a guard as without one; what is left must be
    # definitions. RED before: two lists aborted past `tryEval`, and `mkIf false [ 1 ]` read as `[ 1 ]`. A false condition
    # changes nothing: it too is handed down to the keys, and a list has none.
    test-a-value-under-a-stacked-property-beside-a-guard = {
      expr =
        let
          read =
            v:
            builtins.tryEval (
              let
                s =
                  (fired (aspect [
                    { sub = v; }
                    (g (L "g"))
                  ])).sub;
              in
              builtins.deepSeq s s
            );
          refused = v: !(read v).success;
        in
        {
          lists = refused (
            mkForce (mkMerge [
              [ 1 ]
              [ 2 ]
            ])
          );
          one-list = refused (mkForce (mkMerge [ [ 1 ] ]));
          beside-an-attrset = refused (
            mkForce (mkMerge [
              (L "s")
              [ 1 ]
            ])
          );
          list = refused (mkForce (mkIf true [ 1 ]));
          scalar = refused (mkDefault (mkIf true 5));
          off = refused (mkForce (mkIf false [ 1 ]));
          control = sub [
            { sub = mkForce (mkIf true (L "s")); }
            (g (L "g"))
          ];
        };
      expected = {
        lists = true;
        one-list = true;
        beside-an-attrset = true;
        list = true;
        scalar = true;
        off = true;
        control = [ "s" ];
      };
    };
    # any priority stands where no definition has a stronger one
    test-a-function-under-a-very-low-priority-stands-alone = {
      expr = both sub (f: [
        { sub = genMerge.mkOverride 2000000 (f (L "m")); }
        (g (L "g"))
      ]);
      expected = same [ "m" ];
    };
    # A guard under a priority over a condition: served where the condition holds, empty where it does not, with a guard
    # above or without, plain or written by a module function. RED before: refused in every column but the function's
    # at main, where it sat in a child.
    test-a-guard-under-a-stacked-condition = {
      expr =
        let
          at = defs: list ((fired ((fired (aspect defs)).sub or { })).nixos or null);
          each = v: {
            above = both at (f: [
              (g (L "g"))
              (f { sub = v; })
              { sub = L "p"; }
            ]);
            alone = both at (f: [ (f { sub = v; }) ]);
            beside = both at (f: [
              (f { sub = v; })
              { sub = g (L "t"); }
            ]);
          };
          s = g (L "s");
        in
        {
          holds = each (mkForce (mkIf true s));
          off = each (mkForce (mkIf false s));
        };
      expected = {
        holds = {
          above = same [ "s" ];
          alone = same [ "s" ];
          beside = same [ "s" ];
        };
        off = {
          above = same [ ];
          alone = same [ ];
          beside = same [ ];
        };
      };
    };
    # The same for a merge: each definition in it stands, a guard among them, with a guard above or without. RED before:
    # refused with none above, and by a module function for every reader of the tree.
    test-a-guard-in-a-stacked-merge = {
      expr =
        let
          at = defs: list ((fired ((fired (aspect defs)).sub or { })).nixos or null);
          each = v: {
            above = both at (f: [
              (g (L "g"))
              (f { sub = v; })
              { sub = L "p"; }
            ]);
            alone = both at (f: [
              (f { sub = v; })
              { sub = L "p"; }
            ]);
          };
          s = g (L "s");
        in
        {
          both-parts = each (
            mkForce (mkMerge [
              s
              (L "q")
            ])
          );
          one-off = each (
            mkForce (mkMerge [
              (mkIf false s)
              (L "q")
            ])
          );
          own-priority = each (
            mkForce (mkMerge [
              s
              { nixos = mkForce (L "q").nixos; }
            ])
          );
          none = each (mkForce (mkMerge [ (mkIf false s) ]));
        };
      expected =
        lib.mapAttrs
          (_: v: {
            above = same v;
            alone = same v;
          })
          {
            both-parts = [
              "s"
              "q"
            ];
            one-off = [ "q" ];
            own-priority = [ "q" ];
            none = [ ];
          };
    };
    # What a function computes from the names of `config` is the same beside a guard: a module argument, handed on, and an
    # option's value read through `options`. RED before: one name too many, and `options` against `config`.
    test-a-value-made-from-the-names-of-config-is-the-same-beside-a-guard = {
      expr =
        let
          defs = [
            (
              { config, ... }:
              {
                imports = [
                  ({ config, ... }: { _module.args.pkgs = toString (builtins.length (builtins.attrNames config)); })
                ];
                config.description = toString (builtins.length (builtins.attrNames config));
              }
            )
            (
              { config, options, ... }:
              L "${config._module.args.pkgs}/${options.description.value}/${config.description}"
            )
          ];
        in
        own (defs ++ [ (g { }) ]) == own (defs ++ [ { } ]);
      expected = true;
    };
    # A condition INSIDE a priority or an order is asked too: what it switches off is not applied. RED before, beside a
    # guard: the function was applied, and its throw refused the reading.
    test-a-function-switched-off-inside-a-property-is-never-applied = {
      expr =
        let
          bad = fn (throw "applied");
          off = mkIf false bad;
          at =
            above: defs:
            list (
              (fired ((fired (aspect (map (v: { sub = v; }) defs ++ [ above ]))).sub or { })).nixos or null
            );
          each = defs: {
            guarded = at (g (L "g")) defs;
            alone = at { } defs;
          };
        in
        {
          force = each [
            (mkForce off)
            (mkForce (L "p"))
          ];
          outranks = each [
            (mkForce off)
            (L "p")
          ];
          default = each [
            (mkDefault off)
            (mkDefault (L "p"))
          ];
          order = each [
            (mkBefore off)
            (L "p")
          ];
          merge = each [
            (mkForce (mkMerge [
              (L "p")
              off
            ]))
          ];
        };
      expected =
        let
          v = l: {
            guarded = l;
            alone = l;
          };
        in
        {
          force = v [ "p" ];
          outranks = v [ ];
          default = v [ "p" ];
          order = v [ "p" ];
          merge = v [ "p" ];
        };
    };
    # An order or a priority on a guard inside another property is refused by name. RED before: the definition beside the
    # guard was lost, with no message.
    test-an-order-on-a-guard-inside-a-property-is-refused = {
      expr =
        let
          s = g (L "s");
          refused =
            defs:
            !(builtins.tryEval (
              let
                v = (fired ((fired (aspect (map (v: { sub = v; }) defs ++ [ (g (L "g")) ]))).sub)).nixos;
              in
              builtins.deepSeq (list v) null
            )).success;
        in
        {
          before = refused [
            (mkForce (mkMerge [
              (mkBefore s)
              (L "p")
            ]))
          ];
          default = refused [
            (mkForce (mkMerge [
              (L "p")
              (mkDefault s)
            ]))
          ];
          condition = refused [
            (mkForce (mkIf true (mkBefore s)))
            (mkForce (L "p"))
          ];
          control = refused [
            (mkForce (mkMerge [
              s
              (L "p")
            ]))
          ];
        };
      expected = {
        before = true;
        default = true;
        condition = true;
        control = false;
      };
    };
    # The body of a guard that stands ALONE at a nested key, beside a guard above, is read as with a sibling: a property
    # in it is discharged. RED before: `low` was handed out as the property record.
    test-a-lone-nested-guards-body-is-discharged = {
      expr =
        let
          at =
            more: body:
            (fired (
              (fired (
                aspect (
                  [
                    { sub = g body; }
                    (g (L "g"))
                  ]
                  ++ more
                )
              )).sub
            ));
          low = more: v: list ((at more { low = v; }).low.nixos or null);
        in
        {
          force = low [ ] (mkForce (L "x"));
          condition = low [ ] (mkIf true (L "x"));
          merge = low [ ] (mkMerge [
            (L "x")
            (L "y")
          ]);
          sibling = low [ { sub = L "p"; } ] (mkForce (L "x"));
          includes = (at [ ] { includes = mkForce [ "a" ]; }).includes;
        };
      expected = {
        force = [ "x" ];
        condition = [ "x" ];
        merge = [
          "x"
          "y"
        ];
        sibling = [ "x" ];
        includes = [ "a" ];
      };
    };
    # A definition that LOSES at a nested key is not asked its condition, whatever the winner holds: every definition
    # there keeps its place, one without `includes` too. RED before, for the function form: `asked`.
    test-a-condition-that-loses-in-a-result-is-not-asked = {
      expr =
        let
          loses = mkDefault (mkIf (throw "asked") { });
          keySemantics' = keySemantics // {
            chan.category = "channel";
          };
          read =
            defs:
            let
              vocab = mkGuardVocab { keySemantics = keySemantics'; };
              r = builtins.tryEval (
                let
                  v =
                    (vocab.applyGuard { host.name = "x"; }
                      (mkSchemaEval {
                        keySemantics = keySemantics';
                        modules = map (d: { config.aspects.main = d; }) (defs ++ [ (g (L "g")) ]);
                      }).config.aspects.main
                    ).kid;
                in
                builtins.deepSeq (list (v.nixos or null)) {
                  own = list (v.nixos or null);
                  chan = v.chan or null;
                }
              );
            in
            if r.success then r.value else "asked";
          beside =
            winner:
            both read (f: [
              (f { kid = loses; })
              { kid = winner; }
            ]);
        in
        {
          class = beside (L "k");
          channel = beside { chan = "c"; };
        };
      expected = {
        class = same {
          own = [ "k" ];
          chan = null;
        };
        channel = same {
          own = [ ];
          chan = "c";
        };
      };
    };
    # A condition a function's result puts on a nested key is asked where that key is read, as in the plain form, and
    # not to learn where the aspect's `includes` stand. RED before, beside a guard: every reading was refused.
    test-a-condition-in-a-result-is-asked-where-its-key-is-read = {
      expr =
        let
          asked = mkIf (throw "asked");
          at = keys: defs: builtins.foldl' (a: k: fired (a.${k})) (fired (aspect defs)) keys;
          read =
            keys: defs:
            let
              r = builtins.tryEval (
                let
                  l = list ((at keys defs).nixos or null);
                in
                builtins.deepSeq l l
              );
            in
            if r.success then r.value else "refused";
          each =
            keys: body:
            both (read keys) (f: [
              (f body)
              (L "p" // { sub = L "s"; })
              (g (L "g"))
            ]);
        in
        {
          empty = each [ ] { kid = asked { }; };
          includes = each [ ] { kid = asked { includes = [ "a" ]; }; };
          priority = each [ ] { kid = mkForce (asked { }); };
          merge = each [ ] {
            kid = mkMerge [
              (asked { })
              (L "k")
            ];
          };
          deep = each [ ] { sub.low = asked { }; };
          sibling = each [ "sub" ] { kid = asked { }; };
          itself = each [ "kid" ] { kid = asked { }; };
        };
      expected =
        let
          own = same [
            "g"
            "p"
          ];
        in
        {
          empty = own;
          includes = own;
          priority = own;
          merge = own;
          deep = own;
          sibling = same [ "s" ];
          itself = same "refused";
        };
    };
  };
}
