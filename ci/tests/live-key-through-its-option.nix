# A DECLARED KEY BESIDE A GUARD IS WHAT ITS OPTION MAKES OF IT: type, submodule fields, `apply`, at the aspect and at a
# nested position, whatever else is switched off there. Each cell runs the reference beside it: the same definitions
# without a guard, in nixpkgs' module system (`nixpkgs`) and through the aspect type (`plain`). `guarded` has every second
# definition under a guard, `nested` a guard inside that guard, `below` a guard at the nested key itself.
#
# RED, each in the cells named: lib/guard.nix `optioned` answering false (every cell that names no other mutant); a read value
# not marked `settled` (`a-module-reads-it-once`); a nested guard without `unguarded` (`switched-off-at-..`); the options not
# shown what the lone guard holds, `lent` (`a-lone-guard-..`); no `amWalk` before an `apply` (`a-guard-held-by-value-..`);
# a lone guard's body handed on as fired where no aspect module stands (`a-nested-aspect-in-a-lone-guard`);
# lib/types.nix `valued` from the aspect type's declarations where a module declares (`an-option-that-reads-its-aspect`);
# a guard among a nested key's definitions judged without the aspect's own keys (`a-modules-own-key-..`); `placeheldIn` left
# out above the aspect (`the-name-of-..`);
# `joins` not naming `raw` (`a-raw-key-adds-up`).
{
  aspects,
  genMerge,
  lib,
  mkSchemaEval,
  ...
}:
let
  inherit (lib) mkIf mkForce mkMerge;
  strings = t: t.listOf t.str;
  optionsOf = M: t: {
    count = M.mkOption {
      type = strings t;
      default = [ "d" ];
      apply = builtins.length;
    };
    ended = M.mkOption {
      type = strings t;
      default = [ "d" ];
      apply = x: x ++ [ "z" ];
    };
    list = M.mkOption {
      type = strings t;
      default = [ "d" ];
    };
    sub = M.mkOption {
      type = t.submodule {
        options.l = M.mkOption {
          type = strings t;
          default = [ ];
        };
        options.n = M.mkOption {
          type = t.str;
          default = "unset";
        };
      };
      default = { };
    };
    # a type with a join of its own
    lines = M.mkOption {
      type = lib.types.lines;
      default = "";
    };
    plain = M.mkOption {
      type = t.raw;
      default = null;
    };
  };
  groupOf = M: t: {
    options.group = {
      inherit (optionsOf M t) count list;
    };
  };
  nixpkgsAspect =
    modules:
    lib.types.submodule (
      { name, ... }:
      {
        freeformType = lib.types.lazyAttrsOf (nixpkgsAspect modules);
        imports = [ (groupOf lib lib.types) ] ++ modules;
        options = optionsOf lib lib.types // {
          name = lib.mkOption {
            type = lib.types.str;
            default = name;
          };
        };
      }
    );
  keySemantics =
    builtins.mapAttrs (_: option: {
      category = "facet";
      inherit option;
    }) (optionsOf genMerge genMerge.types)
    // {
      group = {
        category = "facet";
        module = groupOf genMerge genMerge.types;
      };
    };
  gv = aspects.mkGuardVocab { inherit keySemantics; };
  always = gv.vocab.always;
  fire = v: if v.__guard or false then fire (gv.applyGuard { thimble.name = "cortex"; } v) else v;
  value =
    x:
    let
      r = builtins.tryEval (builtins.deepSeq x x);
    in
    if r.success then r.value else "refused";
  read =
    at: sel: aspect:
    value (sel (builtins.foldl' (v: k: fire (fire v).${k}) (fire aspect) at));
  gen =
    modules: at: sel: defs:
    read at sel
      (mkSchemaEval {
        inherit keySemantics;
        aspectModules = map (m: m genMerge) modules;
        modules = map (d: { config.aspects.ed = d; }) defs;
      }).config.aspects.ed;
  nixpkgs =
    modules: at: sel: defs:
    read at sel
      (lib.evalModules {
        modules = [
          {
            options.aspects = lib.mkOption {
              type = lib.types.lazyAttrsOf (nixpkgsAspect (map (m: m lib) modules));
            };
          }
        ]
        ++ map (d: { aspects.ed = d; }) defs;
      }).config.aspects.ed;
  every = f: lib.imap0 (i: d: if lib.mod i 2 == 1 then f d else d);
  arms =
    modules: sel: defs:
    let
      sub = map (below: {
        inherit below;
      });
    in
    {
      aspect = {
        nixpkgs = nixpkgs modules [ ] sel defs;
        plain = gen modules [ ] sel defs;
        guarded = gen modules [ ] sel (every always defs);
        nested = gen modules [ ] sel (every (d: always (always d)) defs);
      };
      nested = {
        nixpkgs = nixpkgs modules [ "below" ] sel (sub defs);
        plain = gen modules [ "below" ] sel (sub defs);
        guarded = gen modules [ "below" ] sel (every always (sub defs));
        nested = gen modules [ "below" ] sel (every (d: always (always d)) (sub defs));
        below = gen modules [ "below" ] sel (sub (every always defs));
      };
    };
  same = v: {
    nixpkgs = v;
    plain = v;
    guarded = v;
    nested = v;
  };
  each = aspect: nested: {
    aspect = same aspect;
    nested = same nested // {
      below = nested;
    };
  };
  no = mkIf false [ "x" ];
  # a program written with `g`, a guard or nothing
  asGuarded = read': program: {
    nixpkgs = read' nixpkgs (program (x: x));
    guarded = read' gen (program always);
  };
  alike = v: {
    nixpkgs = v;
    guarded = v;
  };
in
{
  flake.tests.live-key-through-its-option = {
    test-its-apply = {
      expr = {
        two = arms [ ] (a: a.count) [
          { count = [ "a" ]; }
          { count = [ "b" ]; }
        ];
        offBeside = arms [ ] (a: a.count) [
          { count = [ "a" ]; }
          {
            count = no;
            list = no;
          }
        ];
        forced = arms [ ] (a: a.count) [
          { count = [ "a" ]; }
          {
            count = mkForce [
              "b"
              "c"
            ];
          }
          { count = [ "e" ]; }
        ];
        ended = arms [ ] (a: a.ended) [
          { ended = [ "a" ]; }
          { list = no; }
        ];
      };
      expected = {
        two = each 2 2;
        offBeside = each 1 1;
        forced = each 2 2;
        ended =
          each
            [
              "a"
              "z"
            ]
            [
              "a"
              "z"
            ];
      };
    };
    test-a-submodules-fields = {
      expr = arms [ ] (a: a.sub) [
        { sub.l = [ "a" ]; }
        { sub.l = [ "b" ]; }
      ];
      expected =
        each
          {
            l = [
              "b"
              "a"
            ];
            n = "unset";
          }
          {
            l = [
              "a"
              "b"
            ];
            n = "unset";
          };
    };
    test-a-group-of-options = {
      expr = arms [ ] (a: a.group) [
        { group.list = [ "a" ]; }
        { group.count = [ "b" ]; }
        { group.list = [ "c" ]; }
      ];
      expected =
        each
          {
            count = 1;
            list = [
              "a"
              "c"
            ];
          }
          {
            count = 1;
            list = [
              "c"
              "a"
            ];
          };
    };
    test-a-type-with-its-own-join-and-check = {
      expr = {
        lines = arms [ ] (a: a.lines) [
          { lines = "a"; }
          { lines = "b"; }
        ];
        wrong = arms [ ] (a: a.list) [
          { list = [ "a" ]; }
          { list = [ 1 ]; }
        ];
      };
      expected = {
        lines = each "a\nb" "b\na";
        wrong = each "refused" "refused";
      };
    };
    # an aspect module's own option reads the aspect: its name, and its `config`
    test-an-option-that-reads-its-aspect = {
      expr =
        arms
          [
            (
              M:
              { name, config, ... }:
              {
                options.own = M.mkOption {
                  type = M.types.listOf M.types.str;
                  default = [ ];
                  apply = x: x ++ [ name ] ++ config.list;
                };
              }
            )
          ]
          (a: a.own)
          [
            { own = [ "a" ]; }
            { list = [ "l" ]; }
          ];
      expected =
        each
          [
            "a"
            "ed"
            "l"
          ]
          [
            "a"
            "below"
            "l"
          ];
    };
    # a guard alone at the aspect, and a module that writes the key itself: its `apply` sees the whole instance
    test-a-lone-guard-and-a-module-on-the-key = {
      expr =
        asGuarded
          (
            r:
            r
              [
                (
                  M:
                  { config, ... }:
                  {
                    options.own = M.mkOption {
                      type = M.types.listOf M.types.str;
                      default = [ ];
                      apply = x: x ++ config.list;
                    };
                  }
                )
                (_: { config.own = [ "m" ]; })
              ]
              [ ]
              (a: a.own)
          )
          (g: [
            (g {
              own = [ "a" ];
              list = [ "l" ];
            })
          ]);
      expected = alike [
        "m"
        "a"
        "l"
      ];
    };
    # below a lone guard, with no aspect module in the evaluation: a key is read there as anywhere
    test-a-nested-aspect-in-a-lone-guard = {
      expr =
        builtins.mapAttrs
          (
            _: v:
            asGuarded (r: r [ ] [ "below" "low" ] (a: a.count)) (g: [
              { below = g { low.count = v; }; }
            ])
          )
          {
            live = [ "a" ];
            forced = mkForce [ "a" ];
            two = mkMerge [
              [ "a" ]
              [ "b" ]
            ];
          };
      expected = {
        live = alike 1;
        forced = alike 1;
        two = alike 2;
      };
    };
    # Another aspect placed by value, with a guard on it, is no aspect yet: an `apply` that looks into it is refused, and
    # never told that the guard's content is not there. The same aspect without a guard is read.
    test-a-guard-held-by-value-is-not-read-by-an-apply = {
      expr =
        let
          looks = _: {
            options.held = genMerge.mkOption {
              type = genMerge.types.raw;
              default = null;
              apply = x: x.list or "no";
            };
          };
          held =
            wrap:
            value
              (fire
                (mkSchemaEval {
                  inherit keySemantics;
                  aspectModules = [ (looks genMerge) ];
                  modules = [
                    { config.aspects.two = wrap { list = [ "g" ]; }; }
                    ({ config, ... }: { config.aspects.ed.held = config.aspects.two; })
                    { config.aspects.ed = always { lines = "g"; }; }
                  ];
                }).config.aspects.ed
              ).held;
        in
        {
          guarded = held always;
          plain = held (x: x);
        };
      expected = {
        guarded = "refused";
        plain = [ "g" ];
      };
    };
    # `apply` has run once in what a module reads as its `config`
    test-a-module-reads-it-once = {
      expr = arms [ (_: { config, ... }: { config.plain = config.ended; }) ] (a: a.plain) [
        { ended = [ "a" ]; }
        { list = [ "b" ]; }
      ];
      expected =
        each
          [
            "a"
            "z"
          ]
          [
            "a"
            "z"
          ];
    };
    # A nested aspect with a guard of its own, and a key of it switched off in a guard above, beside it, or by a module.
    test-switched-off-at-a-nested-aspect-with-a-guard = {
      expr = {
        inTheGuardAbove = asGuarded (r: r [ ] [ "below" ] (a: a.list)) (g: [
          { below = g { lines = "z"; }; }
          (g { below.list = no; })
        ]);
        beside = asGuarded (r: r [ ] [ "below" ] (a: a.count)) (g: [
          { below = g { lines = "z"; }; }
          { below.count = no; }
          (g { lines = "g"; })
        ]);
        byAModule =
          asGuarded
            (
              r:
              r [ (_: { name, ... }: { list = mkIf (name == "below") [ "m" ]; }) ] [ "below" "low" ] (a: a.list)
            )
            (g: [
              { below = g { lines = "z"; }; }
              (g { below.low.lines = "g"; })
            ]);
        liveInAGuardsGuard = asGuarded (r: r [ ] [ "below" ] (a: a.count)) (g: [
          {
            below = g (g {
              count = [ "a" ];
              list = no;
            });
          }
          {
            below = g (g {
              count = [ "b" ];
            });
          }
          (g { lines = "g"; })
        ]);
      };
      expected = {
        inTheGuardAbove = alike [ "d" ];
        beside = alike 1;
        byAModule = alike [ "d" ];
        liveInAGuardsGuard = alike 2;
      };
    };
    # Beside a guard on the nested aspect, a key whose only definition is off holds the option's default.
    test-a-key-only-switched-off-holds-its-default = {
      expr = {
        inAnotherGuard = asGuarded (r: r [ ] [ "below" ] (a: a.list)) (g: [
          (g { below.list = no; })
          (g { below = g { lines = "b"; }; })
        ]);
        alone = asGuarded (r: r [ ] [ "below" ] (a: a.list)) (g: [ (g { below.list = no; }) ]);
      };
      expected = {
        inAnotherGuard = alike [ "d" ];
        alone = alike [ "d" ];
      };
    };
    # A key that an aspect module declares is declared for a guard in a guard's body too.
    test-a-modules-own-key-in-a-guard-in-a-guard = {
      expr =
        asGuarded
          (
            r:
            r [ (M: { options.own = (optionsOf M M.types).sub; }) ] [ "below" ] (a: [
              a.own.l
              a.list
            ])
          )
          (g: [
            { below = g { own.l = [ "a" ]; }; }
            (g {
              below = g {
                own.l = [ "b" ];
                list = [ "k" ];
              };
            })
          ]);
      expected = alike [
        [
          "a"
          "b"
        ]
        [ "k" ]
      ];
    };
    # A module of the aspect above reads the name of a nested aspect whose definitions are all off, and of a live one.
    test-the-name-of-a-switched-off-aspect-read-from-above = {
      expr =
        let
          reads =
            condition:
            asGuarded
              (
                r:
                r
                  [
                    (
                      _:
                      { config, name, ... }:
                      {
                        plain = mkIf (name == "ed") (config.below.name or "none" == "below");
                      }
                    )
                  ]
                  [ ]
                  (a: a.plain)
              )
              (g: [
                { below = mkIf condition { list = [ "s" ]; }; }
                (g { lines = "g"; })
              ]);
        in
        {
          off = reads false;
          live = reads true;
        };
      expected = {
        off = alike false;
        live = alike true;
      };
    };
    # not nixpkgs' answer, on purpose: a `raw` key says nothing about several definitions
    test-a-raw-key-adds-up = {
      expr = gen [ ] [ ] (a: a.plain) [
        (always { plain = [ "a" ]; })
        (always { plain = [ "b" ]; })
      ];
      expected = [
        "a"
        "b"
      ];
    };
  };
}
