# A FINISHED ASPECT THAT HOLDS A GUARD, TAKEN BY VALUE (`ed = config.aspects.other;`) beside other definitions of the aspect
# that takes it. To nixpkgs it is one definition: what stands in it keeps its order, and stands together at the depth of the
# definition that takes it. Every program runs in nixpkgs' module system beside gen, without a guard and with one.
#
# A letter is a definition of `other`: `p` plain, `g` plain or under the guard, `f` a function at the aspect, and, where its
# content is nested, `o` a function above the nested key and `h` a guard at that key. A capital is one of `ed`: `T` takes
# `other`, `P` is plain, `F` a function, `G` a guard. Read are a declared list and the class content.
#
# RED on the rule before, where each fragment of the guard was placed by its own depth among the definitions of `ed`:
# every cell but the control. Mutants, each red here: lib/guard.nix `finished` handing the definitions on as `standing` puts
# them, or joining class content, or a module, as it joins a list; a lone finished guard not taken for one (`isFinishedGuard`); the layout
# of an inner finished guard dropped (`through`); `unconditionalIncludes` reading the fragments flat (`the-declared-includes`).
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
  always = gv.vocab.always;
  nixpkgsAspect = lib.types.submodule {
    freeformType = lib.types.lazyAttrsOf nixpkgsAspect;
    options.list = strings lib lib.types;
    options.includes = strings lib lib.types;
    options.nixos = lib.mkOption {
      type = lib.types.nullOr lib.types.deferredModule;
      default = null;
    };
  };
  class =
    m:
    (lib.evalModules {
      modules = [
        { options.l = strings lib lib.types; }
        m
      ];
    }).config.l;
  gen =
    modules:
    (mkSchemaEval {
      inherit keySemantics modules;
    }).config.aspects;
  nixpkgs =
    modules:
    (lib.evalModules {
      modules = [
        { options.aspects = lib.mkOption { type = lib.types.lazyAttrsOf nixpkgsAspect; }; }
      ]
      ++ modules;
    }).config.aspects;
  content = n: {
    list = [ n ];
    nixos.l = [ n ];
  };
  # definition `i` of an aspect, its content at the nested key where `nested`
  definition =
    guard: nested: i: k:
    let
      v = content "${k}${toString i}";
      at = x: if nested then { sub = x; } else x;
      kind = lib.toLower k;
    in
    if kind == "f" then
      at ({ lib, ... }: v)
    else if kind == "o" then
      { lib, ... }: at v
    else if kind == "g" then
      guard (at v)
    else if kind == "h" then
      at (guard v)
    else
      at v;
  # `inner`: the content of `other` is nested; `below`: `ed` takes it at the nested key; `through`: by way of a third aspect
  arms =
    {
      inner ? false,
      below ? false,
      through ? false,
      guard ? always,
    }:
    other: ed:
    let
      nested = inner || below;
      from = if through then "middle" else "other";
      take =
        name:
        { config, ... }:
        {
          aspects.ed = if below then { sub = config.aspects.${name}; } else config.aspects.${name};
        };
      modules =
        g:
        lib.imap0 (i: k: { aspects.other = definition g inner i k; }) (lib.stringToCharacters other)
        ++ lib.optionals through [
          { aspects.middle = definition g inner 8 "p"; }
          ({ config, ... }: { aspects.middle = config.aspects.other; })
          { aspects.middle = definition g inner 9 "f"; }
        ]
        ++ lib.imap0 (i: k: if k == "T" then take from else { aspects.ed = definition g nested i k; }) (
          lib.stringToCharacters ed
        );
      read =
        aspect:
        let
          a = if nested then fire (fire aspect).sub else fire aspect;
        in
        builtins.concatStringsSep " " a.list + " | " + builtins.concatStringsSep " " (class a.nixos);
    in
    {
      nixpkgs = read (nixpkgs (modules (x: x))).ed;
      free = read (gen (modules (x: x))).ed;
      guarded = read (gen (modules guard)).ed;
    };
  # the programs whose three readings are not one
  apart =
    how: others:
    lib.concatMap (
      other:
      builtins.filter (x: x != null) (
        map
          (
            ed:
            let
              r = arms how other ed;
            in
            if r.free == r.nixpkgs && r.guarded == r.nixpkgs then null else "${other} ${ed}"
          )
          [
            "TP"
            "PT"
            "TPF"
            "GT"
            "FTP"
          ]
      )
    ) others;
  whole = [
    "g"
    "gf"
    "fg"
    "gfp"
    "pfg"
    "gp"
    "gff"
  ];
  nestedToo = whole ++ [
    "go"
    "og"
    "hf"
    "fh"
    "hfp"
    "h"
  ];
in
{
  flake.tests.finished-guard-by-value = {
    test-as-nixpkgs-reads-it = {
      expr = {
        aspect = apart { } whole;
        nestedContent = apart { inner = true; } nestedToo;
        takenBelow = apart { below = true; } whole;
        through = apart { through = true; } whole;
        throughNested = apart {
          through = true;
          inner = true;
        } nestedToo;
        guardInAGuard = apart {
          inner = true;
          guard = b: always (always b);
        } nestedToo;
      };
      expected = {
        aspect = [ ];
        nestedContent = [ ];
        takenBelow = [ ];
        through = [ ];
        throughNested = [ ];
        guardInAGuard = [ ];
      };
    };
    # some of them written out, so that both sides cannot move at once
    test-its-place-written-out = {
      expr = {
        aspect = arms { } "gf" "PT";
        lone = arms { } "g" "TP";
        nestedContent = arms { inner = true; } "gf" "TP";
        through = arms { through = true; } "gf" "PT";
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
          aspect = same "P0 f1 g0 | g0 f1 P0";
          lone = same "g0 P1 | g0 P1";
          nestedContent = same "P1 f1 g0 | g0 f1 P1";
          through = same "P0 f9 p8 f1 g0 | g0 f1 p8 f9 P0";
        };
    };
    # The aspects its lists name, as the graph reads them before anything fires, and as the fired aspect lists them.
    test-the-declared-includes = {
      expr =
        let
          lists = includes: { inherit includes; };
          others = {
            functionFirst = g: [
              ({ lib, ... }: lists [ "x" ])
              (g (content "g"))
              (lists [ "y" ])
            ];
            functionLast = g: [
              (g (content "g"))
              (lists [ "y" ])
              ({ lib, ... }: lists [ "x" ])
            ];
          };
        in
        builtins.mapAttrs (
          _: other:
          let
            modules =
              g:
              [
                { aspects = lib.genAttrs [ "x" "y" "z" ] content; }
              ]
              ++ map (d: { aspects.other = d; }) (other g)
              ++ [
                { aspects.ed = lists [ "z" ]; }
                ({ config, ... }: { aspects.ed = config.aspects.other; })
              ];
            all = gen (modules always);
          in
          {
            nixpkgs = (nixpkgs (modules (x: x))).ed.includes;
            graph = (aspects.graphFacts { inherit keySemantics; } all).includesOf.ed;
            fired = (fire all.ed).includes;
          }
        ) others;
      expected = lib.genAttrs [ "functionFirst" "functionLast" ] (
        _:
        lib.genAttrs [ "nixpkgs" "graph" "fired" ] (_: [
          "z"
          "x"
          "y"
        ])
      );
    };
    # A key is finished by its option's type: a module, alone or in a submodule, imports its parts, so they lie one level
    # deeper than the taker's own; a priority, an order and a condition in the finished guard are settled there. RED before:
    # every row.
    test-each-key-is-finished-by-its-type =
      let
        optionsOf = M: t: {
          module = M.mkOption {
            type = t.deferredModule;
            default = { };
          };
          holds = M.mkOption {
            type = t.submodule {
              options.list = strings M t;
              options.module = M.mkOption {
                type = t.deferredModule;
                default = { };
              };
            };
            default = { };
          };
          list = strings M t;
        };
        semantics = {
          nixos.category = "class";
        }
        // builtins.mapAttrs (_: option: {
          category = "facet";
          inherit option;
        }) (optionsOf genMerge genMerge.types);
        guards = aspects.mkGuardVocab { keySemantics = semantics; };
        reference = lib.types.submodule {
          freeformType = lib.types.lazyAttrsOf reference;
          options = optionsOf lib lib.types;
        };
        rows = {
          module = {
            other = g: [ (g { module.l = [ "g" ]; }) ];
            own.module.l = [ "P" ];
            see = a: class a.module;
          };
          moduleInASubmodule = {
            other = g: [ (g { holds.module.l = [ "g" ]; }) ];
            own.holds.module.l = [ "P" ];
            last = true;
            see = a: class a.holds.module;
          };
          # handed on by two aspects in between
          throughTwo = {
            other = g: [ (g { holds.module.l = [ "g" ]; }) ];
            links = 2;
            own.holds.module.l = [ "P" ];
            last = true;
            see = a: class a.holds.module;
          };
          functionInASubmodule = {
            other = g: [
              (g { holds.list = [ "g" ]; })
              { holds = { lib, ... }: { list = [ "f" ]; }; }
            ];
            own.holds.list = [ "P" ];
            see = a: a.holds.list;
          };
          priority = {
            other = g: [ (g { list = lib.mkForce [ "g" ]; }) ];
            own.list = [ "P" ];
            see = a: a.list;
          };
          weakPriority = {
            other = g: [ (g { list = lib.mkDefault [ "g" ]; }) ];
            own.list = [ "P" ];
            see = a: a.list;
          };
          order = {
            other = g: [
              (g { list = lib.mkAfter [ "g" ]; })
              { list = [ "p" ]; }
            ];
            own.list = [ "P" ];
            see = a: a.list;
          };
        };
      in
      {
        expr = builtins.mapAttrs (
          _: row:
          let
            modules =
              g:
              map (d: { aspects.other = d; }) (row.other g)
              ++ (if row.last or false then lib.reverseList else (x: x)) [
                ({ config, ... }: { aspects.ed = config.aspects.${link (row.links or 0)}; })
                { aspects.ed = row.own; }
              ]
              ++ lib.concatMap (i: [
                ({ config, ... }: { aspects.${link i} = config.aspects.${link (i - 1)}; })
                {
                  aspects.${link i} = {
                    description = "link";
                  };
                }
              ]) (lib.range 1 (row.links or 0));
            link = i: if i == 0 then "other" else "link${toString i}";
            ed =
              (mkSchemaEval {
                keySemantics = semantics;
                modules = modules guards.vocab.always;
              }).config.aspects.ed;
          in
          {
            nixpkgs =
              row.see
                (lib.evalModules {
                  modules = [
                    { options.aspects = lib.mkOption { type = lib.types.lazyAttrsOf reference; }; }
                  ]
                  ++ modules (x: x);
                }).config.aspects.ed;
            guarded = row.see (guards.applyGuard { thimble.name = "cortex"; } ed);
          }
        ) rows;
        expected =
          builtins.mapAttrs
            (_: v: {
              nixpkgs = v;
              guarded = v;
            })
            {
              module = [
                "g"
                "P"
              ];
              moduleInASubmodule = [
                "g"
                "P"
              ];
              throughTwo = [
                "g"
                "P"
              ];
              functionInASubmodule = [
                "P"
                "f"
                "g"
              ];
              priority = [
                "g"
                "P"
              ];
              weakPriority = [
                "g"
                "P"
              ];
              order = [
                "p"
                "g"
                "P"
              ];
            };
      };
    # What a finished aspect holds at a key nobody wrote is its default, which in nixpkgs stands as a definition: nothing
    # weaker beside it counts, also where the guard does not fire. A definition that is not weaker stands, so nothing that
    # was answered clashes with a default. RED before: `weak`, `weaker`, `nested`, `notHere`, `nothingHere`.
    test-a-default-outranks-what-is-weaker =
      let
        optionsOf = M: t: {
          list = strings M t;
          count = M.mkOption {
            type = t.int;
            default = 5;
          };
        };
        semantics = {
          nixos.category = "class";
        }
        // builtins.mapAttrs (_: option: {
          category = "facet";
          inherit option;
        }) (optionsOf genMerge genMerge.types);
        guards = aspects.mkGuardVocab { keySemantics = semantics; };
        reference = lib.types.submodule {
          freeformType = lib.types.lazyAttrsOf reference;
          options = optionsOf lib lib.types;
        };
        elsewhere = aspects.guard (aspects.pred.eq [ "thimble" "name" ] "sheath");
        rows =
          let
            always = guards.vocab.always;
            row = guard: own: { inherit guard own; };
          in
          {
            weak = row always { count = lib.mkDefault 7; };
            weaker = row always { count = lib.mkOptionDefault 7; };
            nested = row always { sub.count = lib.mkDefault 7; };
            notHere = row elsewhere { count = lib.mkDefault 7; };
            # the guard is all there is
            nothingHere = row elsewhere { count = lib.mkDefault 7; };
            plain = row always { count = 7; };
            forced = row always { count = lib.mkForce 7; };
          };
        see =
          nested: a:
          let
            at = if nested then a.sub else a;
          in
          {
            count = if (builtins.tryEval at.count).success then at.count else "refused";
            # nobody writes it in `nothingHere`
            list = at.list or [ ];
          };
        fire = v: if v.__guard or false then guards.applyGuard { thimble.name = "cortex"; } v else v;
      in
      {
        expr = builtins.mapAttrs (
          name: row:
          let
            nested = name == "nested";
            content = if nested then { sub.list = [ "o" ]; } else { list = [ "o" ]; };
            modules = g: [
              { aspects.other = g content; }
              {
                aspects.other = lib.mkIf (name != "nothingHere") (
                  if nested then { sub.list = [ "p" ]; } else { list = [ "p" ]; }
                );
              }
              { aspects.ed = row.own; }
              ({ config, ... }: { aspects.ed = config.aspects.other; })
            ];
            ed =
              fire
                (mkSchemaEval {
                  keySemantics = semantics;
                  modules = modules row.guard;
                }).config.aspects.ed;
            fired = if nested then ed // { sub = fire ed.sub; } else ed;
          in
          {
            nixpkgs =
              see nested
                (lib.evalModules {
                  modules = [
                    { options.aspects = lib.mkOption { type = lib.types.lazyAttrsOf reference; }; }
                  ]
                  ++ modules (if lib.hasSuffix "Here" name then _: { } else x: x);
                }).config.aspects.ed;
            guarded = see nested fired;
            # the library's own mark is taken off
            marks = builtins.filter (lib.hasPrefix "gen-aspects:") (
              builtins.attrNames fired ++ builtins.attrNames (fired.sub or { })
            );
          }
        ) rows;
        expected =
          let
            is = count: list: {
              nixpkgs = { inherit count list; };
              guarded = { inherit count list; };
              marks = [ ];
            };
            both = [
              "o"
              "p"
            ];
          in
          {
            weak = is 5 both;
            weaker = is 5 both;
            nested = is 5 [
              "p"
              "o"
            ];
            notHere = is 5 [ "p" ];
            nothingHere = is 5 [ ];
            # nixpkgs refuses two numbers; answered here, as before
            plain = is 7 both // {
              nixpkgs = {
                count = "refused";
                list = both;
              };
            };
            forced = is 7 both;
          };
      };
    # What an earlier link of a chain finished is not merged again: a list goes through whole, a set of elements and a submodule
    # key by key. Each link's own definitions are ranked against it and settled there. `turned`: a submodule reads its
    # definitions last first, once per level. Mutants, each red here: `handOn` not turning them; a nested submodule merged by a
    # call of its merge; a list handed on without its link's priorities.
    test-a-chain-settles-each-link =
      let
        optionsOf = M: t: {
          list = strings M t;
          each = M.mkOption {
            type = t.attrsOf (t.submodule { options.list = strings M t; });
            default = { };
          };
          holds = M.mkOption {
            type = t.submodule {
              options.list = strings M t;
              options.inner = M.mkOption {
                type = t.submodule { options.list = strings M t; };
                default = { };
              };
              options.module = M.mkOption {
                type = t.deferredModule;
                default = { };
              };
            };
            default = { };
          };
          # types no key of which can be handed on alone: read once at the end, option by option, or at each link
          either = M.mkOption {
            type = t.either t.str (t.listOf t.str);
            default = [ ];
          };
          grouped = M.mkOption {
            type = t.submodule {
              options.part.list = strings M t;
              options.part.deep.list = strings M t;
            };
            default = { };
          };
          applied = M.mkOption {
            type = t.submodule {
              options.list = strings M t // {
                apply = l: l ++ [ "!" ];
              };
            };
            default = { };
          };
        };
        semantics = {
          nixos.category = "class";
        }
        // builtins.mapAttrs (_: option: {
          category = "facet";
          inherit option;
        }) (optionsOf genMerge genMerge.types);
        guards = aspects.mkGuardVocab { keySemantics = semantics; };
        reference = lib.types.submodule {
          freeformType = lib.types.lazyAttrsOf reference;
          options = optionsOf lib lib.types;
        };
        # `steps`: what each aspect writes beside the one before it; the first holds the guard
        chain =
          steps: g:
          lib.concatLists (
            lib.imap0 (
              i: step:
              [ { aspects."a${toString i}" = if i == 0 then g step else step; } ]
              ++ lib.optional (i > 0) (
                { config, ... }: { aspects."a${toString i}" = config.aspects."a${toString (i - 1)}"; }
              )
            ) steps
          );
        both =
          see: steps:
          let
            last = "a${toString (builtins.length steps - 1)}";
          in
          {
            nixpkgs =
              see
                (lib.evalModules {
                  modules = [
                    { options.aspects = lib.mkOption { type = lib.types.lazyAttrsOf reference; }; }
                  ]
                  ++ chain steps (x: x);
                }).config.aspects.${last};
            guarded = see (
              guards.applyGuard { thimble.name = "cortex"; }
                (mkSchemaEval {
                  keySemantics = semantics;
                  modules = chain steps guards.vocab.always;
                }).config.aspects.${last}
            );
          };
        same = builtins.mapAttrs (
          _: v: {
            nixpkgs = v;
            guarded = v;
          }
        );
        n = i: "n${toString i}";
        turned = i: {
          each.k.list = [ (n i) ];
          holds = {
            list = [ (n i) ];
            inner.list = [ (n i) ];
            module.l = [ (n i) ];
          };
        };
        see = a: {
          each = a.each.k.list;
          list = a.holds.list;
          inner = a.holds.inner.list;
          module = class a.holds.module;
        };
      in
      {
        expr = {
          turned = both see (
            map turned [
              0
              1
              2
              3
            ]
          );
          order = both (a: a.list) [
            { list = [ "a" ]; }
            { list = lib.mkBefore [ "b" ]; }
            { list = lib.mkAfter [ "c" ]; }
            { list = [ "d" ]; }
          ];
          forced = both (a: a.list) [
            { list = [ "a" ]; }
            { list = [ "b" ]; }
            { list = lib.mkForce [ "c" ]; }
            { list = [ "d" ]; }
          ];
          forcedField = both (a: a.holds.list) [
            { holds.list = [ "a" ]; }
            { holds.list = lib.mkForce [ "b" ]; }
            { holds.list = [ "c" ]; }
          ];
          weak = both (a: a.list) [
            { list = [ "a" ]; }
            { list = lib.mkDefault [ "b" ]; }
            { list = [ "c" ]; }
          ];
          nestedFunction = both (a: a.holds.inner.list) [
            { holds.inner.list = [ "a" ]; }
            { holds.inner = { lib, ... }: { list = [ "b" ]; }; }
            { holds.inner.list = [ "c" ]; }
          ];
          either = both (a: a.either) [
            { either = [ "a" ]; }
            { either = [ "b" ]; }
            {
              either = lib.mkMerge [
                [ "c" ]
                [ "d" ]
              ];
            }
            { either = [ "e" ]; }
          ];
          eitherForced = both (a: a.either) [
            { either = [ "a" ]; }
            { either = lib.mkForce [ "b" ]; }
            { either = lib.mkAfter [ "c" ]; }
            { either = [ "d" ]; }
            { either = lib.mkDefault [ "e" ]; }
          ];
          eitherScalar = both (a: a.either) [
            { either = "a"; }
            { either = lib.mkForce "b"; }
            { list = [ "c" ]; }
          ];
          grouped = both (a: a.grouped.part.list ++ a.grouped.part.deep.list) [
            {
              grouped.part = {
                list = [ "a" ];
                deep.list = [ "a'" ];
              };
            }
            { grouped.part.list = lib.mkBefore [ "b" ]; }
            {
              grouped.part = {
                list = [ "c" ];
                deep.list = [ "c'" ];
              };
            }
            { grouped.part.deep.list = [ "d'" ]; }
          ];
          groupForced = both (a: a.grouped.part.list ++ a.grouped.part.deep.list) [
            {
              grouped.part = {
                list = [ "a" ];
                deep.list = [ "a'" ];
              };
            }
            { grouped.part = lib.mkForce { list = [ "b" ]; }; }
            { grouped.part.list = [ "c" ]; }
          ];
          # `apply` runs at every link
          applied = both (a: a.applied.list) [
            { applied.list = [ "a" ]; }
            { applied.list = [ "b" ]; }
            { applied.list = [ "c" ]; }
          ];
          byAFunction = both (a: a.holds.list) [
            { holds.list = [ "a" ]; }
            { holds = { lib, ... }: { list = [ "b" ]; }; }
            { holds.list = [ "c" ]; }
          ];
        };
        expected = same {
          turned = {
            each = [
              "n0"
              "n1"
              "n2"
              "n3"
            ];
            list = [
              "n0"
              "n1"
              "n2"
              "n3"
            ];
            inner = [
              "n3"
              "n2"
              "n1"
              "n0"
            ];
            module = [
              "n0"
              "n1"
              "n2"
              "n3"
            ];
          };
          order = [
            "d"
            "b"
            "a"
            "c"
          ];
          forced = [
            "d"
            "c"
          ];
          forcedField = [
            "b"
            "c"
          ];
          weak = [
            "c"
            "a"
          ];
          either = [
            "e"
            "c"
            "d"
            "b"
            "a"
          ];
          eitherForced = [
            "d"
            "b"
            "c"
          ];
          eitherScalar = "b";
          grouped = [
            "b"
            "a"
            "c"
            "a'"
            "c'"
            "d'"
          ];
          groupForced = [
            "b"
            "c"
            "a'"
          ];
          applied = [
            "a"
            "!"
            "b"
            "!"
            "c"
            "!"
          ];
          byAFunction = [
            "b"
            "a"
            "c"
          ];
          nestedFunction = [
            "c"
            "b"
            "a"
          ];
        };
      };
    # The default stands at every link: one that writes the key with `mkDefault` loses it there, and the next cannot bring it back.
    # RED with the rule at the last aspect only.
    test-a-default-stands-at-each-link =
      let
        optionsOf = M: t: {
          list = strings M t;
          other = strings M t;
          holds = M.mkOption {
            type = t.submodule { options.list = strings M t; };
            default = { };
          };
        };
        semantics = {
          nixos.category = "class";
        }
        // builtins.mapAttrs (_: option: {
          category = "facet";
          inherit option;
        }) (optionsOf genMerge genMerge.types);
        guards = aspects.mkGuardVocab { keySemantics = semantics; };
        reference = lib.types.submodule {
          freeformType = lib.types.lazyAttrsOf reference;
          options = optionsOf lib lib.types;
        };
        # `steps`: what each aspect writes beside the one before it; the first holds the guard
        chain =
          steps: g:
          lib.concatLists (
            lib.imap0 (
              i: step:
              [ { aspects."a${toString i}" = if i == 0 then g step else step; } ]
              ++ lib.optional (i > 0) (
                { config, ... }: { aspects."a${toString i}" = config.aspects."a${toString (i - 1)}"; }
              )
            ) steps
          );
        both =
          see: steps:
          let
            last = "a${toString (builtins.length steps - 1)}";
          in
          {
            nixpkgs =
              see
                (lib.evalModules {
                  modules = [
                    { options.aspects = lib.mkOption { type = lib.types.lazyAttrsOf reference; }; }
                  ]
                  ++ chain steps (x: x);
                }).config.aspects.${last};
            guarded = see (
              guards.applyGuard { thimble.name = "cortex"; }
                (mkSchemaEval {
                  keySemantics = semantics;
                  modules = chain steps guards.vocab.always;
                }).config.aspects.${last}
            );
          };
        same = builtins.mapAttrs (
          _: v: {
            nixpkgs = v;
            guarded = v;
          }
        );
      in
      {
        expr = {
          lost = both (a: a.list) [
            { other = [ "o" ]; }
            { list = lib.mkDefault [ "a" ]; }
            { list = [ "b" ]; }
          ];
          # the default of a submodule holds its fields
          field = both (a: a.holds.list) [
            { other = [ "o" ]; }
            { holds.list = lib.mkDefault [ "a" ]; }
            { holds.list = [ "b" ]; }
          ];
          fieldAtTheEnd = both (a: a.holds.list) [
            { other = [ "o" ]; }
            { holds.list = lib.mkDefault [ "a" ]; }
          ];
          kept = both (a: a.list) [
            { other = [ "o" ]; }
            { list = [ "a" ]; }
            { list = [ "b" ]; }
          ];
        };
        expected = same {
          lost = [ "b" ];
          field = [ "b" ];
          fieldAtTheEnd = [ ];
          kept = [
            "b"
            "a"
          ];
        };
      };
    # A default is looked at only where something weaker than a plain definition stands beside it. One that is computed from the
    # taken aspect's `name` or `config` is not known there, and is refused by name, never handed out as a placeholder's. RED
    # before: every row but `thrown` and the two computed ones, which were refused only because one default throws. Mutant, red
    # here: the placeholder's arguments again give `byName` as `N-‹name›`, `byList` as `C0`.
    test-a-default-is-looked-at-where-it-counts =
      let
        modulesOf = M: t: [
          (
            { name, config, ... }:
            {
              options = {
                boom = M.mkOption {
                  type = t.str;
                  default = throw "set boom";
                };
                byName = M.mkOption {
                  type = t.str;
                  default = "N-${name}";
                };
                byList = M.mkOption {
                  type = t.str;
                  default = "C${toString (builtins.length config.list)}";
                };
                fixed = M.mkOption {
                  type = t.str;
                  default = "F";
                };
                # and so for the fields of a submodule
                svc = M.mkOption {
                  default = { };
                  type = t.submodule (
                    { config, ... }:
                    {
                      options = {
                        byName = M.mkOption {
                          type = t.str;
                          default = "A-${name}";
                        };
                        fixed = M.mkOption {
                          type = t.str;
                          default = "F";
                        };
                        # computed inside the submodule, which is known
                        inside = M.mkOption {
                          type = t.str;
                          default = "I-${config.fixed}";
                        };
                      };
                    }
                  );
                };
              };
            }
          )
        ];
        guards = aspects.mkGuardVocab {
          inherit keySemantics;
          aspectModules = modulesOf genMerge genMerge.types;
        };
        weak = lib.mkDefault "x";
        read =
          k: own:
          let
            ed =
              (mkSchemaEval {
                inherit keySemantics;
                aspectModules = modulesOf genMerge genMerge.types;
                modules = [
                  { aspects.other = guards.vocab.always { list = [ "o" ]; }; }
                  {
                    aspects.other = {
                      list = [ "p" ];
                    };
                  }
                  { aspects.ed = own; }
                  ({ config, ... }: { aspects.ed = config.aspects.other; })
                ];
              }).config.aspects.ed;
            v = (guards.applyGuard { thimble.name = "cortex"; } ed).${k};
            r = builtins.tryEval (builtins.deepSeq v v);
          in
          if r.success then r.value else "refused";
      in
      {
        expr = {
          other = read "list" { fixed = "x"; };
          plain = read "boom" { boom = "x"; };
          thrown = read "boom" { boom = weak; };
          fixed = read "fixed" { fixed = weak; };
          byName = read "byName" { byName = weak; };
          byList = read "byList" { byList = weak; };
          byNamePlain = read "byName" { byName = "x"; };
          # RED before: `A-ed`; nixpkgs `A-other`
          fieldByName = (read "svc" { svc.byName = weak; }).byName or "refused";
          fieldFixed = (read "svc" { svc.fixed = weak; }).fixed;
          fieldInside = (read "svc" { svc.inside = weak; }).inside;
          fieldPlain = (read "svc" { svc.byName = "x"; }).byName;
        };
        expected = {
          other = [
            "o"
            "p"
          ];
          plain = "x";
          # nixpkgs throws there too
          thrown = "refused";
          fixed = "F";
          # nixpkgs: `N-other`, `C2`
          byName = "refused";
          byList = "refused";
          byNamePlain = "x";
          fieldByName = "refused";
          fieldFixed = "F";
          fieldInside = "I-F";
          fieldPlain = "x";
        };
      };
    # CONTROL: taken alone it is the aspect itself
    test-control-taken-alone = {
      expr = arms { } "gfp" "T";
      expected = {
        nixpkgs = "f1 g0 p2 | p2 g0 f1";
        free = "f1 g0 p2 | p2 g0 f1";
        guarded = "f1 g0 p2 | p2 g0 f1";
      };
    };
  };
}
