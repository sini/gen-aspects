# THE ORDER OF A DECLARED CHANNEL OR FACET BESIDE A GUARD, at the aspect and at nested positions. Each cell runs the
# reference beside it: the same definitions without a guard, in nixpkgs' module system (`nixpkgs`) and through the
# aspect type (`plain`). `guarded` has every second definition under a guard, `nested` a guard inside that guard.
#
# RED: the definitions reversed before the fold (lib/guard.nix `foldDeclared`): every cell. The key's type not read
# (`declaredFoldOf` answering `anything`): the submodule, union, module and group cells. An aspect module's channel definitions
# placed before the aspect's own: the last cell. The type
# told by its name alone: `test-a-submodule-under-another-name`.
{
  aspects,
  genMerge,
  lib,
  mkSchemaEval,
  ...
}:
let
  optionsOf = M: t: {
    list = M.mkOption {
      type = t.listOf t.str;
      default = [ ];
    };
    lists = M.mkOption {
      type = t.attrsOf (t.listOf t.str);
      default = { };
    };
    sub = M.mkOption {
      type = t.submodule {
        options.l = M.mkOption {
          type = t.listOf t.str;
          default = [ ];
        };
        options.inner = M.mkOption {
          type = t.submodule {
            options.l = M.mkOption {
              type = t.listOf t.str;
              default = [ ];
            };
          };
          default = { };
        };
      };
      default = { };
    };
    subs = M.mkOption {
      type = t.attrsOf (
        t.submodule {
          options.l = M.mkOption {
            type = t.listOf t.str;
            default = [ ];
          };
        }
      );
      default = { };
    };
    union = M.mkOption {
      type = t.either t.str (
        t.submodule {
          options.l = M.mkOption {
            type = t.listOf t.str;
            default = [ ];
          };
        }
      );
      default = "none";
    };
    module = M.mkOption {
      type = t.deferredModule;
      default = { };
    };
  };
  # types that hold a submodule under another name; nixpkgs' types where gen-merge has none, and beside gen-merge's own
  # (`postFold`, `deriveType`) what nixpkgs evaluates in their place
  elementOf =
    M: t:
    t.submodule {
      options.l = M.mkOption {
        type = t.listOf t.str;
        default = [ ];
      };
    };
  renamed = genMerge.types.deriveType { name = "settings"; } "declared-key-order";
  coerced = lib.types.coercedTo lib.types.str (s: { l = [ s ]; }) (elementOf lib lib.types);
  wrappersOf =
    gen:
    let
      element = if gen then elementOf genMerge genMerge.types else elementOf lib lib.types;
    in
    {
      coerced = coerced;
      # its tags are named as the members of another type are
      tagged = lib.types.attrTag {
        left = lib.mkOption { type = elementOf lib lib.types; };
        right = lib.mkOption { type = lib.types.str; };
      };
      # built with `mkOptionType`, stating nothing but how they merge: one evaluates modules, one joins lists
      ownModules = lib.mkOptionType {
        name = "ownModules";
        check = builtins.isAttrs;
        merge =
          _: defs:
          (lib.evalModules {
            modules = [
              {
                options.l = lib.mkOption {
                  type = lib.types.listOf lib.types.str;
                  default = [ ];
                };
              }
            ]
            ++ map (d: { config = d.value; }) defs;
          }).config;
      };
      ownJoin = lib.mkOptionType {
        name = "ownJoin";
        check = builtins.isAttrs;
        merge = _: defs: { l = builtins.concatMap (d: d.value.l) defs; };
      };
      json = lib.types.json;
      static = lib.types.deferredModuleWith { staticModules = [ { } ]; };
      coercedIn = lib.types.attrsOf coerced;
      folded = if gen then genMerge.types.postFold (x: x) element else element;
      renamedSub = if gen then renamed element else element;
      renamedNull = if gen then renamed (genMerge.types.nullOr element) else lib.types.nullOr element;
      renamedAttrs = if gen then renamed (genMerge.types.attrsOf element) else lib.types.attrsOf element;
      nixpkgsRenamed = lib.types.attrsOf (elementOf lib lib.types) // {
        name = "settings";
      };
      holding =
        if gen then
          genMerge.types.submodule {
            options.inner = genMerge.mkOption {
              type = renamed element;
              default = { };
            };
          }
        else
          lib.types.submodule {
            options.inner = lib.mkOption {
              type = element;
              default = { };
            };
          };
    };
  # a group of options, declared by a facet's module
  groupOf = M: t: {
    options.group = {
      inherit (optionsOf M t) list sub;
    };
  };
  nixpkgsAspect =
    modules:
    lib.types.submodule {
      freeformType = lib.types.lazyAttrsOf (nixpkgsAspect modules);
      imports = [ (groupOf lib lib.types) ] ++ modules;
      options =
        optionsOf lib lib.types
        // builtins.mapAttrs (_: type: lib.mkOption { inherit type; }) (wrappersOf false);
    };
  keySemantics =
    builtins.mapAttrs
      (_: option: {
        category = "facet";
        inherit option;
      })
      (
        optionsOf genMerge genMerge.types
        // builtins.mapAttrs (_: type: genMerge.mkOption { inherit type; }) (
          wrappersOf true // { checked = genMerge.types.any; }
        )
      )
    // {
      group = {
        category = "facet";
        module = groupOf genMerge genMerge.types;
      };
    };
  consumer =
    m:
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
  # a submodule inside the module, turned once more
  consumerInner =
    m:
    (lib.evalModules {
      modules = [
        { options.inner = lib.mkOption { type = elementOf lib lib.types; }; }
        m
      ];
    }).config.inner.l;
  gv = aspects.mkGuardVocab { inherit keySemantics; };
  fire = v: if v.__guard or false then gv.applyGuard { thimble.name = "cortex"; } v else v;
  read =
    at: sel: aspect:
    sel (builtins.foldl' (v: k: fire (fire v).${k}) (fire aspect) at);
  # the four readings of one program: `defs` stand at the position `at` of one aspect
  arms =
    {
      aspectModules ? [ ],
    }:
    at: sel: defs:
    let
      place = d: lib.setAttrByPath at d;
      gen =
        wrap:
        read at sel
          (mkSchemaEval {
            inherit keySemantics aspectModules;
            modules = lib.imap0 (i: d: { config.aspects.ed = wrap i (place d); }) defs;
          }).config.aspects.ed;
      every =
        f: i: d:
        if lib.mod i 2 == 1 then f d else d;
    in
    {
      nixpkgs =
        read at sel
          (lib.evalModules {
            modules = [
              {
                options.aspects = lib.mkOption {
                  type = lib.types.lazyAttrsOf (nixpkgsAspect aspectModules);
                };
              }
            ]
            ++ map (d: { aspects.ed = place d; }) defs;
          }).config.aspects.ed;
      plain = gen (_: d: d);
      guarded = gen (every gv.vocab.always);
      nested = gen (every (d: gv.vocab.always (gv.vocab.always d)));
    };
  same = value: {
    nixpkgs = value;
    plain = value;
    guarded = value;
    nested = value;
  };
  depths = {
    d0 = [ ];
    d1 = [ "below" ];
    d2 = [
      "below"
      "low"
    ];
    d3 = [
      "below"
      "low"
      "deep"
    ];
  };
  forward = [
    "a"
    "b"
    "c"
  ];
  backward = lib.reverseList forward;
  atDepths = sel: write: builtins.mapAttrs (_: at: arms { } at sel (map write forward)) depths;
  # what a list joins, and what an evaluation above it turns once more
  asWritten = {
    d0 = same forward;
    d1 = same backward;
    d2 = same forward;
    d3 = same backward;
  };
  turned = {
    d0 = same backward;
    d1 = same forward;
    d2 = same backward;
    d3 = same forward;
  };
in
{
  flake.tests.declared-key-order = {
    test-a-list = {
      expr = atDepths (a: a.list) (n: {
        list = [ n ];
      });
      expected = asWritten;
    };
    test-an-attrset-of-lists = {
      expr = atDepths (a: a.lists.k) (n: {
        lists.k = [ n ];
      });
      expected = asWritten;
    };
    test-a-submodules-list = {
      expr = atDepths (a: a.sub.l) (n: {
        sub.l = [ n ];
      });
      expected = turned;
    };
    test-a-submodule-in-a-submodule = {
      expr = atDepths (a: a.sub.inner.l) (n: {
        sub.inner.l = [ n ];
      });
      expected = asWritten;
    };
    test-an-attrset-of-submodules = {
      expr = atDepths (a: a.subs.k.l) (n: {
        subs.k.l = [ n ];
      });
      expected = turned;
    };
    test-a-submodule-in-a-union = {
      expr = atDepths (a: a.union.l) (n: {
        union.l = [ n ];
      });
      expected = turned;
    };
    test-a-module-read-by-its-consumer = {
      expr = atDepths (a: consumer a.module) (n: {
        module.l = [ n ];
      });
      expected = turned;
    };
    test-a-group-of-options = {
      expr = {
        list = atDepths (a: a.group.list) (n: {
          group.list = [ n ];
        });
        sub = atDepths (a: a.group.sub.l) (n: {
          group.sub.l = [ n ];
        });
      };
      expected = {
        list = asWritten;
        sub = turned;
      };
    };
    # a type is read by what it is made of, not by its name
    test-a-submodule-under-another-name =
      let
        rows = builtins.mapAttrs (
          name: row:
          let
            option = row.option or name;
          in
          builtins.mapAttrs (
            _: at: arms { } at (a: row.sel a.${option}) (map (n: { ${option} = row.write n; }) forward)
          ) { inherit (depths) d0 d1; }
        ) wrapped;
        one = {
          write = n: { l = [ n ]; };
          sel = v: v.l;
        };
        inAttrs = {
          write = n: { k.l = [ n ]; };
          sel = v: v.k.l;
        };
        wrapped = {
          coerced = one;
          ownModules = one;
          ownJoin = one;
          json = one;
          tagged = {
            write = n: { left.l = [ n ]; };
            sel = v: v.left.l;
          };
          static = {
            write = n: { l = [ n ]; };
            sel = consumer;
          };
          staticInner = {
            option = "static";
            write = n: { inner.l = [ n ]; };
            sel = consumerInner;
          };
          folded = one;
          renamedSub = one;
          renamedNull = one;
          coercedIn = inAttrs;
          renamedAttrs = inAttrs;
          nixpkgsRenamed = inAttrs;
        };
        below = builtins.mapAttrs (
          _: at: arms { } at (a: a.holding.inner.l) (map (n: { holding.inner.l = [ n ]; }) forward)
        ) { inherit (depths) d0 d1; };
      in
      {
        expr = rows // {
          inherit below;
        };
        expected = builtins.mapAttrs (_: _: { inherit (turned) d0 d1; }) wrapped // {
          staticInner = { inherit (asWritten) d0 d1; };
          ownJoin = { inherit (asWritten) d0 d1; };
          json = { inherit (asWritten) d0 d1; };
          below = { inherit (asWritten) d0 d1; };
        };
      };
    # a checker (gen-types' `any`) does not show what it is made of: different lists below it are refused by name, as they
    # are without a guard, and equal ones are one value
    test-lists-below-a-checker =
      let
        value =
          defs:
          let
            v =
              read [ ] (a: a.checked)
                (mkSchemaEval {
                  inherit keySemantics;
                  modules = map (d: { config.aspects.ed = d; }) defs;
                }).config.aspects.ed;
            r = builtins.tryEval (builtins.deepSeq v v);
          in
          if r.success then r.value else "REFUSED";
        both = x: y: {
          guarded = value [
            { checked = x; }
            (gv.vocab.always { checked = y; })
          ];
          plain = value [
            { checked = x; }
            { checked = y; }
          ];
        };
        a.k = [ "a" ];
        b.k = [ "b" ];
        empty.k = [ ];
      in
      {
        expr = {
          different = both a b;
          equal = both a a;
          empty = both empty empty;
          differentKeys = both a { j = [ "b" ]; };
        };
        expected = {
          different = {
            guarded = "REFUSED";
            plain = "REFUSED";
          };
          equal = {
            guarded = a;
            plain = a;
          };
          empty = {
            guarded = empty;
            plain = empty;
          };
          differentKeys = {
            guarded = "REFUSED";
            plain = "REFUSED";
          };
        };
      };
    # an order, a priority and a condition stand with the definition they were written in
    test-properties-at-a-nested-list = {
      expr =
        builtins.mapAttrs (_: defs: arms { } depths.d1 (a: a.list) (map (list: { inherit list; }) defs))
          {
            before = [
              [ "a" ]
              (lib.mkBefore [ "b" ])
              [ "c" ]
            ];
            after = [
              [ "a" ]
              [ "b" ]
              (lib.mkAfter [ "c" ])
            ];
            force = [
              [ "a" ]
              (lib.mkForce [ "b" ])
              (lib.mkForce [ "c" ])
            ];
            off = [
              [ "a" ]
              (lib.mkIf false [ "b" ])
              [ "c" ]
            ];
            merged = [
              [ "a" ]
              (lib.mkMerge [
                [ "b" ]
                [ "x" ]
              ])
              [ "c" ]
            ];
          };
      expected = {
        before = same [
          "b"
          "c"
          "a"
        ];
        after = same [
          "b"
          "a"
          "c"
        ];
        force = same [
          "c"
          "b"
        ];
        off = same [
          "c"
          "a"
        ];
        merged = same [
          "c"
          "b"
          "x"
          "a"
        ];
      };
    };
    # an aspect module is an import: its definitions are read before the aspect's own
    test-an-aspect-modules-list = {
      expr =
        builtins.mapAttrs
          (
            _: at:
            arms { aspectModules = [ { list = [ "m" ]; } ]; } at (a: a.list) (
              map (n: { list = [ n ]; }) forward
            )
          )
          {
            inherit (depths) d0 d1;
          };
      expected = {
        d0 = same ([ "m" ] ++ forward);
        d1 = same ([ "m" ] ++ backward);
      };
    };
  };
}
