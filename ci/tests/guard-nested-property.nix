# A guard carrier discharges a property marker nested in its definitions (den-hoag-15wnx, ADR-0025 item 1).
#
# A carrier's survivors fold by the position's declared law (lib/guard.nix `applyGuardScoped`): a class
# key by its declared type, so its survivors stay module definitions; a nested aspect key by the same law,
# one level down. Before that law the survivors were pre-merged as untyped content, which carried a marker
# below the top level as data, and one survivor skipped the law altogether; so an `mkIf false`'s content
# was SERVED and an `mkForce` lost to the plain value it overrides.
#
# ★ THE REFERENCE IS T4, RUN IN THE CELL (ADR-0039; Artemis 01MAGVJFBS): the same definitions with no
# guard (the fired record's body when it fires, then the plain definition), through the aspect type. Each
# side is read as a class reads it: every class key at the top, `sub` and `sub.sub2` positions through
# nixpkgs' class evaluation (`classEval`), each reading its value or "THROWS" (a catchable refusal), so a
# cell where both refuse is a cell too. The grid's leaves are scalars, so it cannot see order: order is
# pinned by `test-order-*` below, and is T4's at depth-0 class keys only (lib/guard.nix `contentLaw`).
#
# THE GRID: carrier shape × depth × wrapper. Shapes: `fire` (the record fires beside the plain definition),
# `quiet` (it does not: one survivor), `clash` (it fires and writes the plain definition's keys: the
# priority cells), and `body` (the marker sits in the fired RECORD's body rather than the plain
# definition). Depths: `d1`/`d2` nested aspect keys, `c1` a class key, `c2` a scalar in class content.
#
# NOT THE GRID, each stated where it is pinned:
#   · a nested aspect whose every definition discharges is KEPT and empty where it is read, as nixpkgs'
#     submodule under `lazyAttrsOf` is: `test-all-discharged-field-is-kept` and
#     `test-all-discharged-field-is-empty` here, and `nested-aspect-switched-off`.
#   · a top-level priority on the definition itself (depth 0) is discharged by the aspect option before the
#     carrier exists, so it is outside this law; this unit leaves it as it was.
#   · a module function or an `includes` at a nested key is a typed position (route (a), den-hoag-3849t),
#     typed at load; a priority over one keeps its priority to the discharge (`partialAttrsOf`,
#     den-hoag-fjdnf), so it ranges over the fired content as T4's does: `test-priority-over-a-typed-*`.
#   · survivors that are not all plain attrsets (a scalar body at a freeform field, as gen-demo's corpus
#     writes `stitch.trim`; a construction carrying `__mint`) take `anything` whole:
#     `test-scalar-survivors-*`, `test-minted-survivor-*` here, the mixed refusal in the error plane.
#
# RED: the class key folded as untyped content (main before the declared law: the eight `ifFalse` cells
# whose `mkIf false` sits in a class value); the one-survivor short-circuit restored in lib/guard.nix
# (every `quiet` cell carrying a marker); the nested position reading a winner as data rather than as
# module config (`mergeDefs = law` in `contentLaw`'s `self`): the 22 `fire`/`quiet`/`body` and `clash` cells
# whose wrapper is a priority over a property (`forceIfTrue`, `defaultIfTrue`, `forceMerge`; `clash`
# reads `defaultIfTrue` as T4 does, because the default loses at `sub`), the leak column's 30 paths, and the
# witness below.
{
  lib,
  aspects,
  mkSchemaEval,
  genMerge,
  ...
}:
let
  np = lib;
  gv = aspects.mkGuardVocab { };
  try =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "THROWS";
  fires.thimble.name = "cortex";
  quiet.thimble.name = "vault";
  rec_ = body: { config.aspects.main = gv.vocab.whenEq [ "thimble" "name" ] "cortex" body; };
  plain = v: { config.aspects.main = v; };
  # each wrapper, written with constructor set `L`
  W = L: {
    ifFalse = L.mkIf false;
    ifTrue = L.mkIf true;
    merge =
      v:
      L.mkMerge [
        v
        { classOne.m = "M"; }
      ];
    force = L.mkForce;
    default = L.mkDefault;
    before = L.mkBefore;
    # a priority over a property, and its reverse as a control: the override strip leaves the inner
    # property on the winner, and a nested position reads it as module config, as T4's submodule does
    forceIfTrue = v: L.mkForce (L.mkIf true v);
    forceIfFalse = v: L.mkForce (L.mkIf false v);
    defaultIfTrue = v: L.mkDefault (L.mkIf true v);
    forceMerge =
      v:
      L.mkForce (
        L.mkMerge [
          v
          { classOne.m = "M"; }
        ]
      );
    ifTrueForce = v: L.mkIf true (L.mkForce v);
  };
  composed = [
    "forceIfTrue"
    "forceIfFalse"
    "defaultIfTrue"
    "forceMerge"
    "ifTrueForce"
  ];
  D = {
    d1 = w: { sub = w { classTwo.s = "S"; }; };
    d2 = w: { sub.sub2 = w { classTwo.s = "S"; }; };
    c1 = w: { classTwo = w { s = "S"; }; };
    c2 = w: { classTwo.s = w "S"; };
  };
  # each shape's record body and plain definition, the wrapped value placed by `x`
  S = {
    fire = {
      ctx = fires;
      rb = _: { classTwo.r = "R"; };
      pl = x: x;
    };
    quiet = {
      ctx = quiet;
      rb = _: { classTwo.r = "R"; };
      pl = x: x;
    };
    clash = {
      ctx = fires;
      rb = _: {
        classTwo.s = "R";
        sub.classTwo.s = "R";
        sub.sub2.classTwo.s = "R";
      };
      pl = x: x;
    };
    body = {
      ctx = fires;
      rb = x: x;
      pl = _: { classOne.p = "P"; };
    };
  };
  carrier =
    s: d: w:
    let
      x = D.${d} (W genMerge).${w};
    in
    gv.applyGuard S.${s}.ctx
      (mkSchemaEval {
        modules = [
          (rec_ (S.${s}.rb x))
          (plain (S.${s}.pl x))
        ];
      }).config.aspects.main;
  # T4: the same definitions, unguarded, through the aspect type
  reference =
    s: d: w:
    let
      x = D.${d} (W genMerge).${w};
    in
    (mkSchemaEval {
      modules = (if s == "quiet" then [ ] else [ (plain (S.${s}.rb x)) ]) ++ [ (plain (S.${s}.pl x)) ];
    }).config.aspects.main;
  classKeys = [
    "classOne"
    "classTwo"
  ];
  # a class value as a class reads it: nixpkgs' class evaluation, freeform, `_module` dropped
  classEval =
    m:
    if m == null then
      null
    else
      removeAttrs
        (np.evalModules {
          modules = [
            { freeformType = np.types.lazyAttrsOf np.types.anything; }
            m
          ];
        }).config
        [ "_module" ];
  # the same, for a class that declares `l` a list of strings
  classEvalL =
    m:
    removeAttrs
      (np.evalModules {
        modules = [
          { options.l = np.mkOption { type = np.types.listOf np.types.str; }; }
          m
        ];
      }).config
      [ "_module" ];
  # an aspect value with every class key, at any depth, read through `classEval`
  asContent =
    v:
    builtins.mapAttrs (
      k: x:
      if builtins.elem k classKeys then
        classEval x
      else if builtins.isAttrs x then
        asContent x
      else
        x
    ) v;
  # the grid's reading: each class key at the three positions the grid writes, each its value or "THROWS"
  read =
    v:
    lib.mapAttrs
      (
        _: at:
        lib.genAttrs classKeys (
          k:
          try (
            classEval (
              let
                n = lib.attrByPath at null v;
              in
              if builtins.isAttrs n then n.${k} or null else null
            )
          )
        )
      )
      {
        top = [ ];
        sub = [ "sub" ];
        sub2 = [
          "sub"
          "sub2"
        ];
      };
  grid = lib.listToAttrs (
    lib.concatMap (
      s:
      lib.concatMap (
        d:
        map (
          w:
          let
            n = "${s}-${d}-${w}";
          in
          {
            name = "test-${n}";
            value = {
              expr = try (read (carrier s d w));
              expected = try (read (reference s d w));
            };
          }
        ) (builtins.attrNames (W np))
      ) (builtins.attrNames D)
    ) (builtins.attrNames S)
  );
  fireMain =
    ctx: defs: gv.applyGuard ctx (mkSchemaEval { modules = map plain defs; }).config.aspects.main;
  # den-hoag-fjdnf: a priority over a nested value holding a typed position (an `includes`), beside a record
  # that writes the top description (`quiet`) or the nested keys as well (`clash`). Rendered as every
  # explicit description, depth first.
  e = n: { description = n; };
  bodies = {
    quiet.description = "g";
    clash = {
      description = "g";
      sub = {
        description = "r";
        inner.description = "ri";
      };
    };
    subDefault = {
      description = "g";
      sub = genMerge.mkDefault { description = "R"; };
    };
    innerDefault = {
      description = "g";
      sub.inner = genMerge.mkDefault { description = "ri"; };
    };
  };
  served =
    shape: defs:
    fireMain fires ([ (gv.vocab.whenEq [ "thimble" "name" ] "cortex" bodies.${shape}) ] ++ defs);
  # the paths in a served value holding a property marker (`_type`): a marker served as data
  leaks =
    at: v:
    if builtins.isAttrs v then
      lib.optional (v ? _type) (builtins.concatStringsSep "." at)
      ++ builtins.concatLists (
        map (k: leaks (at ++ [ k ]) v.${k}) (
          builtins.filter (k: k != "_module" && k != "__functor" && k != "_type") (builtins.attrNames v)
        )
      )
    else if builtins.isList v then
      builtins.concatLists (lib.imap0 (i: leaks (at ++ [ "[${toString i}]" ])) v)
    else
      [ ];
  overDepth1 = {
    force = served "quiet" [ { sub = genMerge.mkForce { includes = [ (e "e") ]; }; } ];
    defaultMixed = served "quiet" [
      {
        sub = genMerge.mkDefault {
          includes = [ (e "e") ];
          description = "s";
        };
      }
    ];
    clashForce = served "clash" [ { sub = genMerge.mkForce { includes = [ (e "e") ]; }; } ];
    clashDefault = served "clash" [
      {
        sub = genMerge.mkDefault {
          includes = [ (e "e") ];
          description = "s";
        };
      }
    ];
  };
  overDepth2 = {
    clashForce = served "clash" [ { sub.inner = genMerge.mkForce { includes = [ (e "e") ]; }; } ];
    clashDefault = served "clash" [
      {
        sub.inner = genMerge.mkDefault {
          includes = [ (e "e") ];
          description = "s";
        };
      }
    ];
    twoPlain = served "clash" [
      { sub = genMerge.mkForce { includes = [ (e "e") ]; }; }
      { sub.includes = [ (e "e2") ]; }
    ];
    forceInForce = served "clash" [
      { sub = genMerge.mkForce { inner = genMerge.mkForce { includes = [ (e "e") ]; }; }; }
      { sub = genMerge.mkForce { inner.includes = [ (e "e2") ]; }; }
    ];
  };
  # every definition of a typed position discharges to nothing, beside a record's `mkDefault` there
  noWinner = {
    ifFalseVsRecDefault1 = served "subDefault" [
      { sub = genMerge.mkIf false { includes = [ (e "a") ]; }; }
    ];
    ifFalseVsRecDefault2 = served "innerDefault" [
      { sub.inner = genMerge.mkIf false { includes = [ (e "a") ]; }; }
    ];
  };
  render =
    v:
    if builtins.isAttrs v then
      (if v ? description then [ v.description ] else [ ])
      ++ builtins.concatMap render (v.includes or [ ])
      ++ (if v ? sub then render v.sub else [ ])
      ++ (if v ? inner then render v.inner else [ ])
    else
      [ ];
in
{
  flake.tests.guard-nested-property = grid // {
    # The grid's subject cells, as literals, so a reader sees the value without running the reference.
    # n4f's shape: an `mkIf false` two keys down is discharged, and its parent stays, holding the kept,
    # empty field, as T4's does.
    test-mkif-false-content-is-not-served = {
      expr =
        let
          v = carrier "fire" "d2" "ifFalse";
        in
        {
          classTwo = classEval v.classTwo;
          sub = builtins.attrNames v.sub;
          sub2 = try v.sub.sub2;
        };
      expected = {
        classTwo.r = "R";
        sub = [ "sub2" ];
        sub2 = { };
      };
    };
    # den-hoag-fjdnf (15wnx OQ1 arm α): the typed half of a definition is folded at load and keeps the
    # priority that selected it, so the priority ranges over its remainder and the fired record together,
    # as T4's does. Each expected value is T4's (the record's body as a plain sibling, no carrier), read
    # with the same renderer. RED (the partial fold's priority dropped): the element lost, `["g"]`.
    test-priority-over-a-typed-position-at-depth-1 = {
      expr = builtins.mapAttrs (_: render) overDepth1;
      expected = {
        force = [
          "g"
          "e"
        ];
        defaultMixed = [
          "g"
          "s"
          "e"
        ];
        clashForce = [
          "g"
          "e"
        ];
        clashDefault = [
          "g"
          "r"
          "ri"
        ];
      };
    };
    # depth 2, and two plain definitions whose priorities the load-time pass resolves between them
    test-priority-over-a-typed-position-at-depth-2 = {
      expr = builtins.mapAttrs (_: render) overDepth2;
      expected = {
        clashForce = [
          "g"
          "r"
          "e"
        ];
        clashDefault = [
          "g"
          "r"
          "ri"
        ];
        twoPlain = [
          "g"
          "e"
        ];
        forceInForce = [
          "g"
          "e"
        ];
      };
    };
    # A typed position none of whose definitions survives discharge is the priority monoid's identity (gen-merge
    # `mergeDefsPartial`), so the record's `mkDefault` there is served, as T4's is. RED (an empty value at the
    # default priority in its place): the record's description lost, `["g"]`.
    test-a-typed-position-with-no-winner-is-the-identity = {
      expr = builtins.mapAttrs (_: render) noWinner;
      expected = {
        ifFalseVsRecDefault1 = [
          "g"
          "R"
        ];
        ifFalseVsRecDefault2 = [
          "g"
          "ri"
        ];
      };
    };
    # The leak column: no cell above serves a property marker as data. The control, same scan: a marker in a
    # plain value is found.
    test-priority-over-a-typed-position-serves-no-marker = {
      expr = {
        control = leaks [ ] {
          a.b = genMerge.mkForce 1;
          c = [ (genMerge.mkDefault 2) ];
        };
        cells = lib.concatLists (
          lib.mapAttrsToList (n: v: map (at: "${n}: ${at}") (leaks [ ] v)) (
            lib.mapAttrs' (n: lib.nameValuePair "d1-${n}") overDepth1
            // lib.mapAttrs' (n: lib.nameValuePair "d2-${n}") overDepth2
            // noWinner
          )
        );
      };
      expected = {
        control = [
          "a.b"
          "c.[0]"
        ];
        cells = [ ];
      };
    };
    # The leak column over the composed wrappers at the nested depths: no carrier serves a property marker
    # as data at an aspect position. Class keys are not scanned: a class key's survivors are module
    # definitions the class's own evaluation resolves (ADR-0029), and the grid reads them against T4.
    # RED (the nested receiver reading a winner as data, `mergeDefs = law`): 30 cells, one path each.
    test-priority-over-a-property-serves-no-marker = {
      expr = lib.concatMap (
        s:
        lib.concatMap
          (
            d:
            lib.concatMap (
              w:
              map (at: "${s}-${d}-${w}: ${at}") (
                builtins.filter (at: !(lib.any (k: lib.hasInfix k at) classKeys)) (leaks [ ] (carrier s d w))
              )
            ) composed
          )
          [
            "d1"
            "d2"
          ]
      ) (builtins.attrNames S);
      expected = [ ];
    };
    # The filed witness: `mkForce (mkIf true X)` at a nested key beside a firing guard serves X, as it does
    # with no guard and with no `mkForce`. RED (`mergeDefs = law`): the carrier's `sub` holds the `mkIf`
    # marker's keys, and its class content reads `null`.
    test-priority-over-a-property-at-a-nested-key-beside-a-guard = {
      expr =
        let
          v = genMerge.mkForce (genMerge.mkIf true { classTwo.s = "S"; });
          sub = m: try (classEval ((m.sub or { }).classTwo or null));
        in
        {
          withGuard = sub (
            fireMain fires [
              (gv.vocab.whenEq [ "thimble" "name" ] "cortex" { classTwo.r = "R"; })
              { sub = v; }
            ]
          );
          withoutGuard = sub (mkSchemaEval { modules = [ (plain { sub = v; }) ]; }).config.aspects.main;
          withoutForce = sub (
            fireMain fires [
              (gv.vocab.whenEq [ "thimble" "name" ] "cortex" { classTwo.r = "R"; })
              { sub = genMerge.mkIf true { classTwo.s = "S"; }; }
            ]
          );
        };
      expected = {
        withGuard.s = "S";
        withoutGuard.s = "S";
        withoutForce.s = "S";
      };
    };
    # The controls of the error plane's refusals (`ci/tests-error.nix` `guard-nested-property`): a marker
    # that is not under a residual property, and a plain scalar, are served beside a guard as before.
    test-marker-outside-a-residual-property-is-served = {
      expr =
        let
          at =
            v:
            asContent
              (fireMain fires [
                (gv.vocab.whenEq [ "thimble" "name" ] "cortex" { classTwo.r = "R"; })
                { sub = v; }
              ]).sub;
        in
        {
          ifBefore = at (genMerge.mkIf true (genMerge.mkBefore { classTwo.s = "S"; }));
          forceBefore = at (genMerge.mkForce (genMerge.mkBefore { classTwo.s = "S"; }));
          definition = at (
            genMerge.mkDefinition {
              file = "f";
              value.classTwo.s = "S";
            }
          );
          scalar =
            (fireMain fires [
              (gv.vocab.whenEq [ "thimble" "name" ] "cortex" { classTwo.r = "R"; })
              { sub = 5; }
            ]).sub;
        };
      expected = {
        ifBefore.classTwo.s = "S";
        forceBefore.classTwo.s = "S";
        definition.classTwo.s = "S";
        scalar = 5;
      };
    };
    # The typed half folds one key at a time: reading a sibling key does not force a key whose condition
    # throws. RED (the no-winner test made a key filter, `isDefinedBy`): `SIBLING-FORCED`.
    test-a-partial-fold-reads-one-key-lazily = {
      expr =
        render
          (served "quiet" [
            { sub = genMerge.mkIf (throw "SIBLING-FORCED") { includes = [ (e "a") ]; }; }
            { other.includes = [ (e "b") ]; }
          ]).other;
      expected = [ "b" ];
    };
    # one survivor takes the law: the marker is discharged, not carried
    test-one-survivor-discharges = {
      expr = asContent (carrier "quiet" "d1" "ifTrue");
      expected.sub.classTwo.s = "S";
    };
    # a priority at a nested key ranges over the fired record's content: `mkForce` beats the record's
    # `R`, `mkDefault` loses to it
    test-nested-priority-ranges-over-the-fired-record = {
      expr = {
        force = (classEval (carrier "clash" "d1" "force").sub.classTwo).s;
        default = (classEval (carrier "clash" "d1" "default").sub.classTwo).s;
      };
      expected = {
        force = "S";
        default = "R";
      };
    };
    # mkOrder on a list across the record and the plain definition, at a depth-0 class key: the class
    # declares `l` a `listOf`, the declared concatenation (nixpkgs' `anything` refuses two lists), and the
    # survivors reach it in T4's order, so `mkBefore` puts the plain definition first.
    test-order-across-the-record-and-the-plain-definition = {
      expr =
        classEvalL
          (fireMain fires [
            (gv.vocab.whenEq [ "thimble" "name" ] "cortex" { classTwo.l = [ "R" ]; })
            { classTwo.l = genMerge.mkBefore [ "S" ]; }
          ]).classTwo;
      expected.l = [
        "S"
        "R"
      ];
    };
    # A CLASS key whose every definition discharges is the class's declared absence, `null`, not the lazy
    # freeform field's refusal: it is a declared option (`classOptions`, default `null`). The twin is T4
    # itself, the same plain definition with no guard beside it. RED (the class key folded as untyped
    # content, main before the declared law): refused where read, "no definitions after priority resolution".
    test-all-discharged-class-key-is-t4s-null = {
      expr =
        let
          defs = [
            (gv.vocab.whenEq [ "thimble" "name" ] "cortex" { classTwo.r = "R"; })
            { classTwo = genMerge.mkIf false { s = "S"; }; }
          ];
        in
        {
          carrier = try (fireMain quiet defs).classTwo;
          t4 =
            try
              (mkSchemaEval { modules = [ (plain (builtins.elemAt defs 1)) ]; }).config.aspects.main.classTwo;
        };
      expected = {
        carrier = null;
        t4 = null;
      };
    };
    # The kept field: present in the key set, and its sibling reads beside it (per-field laziness).
    test-all-discharged-field-is-kept = {
      expr = {
        keys = builtins.attrNames (carrier "fire" "d1" "ifFalse");
        sibling = (classEval (carrier "fire" "d1" "ifFalse").classTwo).r;
      };
      expected = {
        keys = [
          "classTwo"
          "sub"
        ];
        sibling = "R";
      };
    };
    # The kept field read: empty, and none of the switched-off content. RED (gen-merge's nested discharge
    # reverted): `S` served; (`orEmpty` left out of the content law): refused, "no definitions".
    test-all-discharged-field-is-empty = {
      expr = try (carrier "fire" "d1" "ifFalse").sub;
      expected = { };
    };
    # The value-kind axis: a marker that is a LIST ELEMENT is content, not a definition, and is carried
    # on both engines.
    test-list-element-marker-is-carried-as-nixpkgs-carries-it = {
      expr = try (
        asContent (
          fireMain quiet [
            (gv.vocab.whenEq [ "thimble" "name" ] "cortex" { classTwo.r = "R"; })
            { classTwo.l = [ (genMerge.mkIf false "x") ]; }
          ]
        )
      );
      expected = {
        classTwo.l = [
          {
            _type = "if";
            condition = false;
            content = "x";
          }
        ];
      };
    };
    # A guard over a SCALAR at a freeform field, written twice (the corpus's `stitch.trim`): the firing
    # survivor is served, and two firing equal scalars agree. RED (the field level applied to every
    # survivor list): refused as definitions `lazyAttrsOf' cannot consume.
    test-scalar-survivors-take-anything = {
      expr =
        let
          trim =
            ctx: a: b:
            gv.applyGuard ctx
              (mkSchemaEval {
                modules = [
                  { config.aspects.main.trim = a; }
                  { config.aspects.main.trim = b; }
                ];
              }).config.aspects.main.trim;
        in
        {
          one = trim fires (gv.vocab.whenEq [ "thimble" "name" ] "cortex" "piping") (
            gv.vocab.whenEq [ "thimble" "name" ] "damask" "lace"
          );
          equal = trim fires (gv.vocab.always "piping") (gv.vocab.always "piping");
        };
      expected = {
        one = "piping";
        equal = "piping";
      };
    };
    # A construction (an attrset carrying `__mint`) is carried WHOLE, as `anything` carries it, and not
    # rebuilt through the field level: its marker-shaped key is data of the construction and survives.
    # RED (the field level applied to it): `sub` discharged, kept, and refused where it is read.
    test-minted-survivor-carried-whole = {
      expr =
        try
          (fireMain quiet [
            (gv.vocab.whenEq [ "thimble" "name" ] "cortex" { classTwo.r = "R"; })
            {
              __mint = "m";
              sub = genMerge.mkIf false 1;
            }
          ]).sub;
      expected = {
        _type = "if";
        condition = false;
        content = 1;
      };
    };
    # LIVE CONTROL: no marker, the guard fires; served alike before and after
    test-control-no-marker = {
      expr = asContent (
        fireMain fires [
          (gv.vocab.whenEq [ "thimble" "name" ] "cortex" { classTwo.r = "R"; })
          { sub.classTwo.s = "S"; }
        ]
      );
      expected = {
        classTwo.r = "R";
        sub.classTwo.s = "S";
      };
    };
  };
}
