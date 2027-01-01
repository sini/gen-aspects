# THE MINT PLACES AND LABELS AN APPLIED ENTRY'S CLASS VALUES IN PLACE (den-hoag-ciixa, arm R).
#
# `instanceOf`'s `entry` is the fired body with each class value (its own class keys, and those of its
# key-less unnamed plain inline elements) passed through `labelEntry`. Class properties are local to
# the aspect. Properties inside the resulting module are for the terminal.
#
# Every cell reads the class values the mint publishes on BOTH terminals the library is consumed by,
# gen-merge `evalModuleTree` and nixpkgs `evalModules`, laid out member by member the way a delivery
# lays them out (a member's own value, then its inline elements'). The lifted bodies are written here by
# hand in the shape gen-rules' `liftOf` emits, `{ <class> = wrap { imports = [ F ]; }; }` with `F` a
# functor module; the lift-produced forms themselves are gen-rules' and gen-delivery's cells.
#
# Each cell names the arm that turns it red.
{
  lib,
  aspects,
  genMerge,
  genIdentity,
  mkSchemaEval,
  ...
}:
let
  M = genMerge;
  tryValue =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "REFUSED";
  sorted = v: if builtins.isList v then builtins.sort builtins.lessThan v else v;
  entity = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
  g = body: aspects.guard (aspects.pred.has "host") body;
  own = n: { l = [ n ]; };
  # gen-rules `liftOf`'s emitted class value: the closure applied to its coordinates, as a functor module
  # over the module arguments, under the `mkIf` (`wrap`) it was written under
  Fm = m: {
    __functionArgs = { };
    __functor = _: _: m;
  };
  lift = wrap: m: { classOne = wrap { imports = [ (Fm m) ]; }; };
  file = "/fx/aspects.nix";

  # the applied bodies, kept beside the registry so a cell can read base's publication (the fired body
  # as authored) next to the mint's
  bodies = {
    # loader lifts under a class-root `mkIf` (spec C1)
    lIf = lift (M.mkIf true) (own "pingu");
    lIfF = lift (M.mkIf false) (own "pingu");
    lIfIf = lift (x: M.mkIf true (M.mkIf false x)) (own "pingu");
    lIfForce = lift (M.mkIf true) { l = M.mkForce [ "forced" ]; };
    lIfImp = lift (M.mkIf true) { imports = [ (own "nested") ]; };
    # `mkIf true (mkMerge [ <closure> m2 ])`: the closure's slot is emptied and its node lifted under
    # the condition (gen-rules `classAt`), so the aspect keeps a root `mkMerge` under the `mkIf`
    lIfMergeP.classOne = M.mkIf true (
      M.mkMerge [
        { }
        (own "m2")
      ]
    );
    lIfMergeN = lift (M.mkIf true) (own "m1");
    # door lifts (spec C2): the aspect keeps its inline element, the lifted node stands beside it
    dLiftP = {
      classOne = { };
      includes = [ { classOne = own "inc"; } ];
    };
    dLiftIfN = lift (M.mkIf true) (own "own");
    dLiftIfFN = lift (M.mkIf false) (own "own");
    dLiftN = lift (x: x) (own "own");
    # precedence (spec C4)
    dForce.classOne = M.mkForce (own "own");
    dWrapped.classOne = M.mkOrder 100 (M.mkForce (M.mkIf true (own "own")));
    dInline.includes = [ { classOne = M.mkDefault (own "own"); } ];
    dDisabled.classOne = M.mkForce (M.mkIf false (throw "disabled class"));
    dLocal.classOne = M.mkMerge [
      (M.mkForce (own "own"))
      (M.mkDefault { l = throw "losing class"; })
    ];
    dReturned.classOne = { pkgs, ... }: M.mkForce (own "own");
    dDef.classOne = M.mkDefault (own "own");
    dInner.classOne.l = M.mkForce [ "own" ];
    dIfF.classOne = M.mkIf false (own "own");
    # order (spec C5)
    dWith = {
      includes = [ { classOne = own "inc"; } ];
      classOne = own "own";
    };
    # the reach beyond lifts (gate P-1): a class-root `mkIf` over a body base refuses at module level
    dIfImp.classOne = M.mkIf true { imports = [ (own "nested") ]; };
    dIfOpt.classOne = M.mkIf true {
      options.zz = M.mkOption { default = 1; };
      config.l = [ "opt" ];
    };
    dIfFn.classOne = M.mkIf true ({ pkgs, ... }: own "ifn-${pkgs}");
    dUnnamedIfImp.includes = [ { classOne = M.mkIf true { imports = [ (own "unested") ]; }; } ];
    # named content is left as authored (gate P-2): its `mkIf` reaches the terminal as written
    dNamedIfImp.includes = [
      {
        name = "nm";
        classOne = M.mkIf true { imports = [ (own "nnested") ]; };
      }
    ];
    # labels and shapes (spec C6, gate P-4)
    dFn.classOne = { pkgs, ... }: own "fn-${pkgs}";
    dOwnFile.classOne = {
      _file = "authored.nix";
      l = [ "af" ];
    };
    dOrd.classOne = M.mkOrder 100 (own "ord");
    dMerge.classOne = M.mkMerge [ (own "mg") ];
  };
  defs = lib.mapAttrs (_: g) bodies // {
    shared.classOne = own "shared";
    sTux.classOne = own "tux";
    sIf.classOne = M.mkIf true (own "pingu");
    sIfF.classOne = M.mkIf false (own "pingu");
    sIfIf.classOne = M.mkIf true (M.mkIf false (own "pingu"));
    sIfForce.classOne = M.mkIf true { l = M.mkForce [ "forced" ]; };
    sIfImp.classOne = M.mkIf true { imports = [ (own "nested") ]; };
    sIfMerge.classOne = M.mkIf true (
      M.mkMerge [
        (own "m1")
        (own "m2")
      ]
    );
    sIfOpt.classOne = M.mkIf true {
      options.zz = M.mkOption { default = 1; };
      config.l = [ "opt" ];
    };
    sIfFn.classOne = M.mkIf true ({ pkgs, ... }: own "ifn-${pkgs}");
  };
  as =
    (mkSchemaEval {
      modules = [
        {
          _file = file;
          config.aspects = defs;
        }
      ];
    }).config.aspects;
  cnf.keySemantics = {
    classOne.category = "class";
    classTwo.category = "class";
  };
  aspectOf = n: aspects.aspectId [ "probe" ] { name = n; };
  instance =
    n:
    aspects.instanceOf cnf { } {
      aspect = aspectOf n;
      context.host = "h1";
      sources.host = entity "h1";
    } as.${n};
  # a member's class values in delivery order: its own, then each inline element's
  valuesOf =
    body:
    [ (body.classOne or null) ]
    ++ map (x: x.classOne or null) (builtins.filter builtins.isAttrs (body.includes or [ ]));
  appliedOf = n: if bodies ? ${n} then valuesOf (instance n).entry else [ as.${n}.classOne ];
  # base's publication, `entry = fired.value`: the body as authored
  baseOf = n: if bodies ? ${n} then valuesOf bodies.${n} else [ as.${n}.classOne ];
  gm =
    ms:
    let
      r = M.evalModuleTree { } [
        {
          options.l = M.mkOption {
            type = M.types.listOf M.types.str;
            default = [ ];
          };
          config._module.args.pkgs = "P";
        }
        { imports = builtins.filter aspects.hasClassContent ms; }
      ];
    in
    {
      inherit (r.config) l;
      files = r.options.l.files;
    };
  np =
    ms:
    let
      r = lib.evalModules {
        modules = [
          {
            options.l = lib.mkOption {
              type = lib.types.listOf lib.types.str;
              default = [ ];
            };
            config._module.args.pkgs = "P";
          }
          { imports = builtins.filter aspects.hasClassContent ms; }
        ];
      };
    in
    {
      inherit (r.config) l;
      files = r.options.l.files;
    };
  read =
    term: of: field: ns:
    tryValue (term (builtins.concatMap of ns)).${field};
  hosts = lib.mapAttrs (
    _: ns: f:
    f ns
  );
in
{
  # C1/C2 (gate K-2): a lifted closure under a class-root `mkIf` delivers its static twin's set, on both
  # terminals (a root `mkMerge` only on gen-merge, which reads one; nixpkgs refuses it at module level,
  # static and applied alike). RED (base, gen-aspects 62ad9a0): every lifted row REFUSED, the `mkIf`
  # pushed down onto `imports`.
  flake.tests.applied-class-values.test-a-lifted-class-root-mkIf-delivers-its-static-twins-set =
    let
      pairs = {
        if_ = [
          [
            "lIf"
            "shared"
            "sTux"
          ]
          [
            "sIf"
            "shared"
            "sTux"
          ]
        ];
        ifF = [
          [
            "lIfF"
            "shared"
            "sTux"
          ]
          [
            "sIfF"
            "shared"
            "sTux"
          ]
        ];
        ifIf = [
          [
            "lIfIf"
            "shared"
          ]
          [
            "sIfIf"
            "shared"
          ]
        ];
        ifForce = [
          [
            "lIfForce"
            "shared"
          ]
          [
            "sIfForce"
            "shared"
          ]
        ];
        ifImp = [
          [
            "lIfImp"
            "shared"
          ]
          [
            "sIfImp"
            "shared"
          ]
        ];
      };
      twin =
        term: p:
        let
          a = sorted (read term appliedOf "l" (builtins.elemAt p 0));
          s = sorted (read term appliedOf "l" (builtins.elemAt p 1));
        in
        {
          inherit a;
          same = a == s;
        };
      door = term: {
        DLIF = sorted (
          read term appliedOf "l" [
            "dLiftP"
            "dLiftIfN"
            "shared"
          ]
        );
        DLIFF = sorted (
          read term appliedOf "l" [
            "dLiftP"
            "dLiftIfFN"
            "shared"
          ]
        );
      };
    in
    {
      expr = {
        gm = lib.mapAttrs (_: twin gm) pairs // {
          ifMerge = twin gm [
            [
              "lIfMergeP"
              "lIfMergeN"
              "shared"
            ]
            [
              "sIfMerge"
              "shared"
            ]
          ];
        };
        np = lib.mapAttrs (_: twin np) pairs;
        doorGm = door gm;
        doorNp = door np;
      };
      expected =
        let
          rows = {
            if_ = {
              a = [
                "pingu"
                "shared"
                "tux"
              ];
              same = true;
            };
            ifF = {
              a = [
                "shared"
                "tux"
              ];
              same = true;
            };
            ifIf = {
              a = [ "shared" ];
              same = true;
            };
            ifForce = {
              a = [ "forced" ];
              same = true;
            };
            ifImp = {
              a = [
                "nested"
                "shared"
              ];
              same = true;
            };
          };
          door = {
            DLIF = [
              "inc"
              "own"
              "shared"
            ];
            DLIFF = [
              "inc"
              "shared"
            ];
          };
        in
        {
          gm = rows // {
            ifMerge = {
              a = [
                "m1"
                "m2"
                "shared"
              ];
              same = true;
            };
          };
          np = rows;
          doorGm = door;
          doorNp = door;
        };
    };

  # A class priority ranks this aspect's definitions. Only an inner priority can drop another aspect's mark.
  flake.tests.applied-class-values.test-precedence-equals-base =
    let
      at =
        term: of: n:
        sorted (
          read term of "l" [
            n
            "shared"
          ]
        );
      rows = term: {
        applied = lib.genAttrs [
          "dForce"
          "dDef"
          "dInner"
          "dIfF"
          "dWrapped"
          "dInline"
          "dDisabled"
          "dLocal"
          "dReturned"
        ] (at term appliedOf);
        raw = lib.genAttrs [ "dForce" "dDef" ] (at term baseOf);
      };
      both = [
        "own"
        "shared"
      ];
      expected = {
        applied = {
          dForce = both;
          dDef = both;
          dInner = [ "own" ];
          dIfF = [ "shared" ];
          dWrapped = both;
          dInline = both;
          dDisabled = [ "shared" ];
          dLocal = both;
          dReturned = [ "own" ];
        };
        raw = {
          dForce = [ "own" ];
          dDef = [ "shared" ];
        };
      };
    in
    {
      expr = {
        gm = rows gm;
        np = rows np;
      };
      expected = {
        gm = expected;
        np = expected;
      };
    };

  # C5: order equals base, as LISTS, on both terminals: a member with an inline element, either side of a
  # static member, and a door lift's node beside its aspect. RED a label that adds an import level
  # (`{ _file; imports = [ v ]; }`, the `setDefaultModuleLocation` form; gate arm IMP): the lift family
  # moves (gate P-7: the D family alone does not see it).
  flake.tests.applied-class-values.test-order-equals-base =
    let
      hs = {
        D = [
          "dWith"
          "shared"
        ];
        D2 = [
          "shared"
          "dWith"
        ];
        DL = [
          "dLiftP"
          "dLiftN"
          "shared"
        ];
        DL2 = [
          "shared"
          "dLiftP"
          "dLiftN"
        ];
      };
      at = term: of: lib.mapAttrs (_: read term of "l") hs;
    in
    {
      expr = {
        gm = at gm appliedOf;
        np = at np appliedOf;
        gmIsBase = at gm appliedOf == at gm baseOf;
        npIsBase = at np appliedOf == at np baseOf;
      };
      # base's reading of this layout, the lists the spec measured through delivery for `D` and `DL`
      expected =
        let
          v = {
            D = [
              "shared"
              "inc"
              "own"
            ];
            D2 = [
              "shared"
              "inc"
              "own"
            ];
            DL = [
              "shared"
              "own"
              "inc"
            ];
            DL2 = [
              "shared"
              "own"
              "inc"
            ];
          };
        in
        {
          gm = v;
          np = v;
          gmIsBase = true;
          npIsBase = true;
        };
    };

  # C6: every applied class value carries the static fold's label on both terminals: a member's own
  # value and its inline element's, a whole-value `mkForce`, a module function, and a lifted node; an
  # authored `_file` is kept. RED (base): every applied definition reads `<unknown-file>`.
  flake.tests.applied-class-values.test-applied-class-values-carry-the-static-label =
    let
      hs = {
        D = [
          "dWith"
          "shared"
        ];
        DF = [ "dForce" ];
        DFN = [ "dFn" ];
        DOF = [ "dOwnFile" ];
        DLIF = [ "dLiftIfN" ];
      };
      at = term: lib.mapAttrs (_: ns: sorted (read term appliedOf "files" ns)) hs;
      via = p: "${file}, via option ${p}";
      v = {
        D = [
          (via "dWith.classOne")
          (via "dWith.includes.0.classOne")
          (via "shared.classOne")
        ];
        DF = [ (via "dForce.classOne") ];
        DFN = [ (via "dFn.classOne") ];
        DOF = [ "authored.nix" ];
        DLIF = [ (via "dLiftIfN.classOne") ];
      };
    in
    {
      expr = {
        gm = at gm;
        np = at np;
      };
      expected = {
        gm = v;
        np = v;
      };
    };

  # The reach beyond lifts (gate P-1, P-2): every applied class-root `mkIf` base refuses at module level
  # (a body with `imports` or `options`, a module function under the condition, the same in an unnamed
  # inline element) reads its static twin's set on both terminals; named content is as authored, so its
  # `mkIf` over `imports` is still refused there. RED (base): DIMP, DOPT, DIFN and DUIMP REFUSED.
  flake.tests.applied-class-values.test-the-discharge-reaches-every-applied-class-root-mkIf =
    let
      hs = {
        DIMP = [
          "dIfImp"
          "shared"
        ];
        DOPT = [
          "dIfOpt"
          "shared"
        ];
        DIFN = [
          "dIfFn"
          "shared"
        ];
        DUIMP = [
          "dUnnamedIfImp"
          "shared"
        ];
        DNIMP = [
          "dNamedIfImp"
          "shared"
        ];
        SIMP = [
          "sIfImp"
          "shared"
        ];
        SOPT = [
          "sIfOpt"
          "shared"
        ];
        SIFN = [
          "sIfFn"
          "shared"
        ];
      };
      at = term: lib.mapAttrs (_: ns: sorted (read term appliedOf "l" ns)) hs;
      v = {
        DIMP = [
          "nested"
          "shared"
        ];
        DOPT = [
          "opt"
          "shared"
        ];
        DIFN = [
          "ifn-P"
          "shared"
        ];
        DUIMP = [
          "shared"
          "unested"
        ];
        DNIMP = "REFUSED";
        SIMP = [
          "nested"
          "shared"
        ];
        SOPT = [
          "opt"
          "shared"
        ];
        SIFN = [
          "ifn-P"
          "shared"
        ];
      };
    in
    {
      expr = {
        gm = at gm;
        np = at np;
      };
      expected = {
        gm = v;
        np = v;
      };
    };

  # The published shape: a plain attrset gains `_file`; a lambda becomes a functor that keeps its formals; a root
  # `mkOverride` or `mkOrder` gives its content, labelled; a `mkMerge` in which nothing ranks and an authored `_file`
  # are as written; a class-root `mkIf false` is null.
  # RED a merge folded without a priority in it: `merge`; a property left at the root: `override`, `order`.
  flake.tests.applied-class-values.test-the-published-class-value-shape =
    let
      e = n: (instance n).entry.classOne;
    in
    {
      expr = tryValue {
        plain = builtins.attrNames (e "dWith");
        inline = builtins.attrNames (builtins.head (instance "dWith").entry.includes).classOne;
        fnIsFunction = builtins.isFunction (e "dFn");
        fnArgs = lib.functionArgs (e "dFn");
        override = e "dForce";
        order = e "dOrd";
        merge = (e "dMerge") == bodies.dMerge.classOne;
        authored = (e "dOwnFile") == bodies.dOwnFile.classOne;
        ifFalse = e "dIfF";
      };
      expected = {
        plain = [
          "_file"
          "l"
        ];
        inline = [
          "_file"
          "l"
        ];
        fnIsFunction = false;
        fnArgs = {
          pkgs = false;
        };
        override = own "own" // {
          _file = "${file}, via option dForce.classOne";
        };
        order = own "ord" // {
          _file = "${file}, via option dOrd.classOne";
        };
        merge = true;
        authored = true;
        ifFalse = null;
      };
    };

  # C7: identity reads none of it. An instance's id is its aspect and formals, for every member here,
  # whatever its class values. RED an id over the entry.
  flake.tests.applied-class-values.test-the-instance-id-reads-no-class-value = {
    expr = lib.all (
      n:
      (instance n).id == genIdentity.hashIdentity "aspect-instance" [ "aspect" "formals" ] (
        l:
        {
          aspect = aspectOf n;
          formals.host = entity "h1";
        }
        .${l}
      )
    ) (builtins.attrNames bodies);
    expected = true;
  };

  # C12 (gate K-1): a non-Boolean class-root condition refuses CATCHABLY, as gen-merge's `dischargeIn`
  # does (its text is asserted on the error plane, `applied-class-values`). RED a bare `if` on the
  # condition: a type error `tryEval` cannot catch, which aborts the cell.
  flake.tests.applied-class-values.test-a-non-Boolean-condition-refuses-catchably =
    let
      nb = g { classOne = M.mkIf "yes" (own "nb"); };
      as' =
        (mkSchemaEval {
          modules = [ { config.aspects.dNB = nb; } ];
        }).config.aspects;
    in
    {
      expr =
        tryValue
          (aspects.instanceOf cnf { } {
            aspect = aspectOf "dNB";
            context.host = "h1";
            sources.host = entity "h1";
          } as'.dNB).entry.classOne;
      expected = "REFUSED";
    };

  # C13 (gate K-3): named content in an applied body is left as authored, so its sighting joins its
  # static twin's class, with the class key declared to the mint. RED labelling named content (spec arm
  # Na, `ga-N.diff`): the element gains `_file`, and its sighting is a class of its own.
  flake.tests.applied-class-values.test-named-content-is-left-as-authored =
    let
      tmux = {
        name = "tmux";
        classOne.l = [ "tmux" ];
      };
      as' =
        (mkSchemaEval {
          modules = [
            {
              _file = file;
              config.aspects = {
                s.includes = [ tmux ];
                a = g { includes = [ tmux ]; };
              };
            }
          ];
        }).config.aspects;
      rel =
        aspects.instancesFor cnf as'
          {
            suppliers.${entity "x"}.host = "x";
            containment = { };
            cuts = { };
          }
          {
            x = {
              members = [
                "s"
                "a"
              ];
              sources.host = entity "x";
            };
          };
      iid = builtins.head rel.reaches.x.a;
      target = builtins.head (
        map (s: s.target or "<none>") (aspects.includeSitesOfInstance cnf as' rel iid)
      );
    in
    {
      expr = tryValue {
        asAuthored = builtins.head rel.vertices.${iid}.entry.includes == tmux;
        joinsStatic = target == builtins.head (aspects.graphFacts cnf as').includesOf.s;
      };
      expected = {
        asAuthored = true;
        joinsStatic = true;
      };
    };
}
