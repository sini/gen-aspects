# A guard chain is one guard, declared or returned (den-hoag-016hl, den-hoag-cg8kg, den-hoag-hjjm2's
# `mkIf` case; specs/016hl-cg8kg-nested-guard-normalize-v1.md §3a, the gating oracle). A guard whose
# WHOLE body is a guard or an `mkIf` used to come out of the outer firing UNFIRED: content readers found
# nothing (016hl), and `sitesOfInstances` read the unfired leaf's declaration members as the instance's
# sites, so includes arrived where the inner condition was false (cg8kg). A door returning a guard or an
# `mkIf` lost it the same way. Now the chain is walked where the body becomes known: at the declaration
# check (arm 1) into ONE flat n-ary `all`, outer test first, and at a door's return (arm 2), fired at the
# same firing. Each cell holds its refusal and its admitted control in one expression; the message each
# named refusal SAYS is pinned on the error plane (`ci/tests-error.nix`, `guard-chain`).
{
  aspects,
  mkSchemaEval,
  genMerge,
  genAlgebra,
  genIdentity,
  ...
}:
let
  G = genMerge;
  H = genIdentity;
  TA = genAlgebra.term H.hashIdentity;
  tm = TA.term;
  P = aspects.pred;
  g = aspects.guard;
  ok = x: (builtins.tryEval (builtins.deepSeq x true)).success;
  show =
    x:
    let
      r = builtins.tryEval (builtins.deepSeq x x);
    in
    if r.success then r.value else "REFUSED";
  A = P.eq [ "a" ] "on";
  B = P.eq [ "b" ] "on";
  C = P.eq [ "c" ] "on";
  ks = {
    nixos.category = "class";
    os.category = "class";
  };
  cnf.keySemantics = ks;
  V = aspects.mkGuardVocab cnf;
  evalWith =
    c: modules:
    (mkSchemaEval (
      c
      // {
        fixtureKeySemantics = { };
        inherit modules;
      }
    )).config.aspects;
  # y: a static aspect (an include SITE); p: a parametric one (an `instancesFor` walk EDGE)
  base = {
    y.nixos.l = [ "from-y" ];
    p = g P.always { nixos.l = [ "from-p" ]; };
  };
  place = defs: evalWith cnf [ { config.aspects = base // defs; } ];
  body = {
    includes = [
      "y"
      "p"
    ];
    nixos.l = [ "inner-nixos" ];
    os.l = [ "inner-os" ];
  };
  bi = n: { includes = [ n ]; };
  onoff = x: if x then "on" else "off";
  entity = n: H.hashIdentity "entity" [ "name" ] (_: n);
  strs =
    v:
    if builtins.isString v then
      [ v ]
    else if builtins.isList v then
      builtins.concatMap strs v
    else if builtins.isAttrs v then
      builtins.concatMap (k: if k == "_file" || k == "_type" then [ ] else strs v.${k}) (
        builtins.attrNames v
      )
    else
      [ ];
  # what a fired value delivers, read as a consumer reads aspect content
  read =
    v:
    if v == null then
      "null"
    else if !(builtins.isAttrs v) then
      "<${builtins.typeOf v}>"
    else if v == { } then
      "{}"
    else
      {
        guardRecord = v.__guard or false;
        mkType = v._type or "-";
        inc =
          if v ? includes then
            map (
              e:
              if builtins.isString e then
                e
              else if builtins.isAttrs e && (e.__guard or false) then
                "<guard>"
              else
                "<${builtins.typeOf e}>"
            ) v.includes
          else
            "-";
        nixos = if v ? nixos then strs v.nixos else "-";
        os = if v ? os then strs v.os else "-";
      };
  combos = [
    {
      n = "TT";
      a = true;
      b = true;
    }
    {
      n = "TF";
      a = true;
      b = false;
    }
    {
      n = "FT";
      a = false;
      b = true;
    }
    {
      n = "FF";
      a = false;
      b = false;
    }
  ];
  ctxOf = c: {
    a = onoff c.a;
    b = onoff c.b;
  };
  table =
    f:
    builtins.listToAttrs (
      map (c: {
        name = c.n;
        value = f c;
      }) combos
    );
  combos3 =
    builtins.concatMap
      (
        a:
        builtins.concatMap
          (
            b:
            map (c: { inherit a b c; }) [
              true
              false
            ]
          )
          [
            true
            false
          ]
      )
      [
        true
        false
      ];
  nm3 = x: (if x.a then "T" else "F") + (if x.b then "T" else "F") + (if x.c then "T" else "F");
  ctx3 = x: {
    a = onoff x.a;
    b = onoff x.b;
    c = onoff x.c;
  };
  disagree =
    l: r: xs:
    builtins.filter (x: l x != r x) xs;

  # The GRAPH reader: `instancesFor` at one node scope, then the vertex's entry and
  # `includeSitesOfInstance` (the reader cg8kg's escape went through).
  graphAt =
    as: k: ctx: srcs:
    let
      src = entity "s";
      rel =
        aspects.instancesFor cnf as
          {
            suppliers.${src} = ctx;
            containment = { };
            cuts = { };
          }
          {
            node = {
              members = [ k ];
              sources = builtins.listToAttrs (
                map (n: {
                  name = n;
                  value = src;
                }) srcs
              );
            };
          };
      iids = rel.reaches.node.${k} or [ ];
      nid = (aspects.graphFacts cnf as).nodeIdOf;
      tgt =
        s:
        if (s.target or null) == nid.y then
          "y"
        else if (s.target or null) == nid.p then
          "p"
        else
          "${s.kind}:${s.target or "-"}";
    in
    show {
      vertices = builtins.length iids;
      per = map (iid: {
        entry = read rel.vertices.${iid}.entry;
        sites = map tgt (aspects.includeSitesOfInstance cnf as rel iid);
      }) iids;
    };
  fireCell =
    as: k: c:
    show (read (V.applyGuard (ctxOf c) as.${k}));
  graphCell =
    as: k: c:
    graphAt as k (ctxOf c) [
      "a"
      "b"
    ];

  # ── row 1: cg8kg acceptance, single definition and carrier (one unconditional sibling) ──
  single = place {
    nest = g A (g B body);
    flat = g (P.all [
      A
      B
    ]) body;
    rel = g A (G.mkIf true body);
    relFlat = g A body;
  };
  carrier = evalWith cnf [
    {
      _file = "/c/aspects.nix";
      config.aspects = base // {
        nest = g A (g B body);
        flat = g (P.all [
          A
          B
        ]) body;
      };
    }
    {
      _file = "/c/sib.nix";
      config.aspects = {
        nest.os.l = [ "sib" ];
        flat.os.l = [ "sib" ];
      };
    }
  ];
  matrix =
    l: r: regs:
    builtins.concatMap (
      as:
      builtins.concatMap (
        c:
        (if fireCell as l c != fireCell as r c then [ "fire-${c.n}" ] else [ ])
        ++ (if graphCell as l c != graphCell as r c then [ "graph-${c.n}" ] else [ ])
      ) combos
    ) regs;

  # ── rows 3 / 3′: three deep, and an `mkIf true` link inside a chain ──
  reg3 = place {
    nest3 = g A (g B (g C body));
    flat3 = g (P.all [
      A
      B
      C
    ]) body;
    mix = g A (G.mkIf true (g B body));
    mixFlat = g (P.all [
      A
      B
    ]) body;
  };
  graph3 =
    k: x:
    graphAt reg3 k (ctx3 x) [
      "a"
      "b"
      "c"
    ];

  # ── row 4: laziness: B's coordinate throws; A false never reads it, A true does ──
  ctxBthrows = a: {
    a = onoff a;
    b = throw "B-FORCED";
  };
  lzReg = place {
    nest = g A (g B body);
    flat = g (P.all [
      A
      B
    ]) body;
  };

  # ── row 4m / 4t: a membership answer and a self-list body, nested; a false guard over a throw ──
  memReg = evalWith cnf [
    (
      { config, ... }:
      {
        config.aspects = base // {
          lst.includes = [
            "y"
            "selfn"
          ];
          memN = g A (g B (if config.aspects ? y then body else { nixos.l = [ "NO" ]; }));
          selfn = g A (
            g B (if builtins.elem "selfn" config.aspects.lst.includes then body else { nixos.l = [ "NO" ]; })
          );
          falseThrow = g A (throw "X-FORCED");
          falseNestThrow = g A (g B (throw "X-FORCED"));
        };
      }
    )
  ];

  # ── row 5: identity ──
  idReg = place {
    nest = g A (g B (bi "x"));
    flat = g (P.all [
      A
      B
    ]) (bi "x");
    flat2 = g (P.all [
      A
      B
    ]) (bi "z");
    nest3 = g A (g B (g C (bi "x")));
    flat3 = g (P.all [
      A
      B
      C
    ]) (bi "x");
    flat3L = g (P.all [
      (P.all [
        A
        B
      ])
      C
    ]) (bi "x");
    rel = g A (G.mkIf true (bi "x"));
    relFlat = g A (bi "x");
    plainA = g A (bi "x");
    plainAB = g (P.all [
      A
      B
    ]) (bi "x");
    # a nest BELOW the whole body stays a nested guard: not a chain at the root
    inner = g A { includes = [ (g B (bi "x")) ]; };
    innerChain = g A { includes = [ (g B (g C (bi "x"))) ]; };
    innerIf = g A { includes = [ (g B (G.mkIf true (bi "x"))) ]; };
    # a CHECKED (placed) inner serving plain data, as the whole body
    chkNest = g A (place { i = g B (bi "x"); }).i;
  };
  key = n: show (aspects.guardKey idReg.${n});

  # ── P1: the key is a chain normal form, not a congruence ──
  pb = {
    includes = [ "y" ];
    nixos.l = [ "X" ];
  };
  nfReg = place {
    N = g A (g B pb);
    F = g (P.all [
      A
      B
    ]) pb;
  };
  nfReg2 = place {
    CN = g C nfReg.N;
    CF = g C nfReg.F;
    flat3 = g (P.all [
      C
      A
      B
    ]) pb;
    flat3L = g (P.all [
      C
      (P.all [
        A
        B
      ])
    ]) pb;
  };

  # ── row 6: the depth budget ──
  chain = n: builtins.foldl' (b: _: g P.always b) "leaf" (builtins.genList (x: x) n);
  chainReg = place {
    c248 = chain 248;
    c256 = chain 256;
    c257 = chain 257;
    c260 = chain 260;
  };
  selfLoopGuard = g P.always selfLoopGuard;

  # ── rows 9 / 10: 016hl's module-facet cells and hjjm2's `bodyIf` / `bodyMerge`, against T4 ──
  t = G.types;
  opt = G.mkOption {
    type = t.listOf t.str;
    default = [ ];
  };
  fSmod = {
    options.fS.a = opt;
    options.fS.b = opt;
  };
  dmMod = {
    options.fDM = G.mkOption {
      type = t.deferredModule;
      default = { };
    };
  };
  ksF = {
    classOne.category = "class";
    chL = {
      category = "channel";
      option = opt;
    };
    fS = {
      category = "facet";
      module = fSmod;
    };
    fDM = {
      category = "facet";
      module = dmMod;
    };
  };
  aspEval = modules: evalWith { keySemantics = ksF; } modules;
  vM = aspects.mkGuardVocab { keySemantics = ksF; };
  mod = i: b: {
    _file = "m${toString i}.nix";
    config.aspects.dup = b;
  };
  imap0 = f: l: builtins.genList (i: f i (builtins.elemAt l i)) (builtins.length l);
  wrapNest =
    nest: i: b:
    if builtins.elem i nest then vM.vocab.always b else b;
  carrierOf =
    nest: bodies:
    vM.applyGuard {
      thimble.name = "cortex";
    } (aspEval (imap0 (i: b: mod i (vM.vocab.always (wrapNest nest i b))) bodies)).dup;
  plainOf = bodies: (aspEval (imap0 mod bodies)).dup;
  dmRead =
    v:
    (G.evalModuleTree { } [
      v
      { options.extra = opt; }
    ]).config.extra;
  consumeS =
    v:
    (G.evalModuleTree { } [
      fSmod
      v
    ]).config.fS;
  consumeDM =
    v:
    (G.evalModuleTree { } [
      dmMod
      v
    ]).config.fDM;
  consumeL =
    v:
    (G.evalModuleTree { } [
      { options.x = opt; }
      {
        _file = "consumer.nix";
        config.x = v;
      }
    ]).config.x;
  dataB = [
    { fDM.config.extra = [ "a" ]; }
    { fDM.config.extra = [ "b" ]; }
    { fDM.config.extra = [ "c" ]; }
  ];
  fsB = [
    { fS.a = [ "x" ]; }
    { fS.a = [ "y" ]; }
    { fS.a = [ "z" ]; }
  ];
  ifB = [
    (G.mkIf true { chL = [ "a" ]; })
    { chL = [ "a" ]; }
  ];
  mergeB = [
    (G.mkMerge [
      { chL = [ "a" ]; }
      { chL = [ "c" ]; }
    ])
    { chL = [ "b" ]; }
  ];

  # ── row 11 / 11r: a CHECKED (placed) guard as the whole body ──
  chkReg = place { outer = g A (place { inn = g B body; }).inn; };
  unservedInner =
    (place {
      u = g B {
        includes = [ (g P.always (bi "q")) ];
        nixos.l = [ "un" ];
      };
    }).u;

  # ── arm 2: a stub framework door over registered closures (as `first-order-guards.nix`). Its
  # closures take `host`, `a` and `b`, the coordinates their returned conditions read. ──
  rid =
    site:
    (TA.refId {
      declared = {
        inherit site;
        reads = [
          "host"
          "a"
          "b"
        ];
      };
    }).right;
  x = {
    nixos.l = [ "X" ];
  };
  dbody = {
    includes = [ "y" ];
    nixos.l = [ "IN" ];
  };
  wrapT = G.mkIf true { includes = [ "y" ]; };
  wrapM = G.mkMerge [ { includes = [ "y" ]; } ];
  wrapO = G.mkForce { includes = [ "y" ]; };
  wrapB = G.mkBefore [ "y" ];
  fns = {
    fnPlain = ctx: dbody;
    fnIf = ctx: G.mkIf (ctx.a == "on" && ctx.b == "on") dbody;
    fnGuard =
      ctx:
      g (P.all [
        A
        B
      ]) dbody;
    fnNest = ctx: g A (g B dbody);
    fnIfGuard = ctx: G.mkIf (ctx.a == "on") (g B dbody);
    fnIfFalseThrow = ctx: G.mkIf false (throw "X-FORCED");
    fnGuardThrowBody = ctx: g B (throw "X-FORCED");
    fnUnserved = ctx: unservedInner;
    fnWrapped = ctx: { includes = [ wrapT ]; };
    fnWmerge = ctx: { includes = [ wrapM ]; };
    fnWforce = ctx: { includes = [ wrapO ]; };
    fnWorder = ctx: { includes = [ wrapB ]; };
    fnPlainEl = ctx: { includes = [ { includes = [ "y" ]; } ]; };
    fnOther = ctx: { includes = [ "y" ]; };
    fnToOther = ctx: node "fnOther";
    # a CYCLIC door: its output is its own door node
    fnSelf = ctx: node "fnSelf";
    fnMerge = ctx: G.mkMerge [ dbody ];
  };
  door =
    {
      id,
      context,
      sources,
      captured,
    }:
    {
      right = {
        output = fns.${(builtins.fromJSON id).declared.site} context;
        scope = { };
      };
    };
  dcnf = cnf // {
    ref = door;
  };
  DV = aspects.mkGuardVocab dcnf;
  node = name: g (P.has "host") (tm.ref (rid name));
  src = entity "s";
  dctx = c: {
    host = "h";
    a = onoff c.a;
    b = onoff c.b;
  };
  dsrcs = {
    host = src;
    a = src;
    b = src;
  };
  fireDoor =
    c: v:
    DV.applyGuardWith {
      context = dctx c;
      sources = dsrcs;
      scope = { };
    } v;
  doorTable = name: table (c: show (read (fireDoor c (node name))));
  dplace = defs: evalWith dcnf [ { config.aspects = base // defs; } ];

  # ── row 16: wrapped include elements ──
  wReg = dplace {
    q.nixos.l = [ "from-q" ];
    # a PLAIN aspect's list: the aspect type merges each element (control)
    plainW.includes = [
      wrapT
      (G.mkIf false { includes = [ "q" ]; })
    ];
    guardW = g A { includes = [ wrapT ]; };
    guardPlainEl = g A { includes = [ { includes = [ "y" ]; } ]; };
    doorW = node "fnWrapped";
    doorWmerge = node "fnWmerge";
    doorWforce = node "fnWforce";
    doorWorder = node "fnWorder";
    guardWmerge = g A { includes = [ wrapM ]; };
    guardWforce = g A { includes = [ wrapO ]; };
    guardWorder = g A { includes = [ wrapB ]; };
    doorPlainEl = node "fnPlainEl";
  };
  wF = aspects.graphFacts dcnf wReg;
  wName =
    id:
    let
      m = builtins.filter (n: wF.nodeIdOf.${n} == id) [
        "y"
        "q"
      ];
    in
    if m == [ ] then null else builtins.head m;
  reachStatic =
    d: id:
    if d == 0 then
      [ ]
    else
      builtins.concatMap (
        s:
        let
          tg = s.target or null;
          n = if tg == null then null else wName tg;
        in
        (if n != null then [ n ] else [ "${s.kind}" ])
        ++ (if tg != null && wF.includeSitesOf ? ${tg} then reachStatic (d - 1) tg else [ ])
      ) (wF.includeSitesOf.${id} or [ ]);
  wSites =
    k:
    let
      ctx = {
        host = "h";
        a = "on";
        b = "on";
      };
      rel =
        aspects.instancesFor dcnf wReg
          {
            suppliers.${src} = ctx;
            containment = { };
            cuts = { };
          }
          {
            node = {
              members = [ k ];
              sources = dsrcs;
            };
          };
      site =
        s:
        let
          tg = s.target or null;
          n = if tg == null then null else wName tg;
        in
        if n != null then n else s.kind;
    in
    show (
      map (iid: map site (aspects.includeSitesOfInstance dcnf wReg rel iid)) (
        builtins.attrNames rel.vertices
      )
    );

  cells = {
    # Row 1: a nest and its flat `all [A B]` agree on every cell: A×B × {single, carrier} × {fire,
    # graph}. The flat form's delivery is pinned beside it, so agreement is not two refusals agreeing.
    test-nest-equals-flat = {
      expr = {
        disagree = matrix "nest" "flat" [
          single
          carrier
        ];
        flatTT = fireCell single "flat" {
          a = true;
          b = true;
        };
        nestTT = fireCell single "nest" {
          a = true;
          b = true;
        };
        nestTF = fireCell single "nest" {
          a = true;
          b = false;
        };
        nestCarrierTT = fireCell carrier "nest" {
          a = true;
          b = true;
        };
        nestGraphTF = graphCell single "nest" {
          a = true;
          b = false;
        };
      };
      expected = {
        disagree = [ ];
        flatTT = {
          guardRecord = false;
          mkType = "-";
          inc = [
            "y"
            "p"
          ];
          nixos = [ "inner-nixos" ];
          os = [ "inner-os" ];
        };
        nestTT = {
          guardRecord = false;
          mkType = "-";
          inc = [
            "y"
            "p"
          ];
          nixos = [ "inner-nixos" ];
          os = [ "inner-os" ];
        };
        nestTF = "null";
        nestCarrierTT = {
          guardRecord = false;
          mkType = "-";
          inc = [
            "y"
            "p"
          ];
          nixos = [ "inner-nixos" ];
          os = [
            "inner-os"
            "sib"
          ];
        };
        nestGraphTF = {
          vertices = 0;
          per = [ ];
        };
      };
    };
    # Row 2: `guard A (mkIf true b)` is `guard A b`, fire and graph, 4 combinations.
    test-mkif-true-body-equals-body = {
      expr = {
        disagree = matrix "rel" "relFlat" [ single ];
        relTT = fireCell single "rel" {
          a = true;
          b = true;
        };
      };
      expected = {
        disagree = [ ];
        relTT = {
          guardRecord = false;
          mkType = "-";
          inc = [
            "y"
            "p"
          ];
          nixos = [ "inner-nixos" ];
          os = [ "inner-os" ];
        };
      };
    };
    # Rows 3 and 3′: a 3-deep chain is `all [A B C]`, and `guard A (mkIf true (guard B b))` is
    # `all [A B]`, over the 8 combinations, fire and graph.
    test-three-deep-and-mixed-equal-flat = {
      expr = {
        deep =
          disagree
            (x: [
              (show (read (V.applyGuard (ctx3 x) reg3.nest3)))
              (graph3 "nest3" x)
            ])
            (x: [
              (show (read (V.applyGuard (ctx3 x) reg3.flat3)))
              (graph3 "flat3" x)
            ])
            combos3 == [ ];
        mixed =
          disagree (x: show (read (V.applyGuard (ctx3 x) reg3.mix))) (
            x: show (read (V.applyGuard (ctx3 x) reg3.mixFlat))
          ) combos3 == [ ];
        nest3TTT = (show (read (V.applyGuard (ctx3 (builtins.head combos3)) reg3.nest3))).inc or "none";
        nest3TTF = show (read (V.applyGuard (ctx3 (builtins.elemAt combos3 1)) reg3.nest3));
      };
      expected = {
        deep = true;
        mixed = true;
        nest3TTT = [
          "y"
          "p"
        ];
        nest3TTF = "null";
      };
    };
    # Row 4: the outer test is read first. B's coordinate throws: A false never reads it (`null`), A
    # true does (refused). The flat form reads alike, and so does the graph reader at A false.
    test-outer-test-read-first = {
      expr = {
        nestA0 = show (read (V.applyGuard (ctxBthrows false) lzReg.nest));
        flatA0 = show (read (V.applyGuard (ctxBthrows false) lzReg.flat));
        nestA1 = show (read (V.applyGuard (ctxBthrows true) lzReg.nest));
        flatA1 = show (read (V.applyGuard (ctxBthrows true) lzReg.flat));
        graphA0 =
          graphAt lzReg "nest" (ctxBthrows false) [
            "a"
            "b"
          ] == graphAt lzReg "flat" (ctxBthrows false) [
            "a"
            "b"
          ];
      };
      expected = {
        nestA0 = "null";
        flatA0 = "null";
        nestA1 = "REFUSED";
        flatA1 = "REFUSED";
        graphA0 = true;
      };
    };
    # Rows 4m and 4t: a nested body reading a membership answer, or the list that includes it, delivers
    # at TT and is `null` at FF; a guard over a throwing body is refused, flat and nested.
    test-nested-bodies-reading-the-tree = {
      expr = {
        memNTT = (show (read (V.applyGuard (ctxOf (builtins.head combos)) memReg.memN))).nixos or "none";
        memNFF = show (read (V.applyGuard (ctxOf (builtins.elemAt combos 3)) memReg.memN));
        selfnTT = (show (read (V.applyGuard (ctxOf (builtins.head combos)) memReg.selfn))).nixos or "none";
        selfnFF = show (read (V.applyGuard (ctxOf (builtins.elemAt combos 3)) memReg.selfn));
        falseThrow = show (read (V.applyGuard (ctxOf (builtins.elemAt combos 3)) memReg.falseThrow));
        falseNestThrow = show (
          read (V.applyGuard (ctxOf (builtins.elemAt combos 3)) memReg.falseNestThrow)
        );
      };
      expected = {
        memNTT = [ "inner-nixos" ];
        memNFF = "null";
        selfnTT = [ "inner-nixos" ];
        selfnFF = "null";
        falseThrow = "REFUSED";
        falseNestThrow = "REFUSED";
      };
    };
    # Row 5: the key of a chain is the key of its flat form: one flat n-ary `all`, never left-nested;
    # an `mkIf true` link adds nothing; a placed inner serving plain data folds as an inline one. The
    # control: two flat guards over different bodies keep different keys.
    test-chain-key-is-the-flat-key = {
      expr = {
        nestEqFlat = key "nest" == key "flat";
        nest3EqFlat3 = key "nest3" == key "flat3";
        nest3EqFlat3L = key "nest3" == key "flat3L";
        relEqRelFlat = key "rel" == key "relFlat";
        chkNestEqFlat = key "chkNest" == key "flat";
        controlFlatEqFlat2 = key "flat" == key "flat2";
      };
      expected = {
        nestEqFlat = true;
        nest3EqFlat3 = true;
        nest3EqFlat3L = false;
        relEqRelFlat = true;
        chkNestEqFlat = true;
        controlFlatEqFlat2 = false;
      };
    };
    # Row 5x: a guard with no chain keeps the key it had before chains were walked (the literal keys
    # below are the base library's); a chain below the root moves, onto the shape its own root walk
    # gives, so an `mkIf true` link inside a nested guard keys as the nested guard without it.
    test-keys-without-a-chain-unchanged = {
      expr = {
        plainA = key "plainA";
        plainAB = key "plainAB";
        innerIfEqInner = key "innerIf" == key "inner";
        innerChainNeInner = key "innerChain" != key "inner";
      };
      expected = {
        plainA = "guard:eadd2c2d1331682542013c8d997c0fc80b6f45e5988eec74470dc880f1a0b134";
        plainAB = "guard:47aca42b921e5191d86fa91eb03d3396042626535ef6afeeb42d5feb67091d79";
        innerIfEqInner = true;
        innerChainNeInner = true;
      };
    };
    # P1: the key is a NORMAL FORM for guard chains, not an identity of meaning. key(N) = key(F), but
    # the walk rewrites only the root, so under another guard C they keep their written shapes:
    # key(guard C N) ≠ key(guard C F), each equal to its own flat form. Both deliver alike.
    test-chain-key-is-a-normal-form-not-a-congruence = {
      expr = {
        NeqF = show (aspects.guardKey nfReg.N) == show (aspects.guardKey nfReg.F);
        CNeqCF = show (aspects.guardKey nfReg2.CN) == show (aspects.guardKey nfReg2.CF);
        CNeqFlat3 = show (aspects.guardKey nfReg2.CN) == show (aspects.guardKey nfReg2.flat3);
        CFeqFlat3L = show (aspects.guardKey nfReg2.CF) == show (aspects.guardKey nfReg2.flat3L);
        deliveredAlike =
          map
            (
              c:
              show (
                read (
                  V.applyGuard {
                    a = "on";
                    b = c;
                    c = "on";
                  } nfReg2.CN
                )
              ) == show (
                read (
                  V.applyGuard {
                    a = "on";
                    b = c;
                    c = "on";
                  } nfReg2.CF
                )
              )
            )
            [
              "on"
              "off"
            ];
      };
      expected = {
        NeqF = true;
        CNeqCF = false;
        CNeqFlat3 = true;
        CFeqFlat3L = true;
        deliveredAlike = [
          true
          true
        ];
      };
    };
    # Row 5l: two guards in one list, a nest and a flat with equal content, stay two (element identity
    # is positional), as two flat ones do.
    test-nest-and-flat-in-one-list-stay-two =
      let
        lReg = place {
          two.includes = [
            (g A (g B x))
            (g (P.all [
              A
              B
            ]) x)
          ];
          twoFlat.includes = [
            (g (P.all [
              A
              B
            ]) x)
            (g (P.all [
              A
              B
            ]) x)
          ];
        };
        count =
          k:
          let
            rel =
              aspects.instancesFor cnf lReg
                {
                  suppliers.${src} = {
                    a = "on";
                    b = "on";
                  };
                  containment = { };
                  cuts = { };
                }
                {
                  node = {
                    members = [ k ];
                    sources = {
                      a = src;
                      b = src;
                    };
                  };
                };
            F = aspects.graphFacts cnf lReg;
          in
          show {
            declSites = builtins.length F.includeSitesOf.${F.nodeIdOf.${k}};
            vertices = builtins.length (builtins.attrNames rel.vertices);
            deliveries = builtins.concatMap (
              i:
              let
                d = (read rel.vertices.${i}.entry).nixos or [ ];
              in
              if builtins.isList d then d else [ "<${builtins.toJSON d}>" ]
            ) (builtins.attrNames rel.vertices);
          };
      in
      {
        expr = {
          two = count "two";
          twoFlat = count "twoFlat";
        };
        expected = {
          two = {
            declSites = 2;
            vertices = 2;
            deliveries = [
              "X"
              "X"
            ];
          };
          twoFlat = {
            declSites = 2;
            vertices = 2;
            deliveries = [
              "X"
              "X"
            ];
          };
        };
      };
    # Row 6: each link spends one level of the one budget. A 248-chain fires to its leaf in ONE firing;
    # 256 and 257 key; 260 is refused; a guard whose body is itself is refused, catchably.
    test-chain-spends-the-depth-budget = {
      expr = {
        fire248once = show (V.applyGuard { } chainReg.c248);
        k256 = ok (aspects.guardKey chainReg.c256);
        k257 = ok (aspects.guardKey chainReg.c257);
        k260 = ok (aspects.guardKey chainReg.c260);
        selfLoop = ok (aspects.guardKey (place { s = selfLoopGuard; }).s);
      };
      expected = {
        fire248once = "leaf";
        k256 = true;
        k257 = true;
        k260 = false;
        selfLoop = false;
      };
    };
    # Row 7: an `mkIf` link by its Boolean: `false` delivers `null` (the guard's condition is false),
    # `true` twice delivers the content, and a condition that is not a Boolean is refused by name.
    test-mkif-link-by-its-boolean = {
      expr = {
        falseTT = show (read (V.applyGuard (ctxOf (builtins.head combos)) (g A (G.mkIf false body))));
        ifIf =
          (show (read (V.applyGuard (ctxOf (builtins.head combos)) (g A (G.mkIf true (G.mkIf true body))))))
          .nixos or "none";
        nonBool = show (read (V.applyGuard (ctxOf (builtins.head combos)) (g A (G.mkIf "s" body))));
      };
      expected = {
        falseTT = "null";
        ifIf = [ "inner-nixos" ];
        nonBool = "REFUSED";
      };
    };
    # Row 8: a body reading a coordinate covered by the OUTER test only passes the safety clause, as
    # the flat form does (main refused it as an unsafe read).
    test-outer-test-covers-the-body =
      let
        body8 = {
          v = tm.readCtx "x" [ ];
        };
      in
      {
        expr = {
          nest = show (
            V.applyGuard {
              x = "X";
              b = "on";
            } (g (P.has "x") (g B body8))
          );
          flat = show (
            V.applyGuard
              {
                x = "X";
                b = "on";
              }
              (
                g (P.all [
                  (P.has "x")
                  B
                ]) body8
              )
          );
        };
        expected = {
          nest.v = "X";
          flat.v = "X";
        };
      };
    # Row 9: 016hl's module-facet cells against T4, the aspect type's own evaluation of the same bodies.
    test-nested-carrier-fragment-delivers-as-t4 = {
      expr = {
        nestData = show (dmRead (consumeDM (carrierOf [ 1 ] dataB).fDM));
        nestDataT4 = show (dmRead (plainOf dataB).fDM);
        nestFS = show (consumeS (carrierOf [ 1 ] fsB).fS).a;
        nestFSctl = show (consumeS (carrierOf [ ] fsB).fS).a;
        nestCarrierOne = show (
          consumeS (
            (vM.applyGuard { }
              (aspEval [ (mod 0 (vM.vocab.always (vM.vocab.always { fS.a = [ "y" ]; }))) ]).dup
            ).fS
          )
        );
      };
      expected = {
        nestData = [
          "c"
          "b"
          "a"
        ];
        nestDataT4 = [
          "c"
          "b"
          "a"
        ];
        nestFS = (plainOf fsB).fS.a;
        nestFSctl = (plainOf fsB).fS.a;
        nestCarrierOne = (plainOf [ { fS.a = [ "y" ]; } ]).fS;
      };
    };
    # Row 10: hjjm2's `bodyIf` delivers as T4. `bodyMerge` is hjjm2's open half: a fragment whose whole
    # body is `mkMerge` is refused by name (`whole-body-wrapper`) until it is served, never lost.
    test-carrier-mkif-fragment-as-t4 = {
      expr = {
        bodyIf = show (consumeL (carrierOf [ ] ifB).chL);
        bodyIfT4 = show (plainOf ifB).chL;
        bodyMerge = show (consumeL (carrierOf [ ] mergeB).chL);
        bodyMergeT4 = show (plainOf mergeB).chL;
      };
      expected = {
        bodyIf = [
          "a"
          "a"
        ];
        bodyIfT4 = [
          "a"
          "a"
        ];
        bodyMerge = "REFUSED";
        bodyMergeT4 = [
          "c"
          "a"
          "b"
        ];
      };
    };
    # Row 11: a placed inner serving plain data, as the whole body: content at TT, `null` elsewhere.
    test-placed-inner-serving-data-folds = {
      expr = {
        TT = (show (read (V.applyGuard (ctxOf (builtins.head combos)) chkReg.outer))).nixos or "none";
        TF = show (read (V.applyGuard (ctxOf (builtins.elemAt combos 1)) chkReg.outer));
        FT = show (read (V.applyGuard (ctxOf (builtins.elemAt combos 2)) chkReg.outer));
      };
      expected = {
        TT = [ "inner-nixos" ];
        TF = "null";
        FT = "null";
      };
    };
    # Row 11r (OQ1, refused by name): a placed inner whose body holds a nested guard, as the whole body,
    # is refused at firing and at the key (`nested-checked-body`); the same guard written flat is the
    # control. Row 11d: returned by a door, the same inner is fired there and served.
    test-placed-inner-with-terms-refused-or-door-served = {
      expr = {
        arm1TT = show (read (V.applyGuard (ctxOf (builtins.head combos)) (g A unservedInner)));
        arm1key = show (aspects.guardKey (place { o = g A unservedInner; }).o);
        flatCtlTT =
          (show (
            read (
              V.applyGuard (ctxOf (builtins.head combos)) (
                g
                  (P.all [
                    A
                    B
                  ])
                  {
                    includes = [ (g P.always (bi "q")) ];
                    nixos.l = [ "un" ];
                  }
              )
            )
          )).nixos or "none";
        arm2TT = (show (read (fireDoor (builtins.head combos) (node "fnUnserved")))).nixos or "none";
        arm2TF = show (read (fireDoor (builtins.elemAt combos 1) (node "fnUnserved")));
      };
      expected = {
        arm1TT = "REFUSED";
        arm1key = "REFUSED";
        flatCtlTT = [ "un" ];
        arm2TT = [ "un" ];
        arm2TF = "{}";
      };
    };
    # C2 (ruled arm ii): a placed DOOR NODE as a guard's whole body folds as the inline one does, so
    # `guard A <placed door node>` keeps main's answers: the door's output at A on, `null` at A off,
    # and the same output through `instanceOf`, the firing that carries sources.
    test-placed-door-node-as-whole-body =
      let
        dn = (dplace { d = node "fnOther"; }).d;
        reg = dplace { oC = g A dn; };
        at = a: {
          context = {
            host = "h";
            inherit a;
            b = "on";
          };
          sources = {
            host = src;
            a = src;
            b = src;
          };
          scope = { };
        };
        inc = v: if v == null then "null" else v.includes or "none";
      in
      {
        expr = {
          aOn = show (inc (DV.applyGuardWith (at "on") reg.oC));
          aOff = show (inc (DV.applyGuardWith (at "off") reg.oC));
          instanceOf = show (
            inc
              (aspects.instanceOf dcnf { } {
                aspect = "x";
                inherit (at "on") context sources;
              } reg.oC).entry
          );
          # main's two-step route (P-4: the outer's firing carries the node, `instanceOf` fires it later)
          # has nothing left to carry: the A-on firing already delivered the door's output, which is
          # content, not a guard record or carrier, so `instanceOf` refuses it
          laterOverFired = show (
            inc
              (aspects.instanceOf dcnf { } {
                aspect = "x";
                inherit (at "on") context sources;
              } (DV.applyGuardWith (at "on") reg.oC)).entry
          );
        };
        expected = {
          aOn = [ "y" ];
          aOff = "null";
          instanceOf = [ "y" ];
          laterOverFired = "REFUSED";
        };
      };
    # Row 12: two definitions of a 2- and a 3-level chain fold as the flat pair does.
    test-double-definitions-fold-as-flat =
      let
        dbl =
          d1: d2:
          (evalWith cnf [
            {
              _file = "/d1.nix";
              config.aspects = base // {
                d = d1;
              };
            }
            {
              _file = "/d2.nix";
              config.aspects.d = d2;
            }
          ]).d;
        b1 = {
          nixos.l = [ "d1" ];
        };
        b2 = {
          nixos.l = [ "d2" ];
          includes = [ "y" ];
        };
        c3 = c: ctxOf c // { c = "on"; };
        f = ctx: v: table (c: show (read (V.applyGuard (ctx c) v)));
      in
      {
        expr = {
          two =
            f ctxOf (dbl (g A (g B b1)) (g A (g B b2))) == f ctxOf (
              dbl
                (g (P.all [
                  A
                  B
                ]) b1)
                (
                  g (P.all [
                    A
                    B
                  ]) b2
                )
            );
          three =
            f c3 (dbl (g A (g B (g C b1))) (g A (g B (g C b2)))) == f c3 (
              dbl
                (g (P.all [
                  A
                  B
                  C
                ]) b1)
                (
                  g (P.all [
                    A
                    B
                    C
                  ]) b2
                )
            );
          twoTT = (f ctxOf (dbl (g A (g B b1)) (g A (g B b2)))).TT.nixos or "none";
        };
        expected = {
          two = true;
          three = true;
          twoTT = [
            "d1"
            "d2"
          ];
        };
      };
    # Rows 13 and 13o: a misspelt coordinate in B. Under a declared set it is refused at the
    # declaration, nest and flat alike; under the open world it is the absent read (R), `null`, as flat.
    test-misspelt-inner-coordinate =
      let
        Bbad = P.eq [ "bb" ] "on";
        decl = cnf // {
          nodeKinds = {
            a = true;
            b = true;
          };
        };
        row =
          c:
          let
            VV = aspects.mkGuardVocab c;
          in
          {
            nestAoff = show (read (VV.applyGuard (ctxOf (builtins.elemAt combos 2)) (g A (g Bbad body))));
            flatAoff = show (
              read (
                VV.applyGuard (ctxOf (builtins.elemAt combos 2)) (
                  g (P.all [
                    A
                    Bbad
                  ]) body
                )
              )
            );
            nestAon = show (read (VV.applyGuard (ctxOf (builtins.head combos)) (g A (g Bbad body))));
            flatAon = show (
              read (
                VV.applyGuard (ctxOf (builtins.head combos)) (
                  g (P.all [
                    A
                    Bbad
                  ]) body
                )
              )
            );
            placedKey = ok (aspects.guardKey (evalWith c [ { config.aspects.k = g A (g Bbad body); } ]).k);
          };
      in
      {
        expr = {
          open = row cnf;
          declared = row decl;
        };
        expected = {
          open = {
            nestAoff = "null";
            flatAoff = "null";
            nestAon = "null";
            flatAon = "null";
            placedKey = true;
          };
          declared = {
            nestAoff = "REFUSED";
            flatAoff = "REFUSED";
            nestAon = "REFUSED";
            flatAon = "REFUSED";
            placedKey = false;
          };
        };
      };
    # Rows 14, 14p, 14l, 14g: a door's return is its node's body. `mkIf (A∧B) b`, `guard (all [A B]) b`,
    # `guard A (guard B b)` and `mkIf A (guard B b)` deliver at TT and `{ }` elsewhere (the node has
    # fired); a plain return is content ×4; content behind a false `mkIf` is never opened; a returned
    # guard over a throwing body is refused, as the same guard written directly is.
    test-door-return-chain = {
      expr = {
        fnIf = doorTable "fnIf";
        fnGuard = doorTable "fnGuard";
        fnNest = doorTable "fnNest";
        fnIfGuard = doorTable "fnIfGuard";
        fnPlain = builtins.attrValues (builtins.mapAttrs (_: v: v.nixos or "none") (doorTable "fnPlain"));
        fnIfFalseThrow = doorTable "fnIfFalseThrow";
        fnGuardThrowBody = doorTable "fnGuardThrowBody";
        directThrowBodyBoff = show (
          read (V.applyGuard (ctxOf (builtins.elemAt combos 1)) (g B (throw "X-FORCED")))
        );
      };
      expected =
        let
          served = {
            guardRecord = false;
            mkType = "-";
            inc = [ "y" ];
            nixos = [ "IN" ];
            os = "-";
          };
          chain = {
            TT = served;
            TF = "{}";
            FT = "{}";
            FF = "{}";
          };
          all = v: {
            TT = v;
            TF = v;
            FT = v;
            FF = v;
          };
        in
        {
          fnIf = chain;
          fnGuard = chain;
          fnNest = chain;
          fnIfGuard = chain;
          fnPlain = [
            [ "IN" ]
            [ "IN" ]
            [ "IN" ]
            [ "IN" ]
          ];
          fnIfFalseThrow = all "{}";
          fnGuardThrowBody = all "REFUSED";
          directThrowBodyBoff = "REFUSED";
        };
    };
    # C1: the door walk and every firing it re-enters spend ONE depth budget. A door whose output is its
    # own door node is refused, catchably (it overflowed the stack, uncatchably); a finite door-to-door
    # chain serves.
    test-cyclic-door-refused-finite-door-chain-serves = {
      expr = {
        cyclic = ok (fireDoor (builtins.head combos) (node "fnSelf"));
        doorToDoor = show (fireDoor (builtins.head combos) (node "fnToOther"));
      };
      expected = {
        cyclic = false;
        doorToDoor.includes = [ "y" ];
      };
    };
    # Row 15: a context closure as a guard's whole body, around a guard, stays refused by name.
    test-closure-around-a-guard-refused = {
      expr = table (c: show (read (V.applyGuard (ctxOf c) (g A ({ host, ... }: g B body)))));
      expected = {
        TT = "REFUSED";
        TF = "REFUSED";
        FT = "REFUSED";
        FF = "REFUSED";
      };
    };
    # Rows 16 and 16c: a module-system wrapper listed as an element of a guard's or a door's fired body
    # is refused by name at `resolve` (`wrapped-include-element`), for `resolve`'s readers; a plain
    # element in both bodies is content; a plain aspect's list discharges the wrapper (reaches `y`,
    # drops the false element).
    test-wrapped-include-element-refused = {
      expr = {
        guardW = wSites "guardW";
        doorW = wSites "doorW";
        guardPlainEl = wSites "guardPlainEl";
        doorPlainEl = wSites "doorPlainEl";
        plainW = show (reachStatic 3 wF.nodeIdOf.plainW);
        staticGuardW = show (map (s: s.kind) wF.includeSitesOf.${wF.nodeIdOf.guardW});
      };
      expected = {
        guardW = "REFUSED";
        doorW = "REFUSED";
        guardPlainEl = [ [ "content" ] ];
        doorPlainEl = [ [ "content" ] ];
        plainW = [
          "content"
          "y"
        ];
        staticGuardW = "REFUSED";
      };
    };
    # P2 (disclosure): the refusal reaches `resolve`'s readers only. `applyGuard` is no classifier: it
    # returns the fired body with the raw wrapper element in it.
    # Listed wrappers (theory's m4ows v2 review): each module-system wrapper, `mkIf`, `mkMerge`, `mkForce`
    # (`mkOverride`) and `mkOrder` (`mkBefore`), listed as an element of a function's or a guard's fired
    # body's `includes`, is refused by name (`wrapped-include-element`), never silently lost. Control: a plain
    # element in both bodies is content.
    test-listed-wrappers-refused = {
      expr = {
        door = map wSites [
          "doorW"
          "doorWmerge"
          "doorWforce"
          "doorWorder"
        ];
        guard = map wSites [
          "guardW"
          "guardWmerge"
          "guardWforce"
          "guardWorder"
        ];
        control = map wSites [
          "doorPlainEl"
          "guardPlainEl"
        ];
      };
      expected = {
        door = [
          "REFUSED"
          "REFUSED"
          "REFUSED"
          "REFUSED"
        ];
        guard = [
          "REFUSED"
          "REFUSED"
          "REFUSED"
          "REFUSED"
        ];
        control = [
          [ [ "content" ] ]
          [ [ "content" ] ]
        ];
      };
    };
    test-wrapped-include-element-applyguard-returns-raw = {
      expr =
        let
          v = V.applyGuard (ctxOf (builtins.head combos)) (g A { includes = [ wrapT ]; });
        in
        {
          count = builtins.length v.includes;
          type = (builtins.head v.includes)._type;
        };
      expected = {
        count = 1;
        type = "if";
      };
    };
    # Row 17 (F3, ruled): a whole-body `mkMerge` or `mkForce`, in a guard's body, behind an `mkIf` link,
    # or returned by a function, is refused by name (`whole-body-wrapper`): a guard does not distribute
    # over it, and silently losing its definitions is the one wrong answer. Serving it is hjjm2's.
    test-whole-body-merge-wrappers-refused = {
      expr = {
        mkForce = show (read (V.applyGuard (ctxOf (builtins.head combos)) (g A (G.mkForce body))));
        mkMerge = show (read (V.applyGuard (ctxOf (builtins.head combos)) (g A (G.mkMerge [ body ]))));
        behindMkIf = show (
          read (V.applyGuard (ctxOf (builtins.head combos)) (g A (G.mkIf true (G.mkMerge [ body ]))))
        );
        doorMkMerge = show (read (fireDoor (builtins.head combos) (node "fnMerge")));
        keyMkMerge = ok (aspects.guardKey (place { m = g A (G.mkMerge [ body ]); }).m);
        # control: a wrapper under a key of the body is no whole-body wrapper
        underKey =
          (show (
            read (V.applyGuard (ctxOf (builtins.head combos)) (g A { nixos = G.mkForce { l = [ "F" ]; }; }))
          )).guardRecord or "none";
      };
      expected = {
        mkForce = "REFUSED";
        mkMerge = "REFUSED";
        behindMkIf = "REFUSED";
        doorMkMerge = "REFUSED";
        keyMkMerge = false;
        underKey = false;
      };
    };
    # F1: a function's returned condition (or a function returned behind its `mkIf`) may read only the
    # coordinates the function takes, since its instance id is minted over those alone. Host `iceberg`
    # with users `tux` and `alice` each including `{ host, ... }: guard (user.name == alice) b`: the one
    # instance both would share is refused by name, at either user and included at the host. Controls:
    # the function taking `user`, and the flat guard, serve alice and not tux.
    test-returned-condition-reads-only-what-the-function-takes =
      let
        hostRid =
          site: reads:
          (TA.refId {
            declared = {
              inherit site reads;
            };
          }).right;
        isAlice = P.eq [
          "user"
          "name"
        ] "alice";
        ub = {
          nixos.l = [ "for-alice" ];
        };
        nid =
          (TA.refId {
            nested = {
              outer = hostRid "fnIfUser" [ "host" ];
              sources.host = hEnt;
              position = [ "content" ];
              reads = [ "user" ];
            };
          }).right;
        isTux = P.eq [
          "user"
          "name"
        ] "tux";
        ufns = {
          # three functions deep: the first takes `host` and `user`, the second and third take `host`
          # only and pass the node on; the third returns a condition reading `user`. The INSTANCE (the
          # first function's) takes `user`, the immediate function does not.
          fnDeep1 = ctx: g (P.has "host") (tm.ref (hostRid "fnDeep2" [ "host" ]));
          fnDeep2 = ctx: g (P.has "host") (tm.ref (hostRid "fnDeep3" [ "host" ]));
          fnDeep3 = ctx: g isAlice ub;
          # a condition LISTED in a fired function's includes (SP1; theory's `listed` / `listedAtHost`)
          fnListed = ctx: { includes = [ (g isTux ub) ]; };
          fnHostOnly = ctx: g isAlice ub;
          fnHostUser = ctx: g isAlice ub;
          fnIfUser = ctx: {
            output = G.mkIf true (
              g (P.all [
                (P.has "host")
                (P.has "user")
              ]) (tm.ref nid)
            );
            scope.${nid} = c: if c.user.name == "alice" then ub else { nixos.l = [ "for-${c.user.name}" ]; };
          };
        };
        udoor =
          {
            id,
            context,
            sources,
            captured,
          }:
          let
            r = builtins.fromJSON id;
          in
          if r ? nested then
            {
              right = {
                output = captured context;
                scope = { };
              };
            }
          else
            let
              o = ufns.${r.declared.site} context;
            in
            {
              right =
                if o ? output then
                  o
                else
                  {
                    output = o;
                    scope = { };
                  };
            };
        ucnf = cnf // {
          ref = udoor;
        };
        ureg = evalWith ucnf [
          {
            config.aspects = {
              hostOnly = g (P.has "host") (tm.ref (hostRid "fnHostOnly" [ "host" ]));
              deep3 = g (P.has "host") (
                tm.ref (
                  hostRid "fnDeep1" [
                    "host"
                    "user"
                  ]
                )
              );
              listed = g (P.has "host") (tm.ref (hostRid "fnListed" [ "host" ]));
              hostUser = g (P.has "host") (
                tm.ref (
                  hostRid "fnHostUser" [
                    "host"
                    "user"
                  ]
                )
              );
              ifUser = g (P.has "host") (tm.ref (hostRid "fnIfUser" [ "host" ]));
              flat = g (P.all [
                (P.has "host")
                isAlice
              ]) ub;
            };
          }
        ];
        hEnt = entity "iceberg";
        tEnt = entity "tux";
        aEnt = entity "alice";
        # the two users in ONE relation (where an instance missing `user` is shared), the host in its own,
        # so a refusal at the host is read at the host only
        users = {
          tux = {
            host = hEnt;
            user = tEnt;
          };
          alice = {
            host = hEnt;
            user = aEnt;
          };
        };
        groups = {
          tux = users;
          alice = users;
          iceberg.iceberg.host = hEnt;
        };
        entryAt =
          k: n:
          let
            r =
              aspects.instancesFor ucnf ureg
                {
                  suppliers = {
                    ${hEnt}.host = "iceberg";
                    ${tEnt}.user.name = "tux";
                    ${aEnt}.user.name = "alice";
                  };
                  containment = { };
                  cuts = { };
                }
                (
                  builtins.mapAttrs (_: srcs: {
                    members = [ k ];
                    sources = srcs;
                  }) groups.${n}
                );
          in
          show (
            map (i: (read r.vertices.${i}.entry).nixos or (read r.vertices.${i}.entry)) (
              r.reaches.${n}.${k} or [ ]
            )
          );
        row = k: {
          alice = entryAt k "alice";
          tux = entryAt k "tux";
          iceberg = entryAt k "iceberg";
        };
        # what the relation makes of the listed condition at a node: the reached instances' include sites
        sitesAt =
          k: n:
          let
            r =
              aspects.instancesFor ucnf ureg
                {
                  suppliers = {
                    ${hEnt}.host = "iceberg";
                    ${tEnt}.user.name = "tux";
                    ${aEnt}.user.name = "alice";
                  };
                  containment = { };
                  cuts = { };
                }
                (
                  builtins.mapAttrs (_: srcs: {
                    members = [ k ];
                    sources = srcs;
                  }) groups.${n}
                );
          in
          show (
            map (i: map (s: s.kind) (aspects.includeSitesOfInstance ucnf ureg r i)) (r.reaches.${n}.${k} or [ ])
          );
      in
      {
        expr = {
          hostOnly = row "hostOnly";
          ifUser = row "ifUser";
          hostUser = row "hostUser";
          flat = row "flat";
          deep3 = row "deep3";
          listed = {
            alice = sitesAt "listed" "alice";
            tux = sitesAt "listed" "tux";
          };
          listedAtHost = sitesAt "listed" "iceberg";
        };
        expected = {
          hostOnly = {
            alice = "REFUSED";
            tux = "REFUSED";
            iceberg = "REFUSED";
          };
          ifUser = {
            alice = "REFUSED";
            tux = "REFUSED";
            iceberg = "REFUSED";
          };
          # included at the host, the function's instance does not carry `user` (no source for it), so a
          # condition reading `user` is outside what the instance takes
          hostUser = {
            alice = [ [ "for-alice" ] ];
            tux = [ "{}" ];
            iceberg = "REFUSED";
          };
          flat = {
            alice = [ [ "for-alice" ] ];
            tux = [ ];
            iceberg = [ ];
          };
          # red under the immediate-function rule (the third function does not take `user`), green under
          # the instance rule (the first does); at the host the instance has no `user` source
          deep3 = {
            alice = [ [ "for-alice" ] ];
            tux = [ "{}" ];
            iceberg = "REFUSED";
          };
          # SP1, pinned here so den-hoag-m4ows re-pins it on purpose: gen-aspects classifies a condition
          # listed in a fired function's includes `sealed` (at the users and at the host); gen-delivery
          # refuses a sealed listed condition, which is the "refused" theory reads in real delivery
          listed = {
            alice = [ [ "sealed" ] ];
            tux = [ [ "sealed" ] ];
          };
          listedAtHost = [ [ "sealed" ] ];
        };
      };
    # F2: the nested positions of a door's output spend the same one depth budget as its root chain. A
    # door whose nested node (at `includes.0`) is its own node again is refused catchably (main overflows
    # the stack); a nested node that serves once is the control.
    test-nested-door-node-spends-the-depth-budget =
      let
        nrid =
          site:
          (TA.refId {
            declared = {
              inherit site;
              reads = [ "host" ];
            };
          }).right;
        nestedOf =
          site:
          (TA.refId {
            nested = {
              outer = nrid site;
              sources.host = src;
              position = [
                "includes"
                0
              ];
              reads = [ ];
            };
          }).right;
        out = site: {
          output.includes = [ (g (P.has "host") (tm.ref (nestedOf site))) ];
          scope.${nestedOf site} = site;
        };
        ndoor =
          {
            id,
            context,
            sources,
            captured,
          }:
          let
            r = builtins.fromJSON id;
            site = if r ? declared then r.declared.site else (builtins.fromJSON r.nested.outer).declared.site;
          in
          {
            right =
              if r ? nested && site == "nestOnce" then
                {
                  output.nixos.l = [ "N" ];
                  scope = { };
                }
              else
                out site;
          };
        NV = aspects.mkGuardVocab (cnf // { ref = ndoor; });
        fireN =
          site:
          NV.applyGuardWith {
            context.host = "h";
            sources.host = src;
            scope = { };
          } (g (P.has "host") (tm.ref (nrid site)));
      in
      {
        expr = {
          cyclic = ok (fireN "nestSelf");
          once = show (map (e: e.nixos.l or e) (fireN "nestOnce").includes);
        };
        expected = {
          cyclic = false;
          once = [ [ "N" ] ];
        };
      };
  };
in
{
  flake.tests.guard-chain = cells;
}
