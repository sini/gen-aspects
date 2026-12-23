# AN INSTANCE'S CLASS VALUE IS PRESENTED AS ITS STATIC TWIN'S (den-hoag-ciixa, fix A;
# specs/den-v2-shared-destination-order-v0.md §2.2, §3a C3, C8; its gate's C-1, P-3, P-4).
#
# A terminal defines an option's values in reverse breadth-first order over the import tree, so the
# order a destination's class values are delivered in is their definition order only when every one
# reaches the terminal at the same framework depth. A static aspect's class value is its class
# option's definition merge; an instance's fired body is data the aspect type never merged. The
# instance relation presents each vertex's class values through that same merge (`entry`), and keeps
# the fired body as authored (`fired`), from which identity is computed.
#
# The terminal is gen-merge (`evalModuleTree`), delivering each member's class value as one import of
# the destination module, in declared order. Every order cell is DIFFERENTIAL against the all-static
# twin, anchored by the twin's own list so that two refusals never read equal.
# RED at gen-aspects 62ad9a0 (no presentation): the applied lists read after every static module, the
# applied `mkIf` values refuse, and the identity cell's `presented` reads false.
{
  lib,
  mkSchemaEval,
  aspects,
  genMerge,
  genIdentity,
  ...
}:
let
  inherit (aspects) guard pred;
  M = genMerge;
  entity = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
  g = body: guard (pred.has "host") body;
  tryValue =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "REFUSED";
  own = m: { l = [ "own-${m}" ]; };
  defs = {
    sPingu.classOne = own "pingu";
    shared.classOne.l = [ "shared" ];
    sTux.classOne = own "tux";
    aPingu = g { classOne = own "pingu"; };
    aTux = g { classOne = own "tux"; };
    # a class-key property, discharged by the class option's definition merge (gate C-1)
    sIf.classOne = M.mkIf true (own "pingu");
    sIfF.classOne = M.mkIf false (own "pingu");
    aIf = g { classOne = M.mkIf true (own "pingu"); };
    aIfF = g { classOne = M.mkIf false (own "pingu"); };
    # the author's own imports stay the author's depth, below the fold
    sNest.classOne = {
      imports = [ { l = [ "inner" ]; } ];
      l = [ "outer" ];
    };
    aNest = g {
      classOne = {
        imports = [ { l = [ "inner" ]; } ];
        l = [ "outer" ];
      };
    };
    # an ordinary merge priority on a member's own definition
    sBefore.classOne.l = M.mkBefore [ "own-tux" ];
    aBefore = g { classOne.l = M.mkBefore [ "own-tux" ]; };
    sForce.classOne.l = M.mkForce [ "own-tux" ];
    aForce = g { classOne.l = M.mkForce [ "own-tux" ]; };
    # an authored source label, as Den keys its per-context own content
    sPinguF.classOne = own "pingu" // {
      _file = "own@pingu";
    };
    sTuxF.classOne = own "tux" // {
      _file = "own@tux";
    };
    aPinguF = g {
      classOne = own "pingu" // {
        _file = "own@pingu";
      };
    };
    aTuxF = g {
      classOne = own "tux" // {
        _file = "own@tux";
      };
    };
    # inline content of an applied body
    sInline.includes = [ { classOne = own "tux"; } ];
    aInline = g { includes = [ { classOne = own "tux"; } ]; };
    # named content an applied body shares with a static aspect (identity, gate P-3)
    sNamed.includes = [ tmux ];
    aNamed = g { includes = [ tmux ]; };
  };
  tmux = {
    name = "tmux";
    classOne.l = [ "tmux" ];
  };
  # the relation is read under the cnf that declares the classes, as a consumer hands it (the
  # presentation folds a key exactly where that cnf declares it a class)
  cnf.keySemantics.classOne.category = "class";
  as = (mkSchemaEval { modules = [ { config.aspects = defs; } ]; }).config.aspects;
  parametric = builtins.filter (n: aspects.isGuardLeaf as.${n}) (builtins.attrNames defs);
  rel =
    aspects.instancesFor cnf as
      {
        suppliers.${entity "igloo"}.host = "igloo";
        containment = { };
      }
      {
        igloo = {
          members = parametric;
          sources.host = entity "igloo";
        };
      };
  vertexOf = n: builtins.head rel.reaches.igloo.${n};
  # a member as a reader of the relation holds it: a static aspect off the typed tree, a parametric
  # one off its vertex's `entry`
  valueOf = n: if rel.reaches.igloo ? ${n} then rel.vertices.${vertexOf n}.entry else as.${n};
  classOf = v: v.classOne or null;
  # the destination: one module importing each delivered class value in declared order, `null` (the
  # class's representable absence) delivered as nothing
  terminal =
    vals:
    let
      r = M.evalModuleTree { } [
        {
          options.l = M.mkOption {
            type = M.types.listOf M.types.str;
            default = [ ];
          };
        }
        { imports = builtins.filter aspects.hasClassContent vals; }
      ];
    in
    {
      inherit (r.config) l;
      inherit (r.options.l) files;
    };
  deliver = ns: tryValue (terminal (map (n: classOf (valueOf n)) ns));
  listOf = ns: (deliver ns).l or "REFUSED";
  filesOf = ns: (deliver ns).files or "REFUSED";
  # the planted violation for the file half (gate P-4): the applied value brought to the static depth
  # with its authored source label dropped, as a repair that rebuilds the depth by hand would. Its
  # order is the static twin's, so only the file half can tell it apart.
  strip = v: { imports = [ { imports = [ (removeAttrs v [ "_file" ]) ]; } ]; };
  deliverStripped =
    ns:
    tryValue (
      terminal (
        map (
          n:
          if rel.reaches.igloo ? ${n} then
            strip (classOf rel.vertices.${vertexOf n}.fired)
          else
            classOf as.${n}
        ) ns
      )
    );

  sitesOf =
    r: iid:
    map (s: {
      inherit (s) kind;
      target = s.target or null;
      info = s.info or null;
    }) (aspects.includeSitesOfInstance cnf as r iid);
  # the relation with each vertex unpresented, `entry` the fired body: what identity read before
  rawRel = rel // {
    vertices = builtins.mapAttrs (_: v: {
      inherit (v) formals scope;
      entry = v.fired;
    }) rel.vertices;
  };
in
{
  flake.tests.class-value-representation = {
    # C3: an applied class value delivers like its static twin. RED: `shared own-pingu own-tux`-shaped
    # (the applied values defined after every static module).
    test-an-applied-class-value-delivers-in-its-static-twins-order = {
      expr = {
        static = listOf [
          "sPingu"
          "shared"
          "sTux"
        ];
        applied = listOf [
          "aPingu"
          "shared"
          "aTux"
        ];
        mixed = listOf [
          "aPingu"
          "shared"
          "sTux"
        ];
      };
      expected =
        let
          s = listOf [
            "sPingu"
            "shared"
            "sTux"
          ];
        in
        {
          # reverse definition order of equal-depth imports, the terminal's
          static = [
            "own-tux"
            "shared"
            "own-pingu"
          ];
          applied = s;
          mixed = s;
        };
    };

    # Gate C-1: a class-key `mkIf` is discharged by the class option's definition merge, for an
    # applied value as for a static one. RED: the applied arms refuse (an undischarged property
    # reaches the terminal as a module).
    test-an-applied-class-key-condition-is-discharged-as-its-static-twins = {
      expr = {
        ifTrue = listOf [
          "aIf"
          "shared"
          "aTux"
        ];
        ifFalse = listOf [
          "aIfF"
          "shared"
          "aTux"
        ];
        absent = classOf (valueOf "aIfF");
      };
      expected = {
        ifTrue = listOf [
          "sIf"
          "shared"
          "sTux"
        ];
        ifFalse = listOf [
          "sIfF"
          "shared"
          "sTux"
        ];
        # a discharged-to-nothing class is the class's representable absence, as `sIfF`'s is
        absent = classOf as.sIfF;
      };
    };

    # The author's own imports below the class value stay at the author's depth, and an ordinary
    # priority on the member's own definition ranks as it does statically.
    test-an-applied-class-values-own-imports-and-priorities-are-its-static-twins = {
      expr = {
        nested = listOf [
          "aNest"
          "shared"
        ];
        before = listOf [
          "shared"
          "aBefore"
        ];
        force = listOf [
          "shared"
          "aForce"
        ];
      };
      expected = {
        nested = listOf [
          "sNest"
          "shared"
        ];
        before = listOf [
          "shared"
          "sBefore"
        ];
        force = listOf [
          "shared"
          "sForce"
        ];
      };
    };

    # C8, the file half: each applied definition keeps its authored source label, in its static twin's
    # order, and the destination's definition count is its static twin's. `strippedFilesDiffer` is
    # this instrument's own red (gate P-4): the planted label-stripping arm keeps the static order
    # (`strippedOrder`) and is told apart by its files alone.
    test-an-applied-class-value-keeps-its-authored-source-label = {
      expr = {
        files = filesOf [
          "aPinguF"
          "shared"
          "aTuxF"
        ];
        strippedOrder =
          (deliverStripped [
            "aPinguF"
            "shared"
            "aTuxF"
          ]).l;
        strippedFilesDiffer =
          (deliverStripped [
            "aPinguF"
            "shared"
            "aTuxF"
          ]).files != filesOf [
            "sPinguF"
            "shared"
            "sTuxF"
          ];
        # a class value with no label of its own is labelled by its aspect's coordinates, as a static
        # one is, never by an instance id
        unlabelled = builtins.any (lib.hasInfix "aspect-instance:") (filesOf [ "aTux" ]);
      };
      expected = {
        files = filesOf [
          "sPinguF"
          "shared"
          "sTuxF"
        ];
        strippedOrder = listOf [
          "sPinguF"
          "shared"
          "sTuxF"
        ];
        strippedFilesDiffer = true;
        unlabelled = false;
      };
    };

    # Inline content of an applied body is presented too, at its own position, so it delivers in its
    # static twin's order beside a static value.
    test-an-applied-bodys-inline-class-value-is-presented = {
      expr =
        (tryValue (terminal [
          (classOf as.shared)
          (classOf (builtins.head (valueOf "aInline").includes))
        ])).l or "REFUSED";
      expected =
        (tryValue (terminal [
          (classOf as.shared)
          (classOf (builtins.head as.sInline.includes))
        ])).l or "REFUSED";
    };

    # Gate P-3: presenting `entry` moves no identity. Named content an applied body shares with a static
    # aspect joins the static class, by the same id, whether the relation is read presented or as it
    # was unpresented. `presented` holds the cell's premise: the two vertices do differ.
    # RED (identity read off `entry`): `joined` false, and `same` false.
    test-presenting-an-entry-moves-no-identity = {
      expr = {
        presented =
          classOf (builtins.head rel.vertices.${vertexOf "aNamed"}.entry.includes)
          != classOf (builtins.head rel.vertices.${vertexOf "aNamed"}.fired.includes);
        joined = (builtins.head (sitesOf rel (vertexOf "aNamed"))).info.joined;
        same = tryValue (sitesOf rel (vertexOf "aNamed")) == tryValue (sitesOf rawRel (vertexOf "aNamed"));
        staticTwin =
          (builtins.head (sitesOf rel (vertexOf "aNamed"))).target
          == (builtins.head (aspects.graphFacts cnf as).includeSitesOf.sNamed).target;
      };
      expected = {
        presented = true;
        joined = true;
        same = true;
        staticTwin = true;
      };
    };
  };
}
