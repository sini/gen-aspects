# A nested aspect NAMED like a record marker is an aspect (den-hoag-04woi). `__guard`, `__keyRef` and
# `__bodyTerm` are tags this library and gen-algebra write on records they produce, and an aspect's
# nested names are an open vocabulary: a child set at `p.__guard` is never the Boolean guard tag, a
# typed aspect holding a child `__keyRef` is never a reference, and a typed aspect holding a typed (or
# placed-guard) child `__bodyTerm` is never a term. Each reader decides structurally, on the literal
# `true` tag and on `id_hash`/`key`, before it reads a marker by presence.
#
# THE COMPARISON STANDARD is the `normal` twin: every served cell reads the same view of the same
# fixture with the child named `normal`, substitutes the name, and requires equality, so a cell cannot
# pass by serving a different payload. The twin itself is pinned to literal values (`*-normal-pinned`).
# Every cell holds its subject under `tryEval`, so a named refusal reads `false` here and an
# uncatchable abort (the defect) fails the plane. The texts of the refusals are pinned on the error
# plane (`ci/tests-error.nix`, `reserved-nested-name`).
#
# RED mutants (reverting one reader to its presence or truthiness test; the kill table is the
# landing's): types.nix `isGuardRecordDef` (multi), `isCarrierValue` (direct, carried), the include
# dispatch's keyRef tag (inline `__keyRef`; its typed clause alone survives, masked by facts.nix's,
# and the three typed clauses reverted together red the scalar cell),
# `isNamedGuardValue` (inline `__guard`), `undeclaredRefusal`'s `opaque` (guard body), facts.nix
# `resolve`/`isContentElem'` (carried and inline `__bodyTerm`; `resolve`'s typed clause alone: the
# scalar cell; the whole keyRef conjunct at both: carried and inline `__keyRef` and the scalar cell),
# guard-term.nix's lift and `chainLink` (guard body), instance.nix `mintable` (fired child and
# carrier).
{
  lib,
  aspects,
  mkSchemaEval,
  genMerge,
  genAlgebra,
  genIdentity,
  ...
}:
let
  b = builtins;
  names = [
    "__guard"
    "__keyRef"
    "__bodyTerm"
  ];
  t = (genAlgebra.term genIdentity.hashIdentity).term;
  cnf = {
    keySemantics.classOne.category = "class";
    nodeKinds.user = true;
  };
  raw = {
    classOne.data = [ "R" ];
  };
  gchild = aspects.guard (aspects.pred.has "user") raw;
  childOf = kind: if kind == "guard" then gchild else raw;
  # a class key's content is a deferred module; its `data` leaves, read back out
  dataOf = v: b.concatMap (i: map (j: j.data or "?") (i.imports or [ ])) (v.imports or [ ]);
  reg =
    mods:
    (mkSchemaEval {
      fixtureKeySemantics = { inherit (cnf.keySemantics) classOne; };
      inherit (cnf) nodeKinds;
      modules = [ { config.aspects.ok.classOne.data = [ "ok" ]; } ] ++ mods;
    }).config.aspects;
  facts = aspects.graphFacts cnf;
  served = v: b.tryEval (b.deepSeq v v);
  # whether forcing `v` succeeds: true is served, false a catchable refusal
  succeeds = v: (b.tryEval (b.deepSeq v v)).success;
  # a set of names as an attrset, so the twin's substituted names compare without their order
  asSet = l: lib.genAttrs l (_: true);
  # the twin's view with its child's name replaced, the comparison every served cell makes
  subst = name: v: b.fromJSON (b.replaceStrings [ "normal" ] [ name ] (b.toJSON v));
  twinCell = f: name: {
    expr = served (f name);
    expected = {
      success = true;
      value = subst name (f "normal");
    };
  };

  # The fixtures. `direct` and `multi` declare the child at `aspects.p`; `carry` includes `p` by value
  # in `q`, `inline` writes the child in `q`'s include element.
  mods =
    mode: kind: name:
    let
      child = childOf kind;
    in
    if mode == "direct" then
      [ { config.aspects.p.${name} = child; } ]
    else if mode == "multi" then
      [
        { config.aspects.p.${name} = child; }
        { config.aspects.p.description = "d"; }
      ]
    else if mode == "carry" then
      [
        { config.aspects.p.${name} = child; }
        ({ config, ... }: { config.aspects.q.includes = [ config.aspects.p ]; })
      ]
    else
      [ { config.aspects.q.includes = [ { ${name} = child; } ]; } ];

  # What a served cell reads: the child's payload, the graph's nodes, the child's node, its parent and
  # data, and `q`'s one include site.
  view =
    mode: kind: name:
    let
      a = reg (mods mode kind name);
      holder = if mode == "direct" || mode == "multi" then a.p else b.head a.q.includes;
      c = holder.${name};
      f = facts a;
      ckey = b.head (
        b.filter (k: (f.parentOf.${k} or null) == holder.key) (b.attrNames f.parentOf) ++ [ "<none>" ]
      );
    in
    {
      holder = holder.key;
      payload =
        if kind == "guard" then
          {
            guard = c.__guard;
            loc = c.meta.loc or null;
            body = b.attrNames c.body;
          }
        else
          {
            key = c.key;
            data = dataOf c.classOne;
          };
      nodes = asSet f.nodes;
      child = ckey;
      childData =
        if kind == "guard" then
          f.nodeData.${ckey}.__guard or null
        else
          dataOf (f.nodeData.${ckey}.classOne or { });
    }
    // lib.optionalAttrs (a ? q) {
      sites = b.length f.includeSitesOf.${a.q.key};
      includes = f.includesOf.${a.q.key};
      unresolved = f.unresolvedIncludesOf.${a.q.key} or null;
    };

  # The doors that build the aspect type without `mkAspectModule`, each over a tree holding `p.<name>`.
  schema = aspects.mkAspectSchema { keySemantics.classOne.category = "class"; };
  doorKey =
    door: name:
    let
      type =
        if door == "aspectsType" then
          aspects.aspectsType { keySemantics.classOne.category = "class"; }
        else if door == "mkNamespaceType" then
          schema.mkNamespaceType { }
        else
          genMerge.submodule {
            options.settings = genMerge.mkOption { type = genMerge.types.raw; };
            freeformType = aspects.aspectsRoot { keySemantics.classOne.category = "class"; };
          };
      out =
        (genMerge.evalModuleTree { } [
          {
            options.tools = genMerge.mkOption { inherit type; };
            config.tools = {
              ok.classOne.data = [ "ok" ];
              p.${name} = raw;
            };
          }
        ]).config.tools;
    in
    served out.p.${name}.key;

  # A guard whose BODY holds a nested aspect `<name>` beside its own content (den-hoag-04woi C1).
  bodyTree =
    name:
    reg [
      {
        config.aspects.p = aspects.guard (aspects.pred.has "user") {
          ${name} = raw;
          classOne.data = [ "P" ];
        };
      }
      ({ config, ... }: { config.aspects.q.includes = [ config.aspects.p ]; })
    ];
  bodyView =
    name:
    let
      a = bodyTree name;
      f = facts a;
    in
    {
      guard = a.p.__guard;
      body = b.attrNames a.p.body;
      nodes = asSet f.nodes;
      q = f.includesOf.q;
    };

  # Firing through `applyGuard`: a guard whose body holds `<name>`, a guard child named `<name>`, and a
  # carrier named `<name>` (two definitions, a guard and a plain one).
  gv = aspects.mkGuardVocab cnf;
  fireView =
    mode: name:
    let
      a = reg (
        if mode == "body" then
          [
            {
              config.aspects.p = aspects.guard (aspects.pred.has "user") {
                ${name} = raw;
                classOne.data = [ "P" ];
              };
            }
          ]
        else if mode == "child" then
          [ { config.aspects.p.${name} = gchild; } ]
        else
          [
            { config.aspects.p.${name} = gchild; }
            { config.aspects.p.${name} = raw; }
          ]
      );
      target = if mode == "body" then a.p else a.p.${name};
      fired = gv.applyGuard { user.name = "u"; } target;
      src = "entity:" + b.hashString "sha256" "u";
      inst =
        aspects.instancesFor cnf a
          {
            suppliers.${src}.user.name = "u";
            containment = { };
            cuts = { };
          }
          {
            n1 = {
              members = [ "p" ];
              sources.user = src;
            };
          };
    in
    {
      names = asSet (b.attrNames fired);
      data = fired.classOne or null;
      child = if mode == "body" then fired.${name} else null;
      instance = b.attrNames inst;
      members = b.length (b.attrNames inst.vertices);
    };

  # A stamped static Lit beside `p` carried by value, `p` holding a guard child `<name>`.
  litTree =
    order: name:
    let
      lit = t.lit "x";
    in
    reg [
      { config.aspects.p.${name} = gchild; }
      (
        { config, ... }:
        {
          config.aspects.q.includes =
            if order == "first" then
              [
                lit
                config.aspects.p
              ]
            else
              [
                config.aspects.p
                lit
              ];
        }
      )
    ];

  # The poisoned sibling: `p.s` throws when forced, beside the child.
  poisonTree =
    name:
    reg [
      {
        config.aspects.p = {
          ${name} = raw;
          s.classOne.data = throw "poison";
        };
      }
    ];

  perName =
    f:
    lib.listToAttrs (
      map (name: {
        name = "test-${name}";
        value = f name;
      }) names
    );
in
{
  flake.tests.reserved-nested-name = lib.foldl' (acc: x: acc // x) { } (
    # the declaration doors and graph observation, against the twin
    lib.concatMap
      (
        mode:
        map
          (
            kind:
            lib.mapAttrs' (n: v: lib.nameValuePair "test-${mode}-${kind}-${lib.removePrefix "test-" n}" v) (
              perName (twinCell (view mode kind))
            )
          )
          [
            "plain"
            "guard"
          ]
      )
      [
        "direct"
        "multi"
        "carry"
        "inline"
      ]
    ++
      map
        (
          door:
          lib.mapAttrs' (n: v: lib.nameValuePair "test-door-${door}-${lib.removePrefix "test-" n}" v) (
            perName (name: {
              expr = doorKey door name;
              expected = {
                success = true;
                value = "p/${name}";
              };
            })
          )
        )
        [
          "aspectsType"
          "mkNamespaceType"
          "aspectsRoot"
        ]
    ++ [
      # C1: a guard's body holding a nested `__guard` or `__keyRef` is the twin's guard body; fired
      # through `applyGuard`, a guard child and a carrier named like a marker fire as the twin's do.
      (lib.mapAttrs' (n: v: lib.nameValuePair "test-guard-body-${lib.removePrefix "test-" n}" v) (
        removeAttrs (perName (twinCell bodyView)) [ "test-__bodyTerm" ]
      ))
      (lib.listToAttrs (
        lib.concatMap
          (
            mode:
            map
              (name: {
                name = "test-fire-${mode}-${name}";
                value = twinCell (fireView mode) name;
              })
              (
                if mode == "body" then
                  [
                    "__guard"
                    "__keyRef"
                  ]
                else
                  names
              )
          )
          [
            "body"
            "child"
            "carrier"
          ]
      ))
      {
        # C3: the stated divergence. A nested aspect named `__bodyTerm` in a guard BODY is read by
        # gen-algebra's owner predicate (a set holding `__bodyTerm` is a term) and refused by name as
        # a hand-spelled term (den-hoag-3nr2o), where its `normal` twin is served. Catchable both ways.
        test-guard-body-__bodyTerm-refused = {
          expr = {
            declared = succeeds (bodyTree "__bodyTerm").p;
            graph = succeeds (facts (bodyTree "__bodyTerm")).includesOf;
            twin = succeeds (bodyTree "normal").p;
            fired = succeeds (fireView "body" "__bodyTerm");
            firedTwin = succeeds (fireView "body" "normal");
          };
          expected = {
            declared = false;
            graph = false;
            twin = true;
            fired = false;
            firedTwin = true;
          };
        };
        # C2: the typed-before-keyRef precedence. A DECLARED aspect with a top-level `__keyRef = true`,
        # included by value, is the typed aspect it is; a keyRef has a `key` and no `id_hash`.
        test-scalar-keyRef-true-carried-is-typed = {
          expr =
            let
              a = reg [
                {
                  config.aspects.p = {
                    __keyRef = true;
                    classOne.data = [ "P" ];
                  };
                }
                ({ config, ... }: { config.aspects.q.includes = [ config.aspects.p ]; })
              ];
              f = facts a;
              e = b.head a.q.includes;
            in
            served {
              key = e.key;
              data = dataOf e.classOne;
              includes = f.includesOf.q;
              foreign = f.foreignIncludesOf.q;
            };
          expected = {
            success = true;
            value = {
              key = "p";
              data = [ [ "P" ] ];
              includes = [ "p" ];
              foreign = [ ];
            };
          };
        };
        # A stamped static Lit beside `p` (which holds a guard child `__bodyTerm`) is still refused by
        # name at its own index, first or second; `p` and its child are served.
        test-lit-first-beside-bodyTerm-child = {
          expr = {
            graph = succeeds (facts (litTree "first" "__bodyTerm")).includesOf;
            child = succeeds (litTree "first" "__bodyTerm").p.__bodyTerm;
          };
          expected = {
            graph = false;
            child = true;
          };
        };
        test-lit-second-beside-bodyTerm-child = {
          expr = {
            graph = succeeds (facts (litTree "second" "__bodyTerm")).includesOf;
            child = succeeds (litTree "second" "__bodyTerm").p.__bodyTerm;
          };
          expected = {
            graph = false;
            child = true;
          };
        };
        # A `__bodyTerm` that is no string and no structured child has no reading: a named refusal at
        # its include index, where the presence test reached a string interpolation of a set.
        test-invalid-bodyTerm-index-0 = {
          expr = b.tryEval (
            b.deepSeq
              (facts (reg [ { config.aspects.q.includes = [ { __bodyTerm = 42; } ]; } ])).includeSitesOf.q
              true
          );
          expected = {
            success = false;
            value = false;
          };
        };
        test-invalid-bodyTerm-index-1 = {
          expr = b.tryEval (
            b.deepSeq
              (facts (reg [
                {
                  config.aspects.q.includes = [
                    raw
                    { __bodyTerm = 42; }
                  ];
                }
              ])).includeSitesOf.q
              true
          );
          expected = {
            success = false;
            value = false;
          };
        };
        # The controls: the marker records this library writes keep their meaning.
        test-controls-markers-keep-their-meaning = {
          expr =
            let
              a = reg [
                { config.aspects.g = gchild; }
                {
                  config.aspects.c.x = gchild;
                }
                { config.aspects.c.x = raw; }
                { config.aspects.r.includes = [ (aspects.keyRef "foreign/x") ]; }
                (
                  { config, ... }:
                  {
                    config.aspects.l.includes = [ (t.lit "x") ];
                  }
                )
              ];
              f = facts (removeAttrs a [ "l" ]);
            in
            {
              guard = a.g.__guard;
              carrier = (a.c.x.__guard or null) == true && a.c.x ? fragments;
              keyRef = (b.head a.r.includes).__keyRef;
              foreign = f.foreignIncludesOf.r;
              lit = succeeds (facts a).includesOf;
            };
          expected = {
            guard = true;
            carrier = true;
            keyRef = true;
            foreign = [
              {
                origin = [ "foreign" ];
                path = [ "x" ];
                key = "x";
              }
            ];
            lit = false;
          };
        };
        # A false tag is no guard: `__guard = false` on a declared aspect is a scalar key the aspect
        # type refuses or serves exactly as its `normal` twin.
        test-false-tag-is-the-twin = twinCell (
          name: (b.tryEval (b.deepSeq (reg [ { config.aspects.p.${name} = false; } ]).p.${name} true)).success
        ) "__guard";
      }
      (lib.mapAttrs' (n: v: lib.nameValuePair "test-poison-untouched-${lib.removePrefix "test-" n}" v) (
        perName (name: {
          expr = served (poisonTree name).p.${name}.key;
          expected = {
            success = true;
            value = "p/${name}";
          };
        })
      ))
      (lib.mapAttrs' (n: v: lib.nameValuePair "test-poison-demanded-${lib.removePrefix "test-" n}" v) (
        perName (name: {
          expr = succeeds (poisonTree name).p.s.classOne;
          expected = false;
        })
      ))
      {
        # The twin, pinned literally, so the comparison standard cannot drift with the cells.
        test-direct-plain-normal-pinned = {
          expr = served (view "direct" "plain" "normal");
          expected = {
            success = true;
            value = {
              holder = "p";
              payload = {
                key = "p/normal";
                data = [ [ "R" ] ];
              };
              nodes = asSet [
                "ok"
                "p"
                "p/normal"
              ];
              child = "p/normal";
              childData = [ [ "R" ] ];
            };
          };
        };
        test-carry-plain-normal-pinned = {
          expr = served (view "carry" "plain" "normal");
          expected = {
            success = true;
            value = {
              holder = "p";
              payload = {
                key = "p/normal";
                data = [ [ "R" ] ];
              };
              nodes = asSet [
                "ok"
                "p"
                "p/normal"
                "q"
              ];
              child = "p/normal";
              childData = [ [ "R" ] ];
              sites = 1;
              includes = [ "p" ];
              unresolved = [ ];
            };
          };
        };
        test-inline-guard-normal-pinned = {
          expr = served (view "inline" "guard" "normal");
          expected = {
            success = true;
            value = {
              holder = "q/includes/[\"a:3\",\"aspects\",\"q\",\"includes\",0]";
              payload = {
                guard = true;
                loc = [
                  "q"
                  "includes"
                  "[\"a:3\",\"aspects\",\"q\",\"includes\",0]"
                  "normal"
                ];
                body = [
                  "__bodyTerm"
                  "__mint"
                  "attrs"
                ];
              };
              nodes = asSet [
                "ok"
                "q"
                "q/includes/[\"a:3\",\"aspects\",\"q\",\"includes\",0]"
              ];
              # an inline element's child is no node of the walk, under any name
              child = "<none>";
              childData = null;
              sites = 1;
              includes = [ "q/includes/[\"a:3\",\"aspects\",\"q\",\"includes\",0]" ];
              unresolved = [ ];
            };
          };
        };
      }
    ]
  );
}
