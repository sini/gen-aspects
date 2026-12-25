# A GUARD PLACED AT A STATIC INCLUDE POSITION is an anonymous parametric declaration (den-hoag-42j86;
# identity design §§1, 3): keyed at its declaration address (`unnamedSite`, gen-merge `declAt`), a node
# with a site edge from its host, instantiated by `instancesFor` exactly as a named guard is. A
# by-value include of a NAMED guard is an edge to that guard (design §2, G5), decided as `isCanonical`
# decides a typed aspect's. A guard CARRIER placed by value stays sealed (the spec's OQ2).
#
# `box` supplies `host`, `bare` supplies none; the coordinate set is declared (closed world), so the
# condition is FALSE at `bare` and the relation declines it there.
{
  aspects,
  genMerge,
  ...
}:
let
  inherit (aspects) guard pred;
  cnf = {
    keySemantics.nixos.category = "class";
    nodeKinds = {
      host = true;
      user = true;
    };
  };
  marked = n: { nixos.marks = [ n ]; };
  hg = n: guard (pred.has "host") (marked n);
  valuesOf =
    mods:
    (genMerge.evalModuleTree { } ([ ((aspects.mkAspectSchema cnf).mkAspectModule { }) ] ++ mods))
    .config;
  factsOf = mods: aspects.graphFacts cnf (valuesOf mods).aspects;
  src = n: "entity:${builtins.hashString "sha256" n}";
  relOf =
    members: mods:
    aspects.instancesFor cnf (valuesOf mods).aspects
      {
        suppliers.${src "box"}.host = "hbox";
        containment = { };
      }
      {
        box = {
          sources.host = src "box";
          inherit members;
        };
        bare = {
          sources = { };
          inherit members;
        };
      };
  # Each instance's body marks, by the aspect it instantiates: what was minted, and from which declaration.
  bodies =
    rel:
    builtins.mapAttrs (v: x: {
      of = builtins.head rel.instantiates.${v};
      marks =
        if x.entry ? nixos then
          (builtins.head (builtins.head x.entry.nixos.imports).imports).marks or null
        else
          null;
    }) rel.vertices;
  anon = owner: i: "${owner}/includes/[\"a:1\",\"aspects\",\"${owner}\",\"includes\",${toString i}]";
  # A two-member host: `a` contains users `u1` and `u2`; `memPlaced` is a vertex bound to `u1` that
  # includes the plain `Pplaced`, which holds a placed `{ host, user }` guard.
  hu = pred.all [
    (pred.has "host")
    (pred.has "user")
  ];
  twoUser = [
    {
      aspects.Pplaced = marked "Pplaced" // {
        includes = [ (guard hu (marked "Qplaced")) ];
      };
      aspects.D = marked "D" // {
        includes = [ "Pplaced" ];
      };
      aspects.memPlaced = guard (pred.all [
        (pred.has "user")
        (pred.eq [ "user" ] "v-u1")
      ]) (marked "memPlaced" // { includes = [ "Pplaced" ]; });
    }
  ];
  relTwo =
    members:
    let
      rec0 = parent: key: x: {
        inherit parent key;
        identity = src x;
        marked = false;
        bindings = { };
      };
    in
    aspects.instancesFor cnf (valuesOf twoUser).aspects
      {
        suppliers = {
          ${src "a"}.host = "v-a";
          ${src "u1"}.user = "v-u1";
          ${src "u2"}.user = "v-u2";
        };
        containment = {
          a = rec0 null "host" "a";
          u1 = rec0 "a" "user" "u1";
          u2 = rec0 "a" "user" "u2";
        };
      }
      {
        n = {
          inherit members;
          sources.host = src "a";
        };
      };

  one = [
    {
      aspects.a = marked "a" // {
        includes = [ (hg "g") ];
      };
    }
  ];
  # Keyed modules, so the declaration address is the module's key, never its list position.
  m1 = {
    key = "km1";
    aspects.a.includes = [ (hg "g1") ];
  };
  m2 = {
    key = "km2";
    aspects.a.includes = [ (hg "g2") ];
  };
  m0 = {
    key = "km0";
    aspects.a.includes = [ ];
  };
  keyed =
    mods:
    let
      rel = relOf [ "a" ] mods;
    in
    {
      nodes = (factsOf mods).nodes;
      bodies = bodies rel;
    };
  kId = k: "a/includes/[\"k${k}\",\"aspects\",\"a\",\"includes\",0]";
  byValue = edit: [
    (
      { config, ... }:
      {
        aspects.a = marked "a" // {
          includes = [ (edit config.aspects) ];
        };
        aspects.n = hg "n";
        aspects.m = hg "EDITED";
      }
    )
  ];
in
{
  flake.tests.placed-guard = {
    test-a-shared-named-value-with-a-placed-guard-never-aborts =
      let
        f = import ../placed-guard-pair.nix { inherit aspects genMerge; };
        returns = names: builtins.isBool (builtins.tryEval (builtins.deepSeq (f.pair names) true)).success;
        alone = {
          outer = [ 50 ];
          fired = [ 7 ];
        };
      in
      {
        expr = {
          both = returns [
            "a"
            "b"
          ];
          second = returns [ "b" ];
          alone = map f.only [
            "a"
            "b"
          ];
          inherit (f) plain;
        };
        expected = {
          both = true;
          second = true;
          alone = [
            alone
            alone
          ];
          plain = {
            outer = [ 50 ];
            nested = [ 7 ];
            fired = [ ];
          };
        };
      };

    # A placed guard reached only UNDER A BOUND OCCURRENCE (a vertex bound to `u1` reaching the plain
    # `Pplaced`) is neither minted nor declined at the node: its binding there is undecided
    # (den-hoag-vy2fy), so gen-delivery refuses its site as sealed. Reached through the node's own static
    # closure it is minted over both users, alone or beside the bound path, in either member order. RED (minting it on the
    # vertex's account, as the static-node rule does a named guard): `bound` reads 2 instances.
    test-a-placed-guard-under-a-bound-occurrence-is-minted =
      let
        q = anon "Pplaced" 0;
        count = r: builtins.length (r.reaches.n.${q} or [ ]);
      in
      {
        expr = {
          bound = count (relTwo [ "memPlaced" ]);
          boundDeclined = builtins.elem q (relTwo [ "memPlaced" ]).declined.reaches.n;
          unbound = count (relTwo [ "Pplaced" ]);
          mixed = count (relTwo [
            "Pplaced"
            "memPlaced"
          ]);
          # the member SET decides, never its order (gate C2)
          mixedRev = count (relTwo [
            "memPlaced"
            "Pplaced"
          ]);
          diamond = count (relTwo [
            "D"
            "memPlaced"
          ]);
          diamondRev = count (relTwo [
            "memPlaced"
            "D"
          ]);
        };
        expected = {
          bound = 1;
          boundDeclined = false;
          unbound = 2;
          mixed = 2;
          mixedRev = 2;
          diamond = 2;
          diamondRev = 2;
        };
      };
    # A1: the placed guard is a node, its site a local edge to it, its parent the host; the relation
    # mints it at `box` and declines it at `bare`. RED (base): the site is `sealed`, no node.
    test-a-placed-guard-is-a-node-with-a-site-edge =
      let
        f = factsOf one;
        rel = relOf [ "a" ] one;
      in
      {
        expr = {
          sites = f.includeSitesOf.a;
          nodes = f.nodes;
          parent = f.parentOf.${anon "a" 0} or null;
          unresolved = f.unresolvedIncludesOf.a;
          minted = map (v: builtins.head rel.instantiates.${v}) (builtins.attrNames rel.vertices);
          declinedAtBare = rel.declined.reaches.bare or [ ];
        };
        expected = {
          sites = [
            {
              kind = "local";
              target = anon "a" 0;
            }
          ];
          nodes = [
            "a"
            (anon "a" 0)
          ];
          parent = "a";
          unresolved = [ ];
          minted = [ (anon "a" 0) ];
          declinedAtBare = [ (anon "a" 0) ];
        };
      };
    # A3 / A11: one let-bound guard written twice in `a` and once in `b`, and a placed guard's VALUE
    # copied to a second position, are each a declaration per position. CONTROL: the same for content.
    test-each-placed-position-is-its-own-declaration =
      let
        g = hg "g";
        lit = marked "c";
      in
      {
        expr = {
          repeated =
            (factsOf [
              {
                aspects.a.includes = [
                  g
                  g
                ];
                aspects.b.includes = [ g ];
              }
            ]).nodes;
          copied =
            (factsOf [
              (
                { config, ... }:
                {
                  aspects.a.includes = [ (hg "g") ];
                  aspects.b.includes = [ (builtins.head config.aspects.a.includes) ];
                }
              )
            ]).nodes;
          contentRepeated =
            (factsOf [
              {
                aspects.a.includes = [
                  lit
                  lit
                ];
              }
            ]).nodes;
        };
        expected = {
          repeated = [
            "a"
            (anon "a" 0)
            (anon "a" 1)
            "b"
            (anon "b" 0)
          ];
          copied = [
            "a"
            (anon "a" 0)
            "b"
            (anon "b" 0)
          ];
          contentRepeated = [
            "a"
            (anon "a" 0)
            (anon "a" 1)
          ];
        };
      };
    # A6: two declarations with one term at one tuple are two instances (term identity is not
    # declaration identity).
    test-equal-terms-at-two-positions-are-two-instances = {
      expr = builtins.length (
        builtins.attrNames
          (relOf
            [
              "a"
              "b"
            ]
            [
              {
                aspects.a.includes = [ (hg "g") ];
                aspects.b.includes = [ (hg "g") ];
              }
            ]
          ).vertices
      );
      expected = 2;
    };
    # A9 (xhxky): the node id and the instance id follow the DECLARATION. Keyed modules in orders 12
    # and 21, and with an empty `includes` module first, give the same nodes and the same instance
    # holding each body. RED (the merge-position key): the instance holding g1 under 12 holds g2 under
    # 21, and the empty module moves the nodes to `[definition 2-entry 1]`.
    test-the-key-follows-the-declaration-under-reorder =
      let
        k12 = keyed [
          m1
          m2
        ];
      in
      {
        expr = {
          nodes = k12.nodes;
          same21 =
            keyed [
              m2
              m1
            ] == k12;
          same012 =
            keyed [
              m0
              m1
              m2
            ] == k12;
          heldBy = builtins.mapAttrs (_: b: b.marks) k12.bodies;
        };
        expected = {
          nodes = [
            "a"
            (kId "km1")
            (kId "km2")
          ];
          same21 = true;
          same012 = true;
          heldBy = {
            "aspect-instance:86314c8f501865c43236930b9f80595d1d04062e6242c10535dba77df19bff70" = [ "g1" ];
            "aspect-instance:8ab9fb5ebe98c30bda48bd188e9160ec888ad32824804f4b8de80104a78d63c9" = [ "g2" ];
          };
        };
      };
    # A10 / G5: a by-value include of a NAMED guard is an edge to it, no second node; a body edit with
    # the field set unchanged is design §4's declared residue and resolves too.
    test-a-named-guard-by-value-is-an-edge = {
      expr = {
        sites = (factsOf (byValue (a: a.n))).includeSitesOf.a;
        nodes = (factsOf (byValue (a: a.n))).nodes;
        bodyEdit =
          (factsOf (
            byValue (
              a:
              a.n
              // {
                inherit (a.m)
                  body
                  condition
                  __served
                  __nested
                  ;
              }
            )
          )).includeSitesOf.a;
      };
      expected = {
        sites = [
          {
            kind = "local";
            lower = 1;
            target = "n";
          }
        ];
        nodes = [
          "a"
          "m"
          "n"
        ];
        bodyEdit = [
          {
            kind = "local";
            lower = 1;
            target = "n";
          }
        ];
      };
    };
    # A8 (laziness): an unreached aspect's placed guard whose class leaf throws is a node, and the
    # node set reads; one whose whole body throws is refused at its own element and the node set
    # still reads (the enumeration is total, A12).
    test-the-enumeration-is-total-and-lazy = {
      expr = {
        leaf =
          (factsOf [
            {
              aspects.a = marked "a";
              aspects.u.includes = [ (guard (pred.has "host") { nixos.marks = throw "BODY-FORCED"; }) ];
            }
          ]).nodes;
        whole =
          (factsOf [
            {
              aspects.a = marked "a";
              aspects.u.includes = [ (guard (pred.has "host") (throw "BODY-FORCED")) ];
            }
          ]).nodes;
      };
      expected = {
        leaf = [
          "a"
          "u"
          (anon "u" 0)
        ];
        whole = [
          "a"
          "u"
        ];
      };
    };
    # OQ2: a guard CARRIER (a split aspect's value) placed by value keeps its merge position, so it is
    # no node and its site stays sealed. RED (the enumeration without its `fragments` test): a node
    # keyed `a/includes/[definition 1-entry 1]`, a merge position.
    test-a-placed-carrier-is-a-part-of-its-own =
      let
        f = factsOf [
          ({ config, ... }: { aspects.a.includes = [ config.aspects.s ]; })
          { aspects.s.nixos.marks = [ "attr" ]; }
          { aspects.s = hg "s"; }
        ];
      in
      {
        expr = {
          sites = map (s: removeAttrs s [ "value" ]) f.includeSitesOf.a;
          nodes = f.nodes;
        };
        expected = {
          sites = [
            {
              kind = "nested";
              # it is given by value, so it lies deeper than one listed by name
              lower = 1;
              pos = [ 0 ];
            }
          ];
          nodes = [
            "a"
            "s"
          ];
        };
      };
  };
}
