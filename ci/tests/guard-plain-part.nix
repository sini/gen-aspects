# A plain definition beside a guard is judged as it is alone, where it is read (lib/types.nix `remainderOf`,
# `judgePlain`). Each row reads the same definitions three ways: with no guard, beside a guard that fires, and
# beside one that does not. What reads the content of the aspect (`instancesFor`, a direct read) refuses what
# it refuses with no guard there, and a direct read serves a good key. What only lists the parts (`nodes`,
# `includeSitesOf`, `flatten`'s keys) judges nothing beside a guard, and alone it says of a key that does not open that
# it is unknown. The row's three columns are one expected
# record, so no column can pass by itself. The messages are pinned on the error plane (`ci/tests-error.nix`,
# `guard-plain-part`).
{
  aspects,
  mkSchemaEval,
  genMerge,
  genIdentity,
  ...
}:
let
  a = aspects;
  src = genIdentity.hashIdentity "entity" [ "name" ] (_: "h1");
  verdict = v: if (builtins.tryEval (builtins.deepSeq v null)).success then "served" else "refused";
  has = a.pred.has "host";
  put =
    at: v:
    builtins.foldl' (acc: k: { ${k} = acc; }) v (
      if at == "x" then
        [ "x" ]
      else
        [
          "sub"
          "x"
        ]
    );
  # `bad` is the path, below the aspect, of the key the row is about.
  read =
    extra: at: bad: defs: beside:
    let
      cnf = {
        nodeKinds = [
          "host"
          "user"
        ];
        keySemantics = {
          nixos.category = "class";
          chan.category = "channel";
        };
      }
      // extra;
      tree =
        (mkSchemaEval (
          cnf
          // {
            fixtureKeySemantics = { };
            modules = map (d: { config.aspects = put at d; }) (defs ++ beside);
          }
        )).config.aspects;
      value = if at == "x" then tree.x else tree.x.sub;
      entry =
        if value ? fragments then
          (a.instanceOf cnf { } {
            aspect = at;
            context.host = "h";
            sources.host = src;
          } value).entry
        else
          value;
      facts = a.graphFacts cnf tree;
      instances =
        a.instancesFor cnf tree
          {
            suppliers.${src}.host = "h";
            containment = { };
            cuts = { };
          }
          {
            n = {
              members = [ at ];
              sources.host = src;
            };
          };
    in
    {
      nodes = verdict facts.nodes;
      sites = verdict facts.includeSitesOf;
      flat = verdict (builtins.attrNames (a.flatten tree));
      minted = verdict (map (v: v.entry.chan or null) (builtins.attrValues instances.vertices));
      good = verdict entry.chan;
      bad = verdict (builtins.foldl' (v: k: v.${k} or null) entry bad);
    };
  rowAt = extra: at: bad: defs: {
    alone = read extra at bad defs [ ];
    fires = read extra at bad defs [ (a.guard has { nixos.m = [ "g" ]; }) ];
    never = read extra at bad defs [ (a.guard (a.pred.has "user") { nixos.m = [ "g" ]; }) ];
  };
  row = extra: rowAt extra "x";
  all = whole: bad: {
    nodes = whole;
    sites = whole;
    flat = whole;
    minted = whole;
    good = "served";
    inherit bad;
  };
  same = r: {
    alone = r;
    fires = r;
    never = r;
  };
  # beside a guard, what lists the parts judges none
  beside =
    whole: bad:
    all whole bad
    // {
      nodes = "served";
      sites = "served";
      flat = "served";
    };
  refused = {
    alone = all "refused" "refused";
    fires = beside "refused" "refused";
    never = beside "refused" "refused";
  };
  # a key that does not open by itself is unknown to the graph, which lists what it knows: refused is who reads the key or
  # uses the aspect (a-key-that-does-not-open.nix)
  refusedWhereUsed = refused // {
    alone = refused.alone // {
      nodes = "served";
      sites = "served";
    };
  };
  served = same (all "served" "served");

  closed.closedKeys = true;
  recursive = closed // {
    recursiveClosed = true;
  };
  listed = closed // {
    freeformKeys = [ "deep" ];
  };
  good.chan.any = "v";
  fn = { config, ... }: { chan.any = "f"; };
  typo = [ "typo" ];
  deepTypo = [
    "deep"
    "typo"
  ];
  # ── a fault stops only what asks for it ──
  # `x` holds `leaf` in a plain definition beside a guard on `when`, and `z` beside it is healthy.
  lcnf = {
    nodeKinds = [
      "host"
      "user"
    ];
    keySemantics.nixos.category = "class";
  };
  fault = throw "SIBLING";
  unheld = a.pred.has "user";
  lazyTree =
    when: defs:
    (mkSchemaEval (
      lcnf
      // {
        fixtureKeySemantics = { };
        modules = [
          { config.aspects.z.nixos.m = [ "healthy" ]; }
          { config.aspects.x = a.guard when { nixos.m = [ "g" ]; }; }
        ]
        ++ map (d: {
          config.aspects.x = {
            nixos.m = [ "p" ];
          }
          // d;
        }) defs;
      }
    )).config.aspects;
  instancesOf =
    tree: member:
    a.instancesFor lcnf tree
      {
        suppliers.${src}.host = "h";
        containment = { };
        cuts = { };
      }
      {
        n = {
          members = [ member ];
          sources.host = src;
        };
      };
  applied =
    value:
    (a.instanceOf lcnf { } {
      aspect = "x";
      context.host = "h";
      sources.host = src;
    } value).entry;
  # what lists the parts, with `x` selected by nobody
  discovered =
    when: leaf:
    let
      tree = lazyTree when [ leaf ];
      facts = a.graphFacts lcnf tree;
    in
    {
      flatHasZ = verdict (a.flatten tree ? z);
      flatKeys = verdict (builtins.attrNames (a.flatten tree));
      nodes = verdict facts.nodes;
      sites = verdict facts.includeSitesOf;
      sitesOfZ = verdict facts.includeSitesOf.z;
      sitesOfX = verdict facts.includeSitesOf.x;
      minted = verdict (instancesOf tree "z").vertices;
      delivered = verdict (a.flatten tree).z.nixos;
    };
  listed' = {
    flatHasZ = "served";
    flatKeys = "served";
    nodes = "served";
    sites = "served";
    sitesOfZ = "served";
    sitesOfX = "served";
    minted = "served";
    delivered = "served";
  };
  # what reads `x`: its delivery where it is selected, the value `flatten` hands out, and a direct read
  taken =
    when: defs:
    let
      tree = lazyTree when defs;
      direct = applied tree.x;
    in
    {
      selected = verdict (map (v: v.entry.nixos) (builtins.attrValues (instancesOf tree "x").vertices));
      counted = verdict (builtins.attrNames (instancesOf tree "x").vertices);
      flatten = verdict (applied (a.flatten tree).x).nixos;
      good = verdict direct.nixos;
      bad = verdict (direct.q or null);
    };
  # `includeSitesOf.x` reads `x`'s content, and refuses a leaf that throws
  listedThrowing = listed' // {
    sites = "refused";
    sitesOfX = "refused";
  };
  refusedWhereRead = {
    selected = "refused";
    counted = "refused";
    flatten = "refused";
    good = "served";
    bad = "refused";
  };
  servedWhereRead = builtins.mapAttrs (_: _: "served") refusedWhereRead;
  both = f: {
    never = f unheld;
    fires = f has;
  };
  twice = v: {
    never = v;
    fires = v;
  };
  # by value, from a tree that is not the one read: `v` includes another tree's `x`
  foreign =
    when:
    let
      other = (lazyTree when [ { q = fault; } ]).x;
      tree =
        (mkSchemaEval (
          lcnf
          // {
            fixtureKeySemantics = { };
            modules = [
              { config.aspects.x = a.guard when { nixos.m = [ "g" ]; }; }
              {
                config.aspects.x = {
                  nixos.m = [ "p" ];
                }
                // {
                  q = fault;
                };
              }
              { config.aspects.v.includes = [ other ]; }
            ];
          }
        )).config.aspects;
    in
    {
      sites = map (s: s.kind) (a.graphFacts lcnf tree).includeSitesOf.v;
      minted = builtins.attrNames (instancesOf tree "v").vertices;
    };
  # ── a carrier taken by value keeps its judgement ──
  # `x` holds `leaf` beside a guard, and `mods` make other aspects out of `x`'s value.
  taking =
    when: leaf: mods:
    (mkSchemaEval (
      lcnf
      // {
        fixtureKeySemantics = { };
        modules = [
          { config.aspects.z.nixos.m = [ "healthy" ]; }
          { config.aspects.x = a.guard when { nixos.m = [ "g" ]; }; }
          {
            config.aspects.x = {
              nixos.m = [ "p" ];
            }
            // leaf;
          }
        ]
        ++ mods;
      }
    )).config.aspects;
  guarded = name: { config.aspects.${name} = a.guard has { nixos.m = [ "again" ]; }; };
  from =
    name: source: f:
    (
      { config, ... }:
      {
        config.aspects.${name} = f config.aspects.${source};
      }
    );
  # what reads the aspect `name`
  read' =
    name: tree:
    let
      direct = applied tree.${name};
    in
    {
      selected = verdict (map (v: v.entry.nixos) (builtins.attrValues (instancesOf tree name).vertices));
      good = verdict direct.nixos;
      bad = verdict (direct.q or null);
    };
  judged = {
    selected = "refused";
    good = "served";
    bad = "refused";
  };
  kept = builtins.mapAttrs (_: _: "served") judged;
  misplaced.q.next = "v";
in
{
  flake.tests.guard-plain-part = {
    test-an-alias-beside-a-guard-is-judged = {
      expr = both (
        when:
        read' "b" (
          taking when misplaced [
            (from "b" "x" (v: v))
            (guarded "b")
          ]
        )
      );
      expected = twice judged;
    };
    test-a-copy-beside-a-guard-is-judged = {
      expr = both (
        when:
        read' "b" (
          taking when misplaced [
            (from "b" "x" (v: v // { }))
            (guarded "b")
          ]
        )
      );
      expected = twice judged;
    };
    test-another-tree-s-aspect-beside-a-guard-is-judged = {
      expr = both (
        when:
        let
          other = (taking when misplaced [ ]).x;
        in
        read' "b" (
          taking when { } [
            { config.aspects.b = other; }
            (guarded "b")
          ]
        )
      );
      expected = twice judged;
    };
    test-a-chain-of-two-aliases-is-judged = {
      expr = both (
        when:
        read' "c" (
          taking when misplaced [
            (from "b" "x" (v: v))
            (guarded "b")
            (from "c" "b" (v: v))
            (guarded "c")
          ]
        )
      );
      expected = twice judged;
    };
    test-a-carried-leaf-that-lost-is-not-judged = {
      expr = both (
        when:
        read' "b" (
          taking when misplaced [
            (from "b" "x" (v: v))
            { config.aspects.b.q = genMerge.mkForce { nixos.m = [ "w" ]; }; }
          ]
        )
      );
      expected = twice kept;
    };
    test-a-carried-switched-off-leaf-is-not-judged = {
      expr = both (
        when:
        read' "b" (
          taking when { q = genMerge.mkIf false { next = "v"; }; } [
            (from "b" "x" (v: v))
            (guarded "b")
          ]
        )
      );
      expected = twice kept;
    };
    # parity, no wrong build: the merge drops the definition before the carrier is built
    test-an-alias-that-lost-is-not-judged = {
      expr = both (
        when:
        read' "b" (
          taking when misplaced [
            (from "b" "x" genMerge.mkDefault)
            (guarded "b")
          ]
        )
      );
      expected = twice kept;
    };
    test-an-unselected-alias-is-listed = {
      expr = both (
        when:
        let
          tree = taking when { q.next = fault; } [
            (from "b" "x" (v: v))
            (guarded "b")
          ];
          facts = a.graphFacts lcnf tree;
        in
        {
          flatKeys = verdict (builtins.attrNames (a.flatten tree));
          nodes = verdict facts.nodes;
          sites = verdict facts.includeSitesOf.b;
          minted = verdict (instancesOf tree "z").vertices;
        }
      );
      # `includeSitesOf.b` reads `b`'s content, and refuses a leaf that throws
      expected = twice {
        flatKeys = "served";
        nodes = "served";
        sites = "refused";
        minted = "served";
      };
    };
    # ── a fault stops only what asks for it ──
    test-unselected-raw-leaf-is-listed = {
      expr = both (when: discovered when { q = fault; });
      expected = twice listedThrowing;
    };
    test-unselected-nested-leaf-is-listed = {
      expr = both (when: discovered when { q.next = fault; });
      expected = twice listedThrowing;
    };
    test-unselected-switched-off-leaf-is-listed = {
      expr = both (when: discovered when { q = genMerge.mkIf false { next = fault; }; });
      expected = twice listedThrowing;
    };
    test-unselected-lost-leaf-is-listed = {
      expr = both (
        when:
        discovered when {
          q = genMerge.mkMerge [
            (genMerge.mkDefault fault)
            (genMerge.mkForce { nixos.m = [ "w" ]; })
          ];
        }
      );
      expected = twice listedThrowing;
    };
    test-unselected-description-is-listed = {
      expr = both (when: discovered when { description = fault; });
      expected = twice listed';
    };
    test-a-foreign-aspect-by-value-is-not-judged = {
      expr = both foreign;
      expected = twice {
        sites = [ "sealed" ];
        minted = [ ];
      };
    };
    # parity, no wrong build: with no judgement the fold forces the same key, and refuses it
    test-selected-raw-leaf-is-refused-where-read = {
      expr = both (when: taken when [ { q = fault; } ]);
      # the fold forces every key of what it delivers, with no judgement too
      expected = twice (refusedWhereRead // { good = "refused"; });
    };
    # counting the vertices reads no content
    test-selected-misplaced-leaf-is-refused-where-read = {
      expr = both (when: taken when [ { q.next = "v"; } ]);
      expected = twice (refusedWhereRead // { counted = "served"; });
    };
    # the bad key sits in a nested carrier nobody selects: what is delivered beside it does not read it
    test-a-bad-key-in-an-unselected-nested-part-is-served = {
      expr =
        let
          tree =
            (mkSchemaEval (
              lcnf
              // {
                fixtureKeySemantics = { };
                modules = [
                  {
                    config.aspects.x = {
                      nixos.m = [ "p" ];
                      deep = a.guard has { nixos.m = [ "d" ]; };
                    };
                  }
                  { config.aspects.x.deep.typo = "v"; }
                ];
              }
            )).config.aspects;
          flat = a.flatten tree;
        in
        {
          delivered = verdict flat.x.nixos;
          nodes = verdict (a.graphFacts lcnf tree).nodes;
          minted = verdict (instancesOf tree "x").vertices;
          nested = verdict (applied flat."x/deep").nixos;
        };
      expected = {
        delivered = "served";
        nodes = "served";
        minted = "served";
        nested = "refused";
      };
    };
    # ── nothing is read that nobody asked for ──
    test-a-throwing-description-is-not-read = {
      expr = both (when: taken when [ { description = fault; } ]);
      expected = twice servedWhereRead;
    };
    test-a-throwing-declared-key-below-a-part-is-not-read = {
      expr = both (when: taken when [ { q.nixos.boom = fault; } ]);
      expected = twice (servedWhereRead // { bad = "refused"; });
    };
    # ── the refusals, one arm of the judgement each ──
    test-closed-unknown-key = {
      expr = row closed typo [ (good // { typo = "v"; }) ];
      expected = refused;
    };
    test-closed-unknown-function = {
      expr = row closed typo [ (good // { typo = fn; }) ];
      expected = refused;
    };
    test-recursive-unknown-leaf = {
      expr = row recursive deepTypo [ (good // { deep.typo = "v"; }) ];
      expected = refused;
    };
    test-recursive-null = {
      expr = row recursive typo [ (good // { typo = null; }) ];
      expected = refused;
    };
    test-recursive-unknown-function = {
      expr = row recursive typo [ (good // { typo = fn; }) ];
      expected = refused;
    };
    test-listed-orphan-leaf = {
      expr = row listed deepTypo [ (good // { deep.typo = "v"; }) ];
      expected = refused;
    };
    test-open-orphan-leaf = {
      expr = row { } deepTypo [ (good // { deep.typo = "v"; }) ];
      expected = refusedWhereUsed;
    };
    test-open-orphan-leaf-at-a-nested-aspect = {
      expr = rowAt { } "x/sub" typo [ (good // { typo = "v"; }) ];
      expected = refusedWhereUsed;
    };
    test-open-orphan-leaf-under-a-property = {
      expr = row { } deepTypo [ (good // { deep.typo = genMerge.mkForce "v"; }) ];
      expected = refusedWhereUsed;
    };
    test-open-guard-below-an-undeclared-key = {
      expr = row { } [ "deep" ] [ (good // { deep = a.guard has { typo = "v"; }; }) ];
      expected = refusedWhereUsed;
    };
    # Alone the freeform slot reads a derivation as an aspect, so its leaves are refused. Beside a guard it is
    # carried whole: firing the aspect the walk hands out refuses it, and a direct read still gives it.
    test-open-derivation-below-an-undeclared-key = {
      expr = row { } deepTypo [
        (
          good
          // {
            deep.typo = {
              type = "derivation";
              name = "d";
              outPath = "/x";
            };
          }
        )
      ];
      expected = refusedWhereUsed // {
        fires = beside "refused" "served";
        never = beside "refused" "served";
      };
    };
    test-recursive-forced-leaf-beside-a-set = {
      expr = row recursive typo [
        (good // { typo = genMerge.mkForce "v"; })
        { typo.chan.any = "k"; }
      ];
      expected = refused;
    };
    test-closed-unknown-forced-function = {
      expr = row closed typo [ (good // { typo = genMerge.mkForce fn; }) ];
      expected = refused;
    };
    test-open-context-closure-below-an-undeclared-key = {
      expr = row { } [ "deep" ] [ (good // { deep = { host, ... }: { nixos = { }; }; }) ];
      expected = refusedWhereUsed;
    };
    # ── what is served alone is served beside a guard ──
    test-open-first-level-scalar = {
      expr = row { } typo [ (good // { typo = "v"; }) ];
      expected = served;
    };
    test-open-null-leaf = {
      expr = row { } deepTypo [ (good // { deep.typo = null; }) ];
      expected = served;
    };
    test-nested-aspect = {
      expr = row recursive deepTypo [ (good // { deep.nixos.m = [ "p" ]; }) ];
      expected = served;
    };
    test-guard-below-an-undeclared-key = {
      expr = row { } [ "deep" ] [ (good // { deep = a.guard has { nixos.m = [ "d" ]; }; }) ];
      expected = served;
    };
    test-a-leaf-that-lost-is-not-judged = {
      expr = row { } deepTypo [
        (good // { deep.typo = "v"; })
        { deep.typo = genMerge.mkForce null; }
      ];
      expected = served;
    };
    test-a-namespace-that-lost-is-not-judged = {
      expr = row { } deepTypo [
        (good // { deep.typo = "v"; })
        { deep = genMerge.mkForce { nixos.m = [ "w" ]; }; }
      ];
      expected = served;
    };
    test-a-function-beside-a-set-is-a-definition = {
      expr = row recursive typo [
        (good // { typo = { config, ... }: { description = "f"; }; })
        { typo.chan.any = "k"; }
      ];
      expected = served;
    };
    # So two values for one channel are a conflict, as two sets with them are. Beside a guard it is told where the key is
    # folded, and no module can write here, so the function keeps its own element there.
    test-a-function-and-a-set-with-one-channel-conflict = {
      expr =
        let
          r = row recursive typo [
            (good // { typo = fn; })
            { typo.chan.any = "k"; }
          ];
          twin = row recursive typo [
            (good // { typo.chan.any = "f"; })
            { typo.chan.any = "k"; }
          ];
        in
        {
          function = r.alone;
          set = twin.alone;
        };
      expected = {
        function = refused.alone // {
          nodes = "served";
          sites = "served";
          minted = "served";
        };
        set = refused.alone // {
          nodes = "served";
          sites = "served";
          minted = "served";
        };
      };
    };
    # Two strings at a first-level key: the aspect type joins them, so the aspect is served. A direct
    # read of the key beside a guard is the content law's, which refuses the two as a conflict.
    test-two-leaves-the-type-accepts-are-served = {
      expr = row { } typo [
        (good // { typo = "a"; })
        { typo = "b"; }
      ];
      expected = served // {
        fires = all "served" "refused";
        never = all "served" "refused";
      };
    };
    test-two-leaves-the-type-refuses-are-refused = {
      expr = row { } typo [
        (good // { typo = 1; })
        { typo = 2; }
      ];
      expected = refusedWhereUsed;
    };
    # A typed aspect holding itself ends the judgement where it ends the walk.
    test-an-alias-holding-itself-is-a-node = {
      expr =
        let
          own =
            (mkSchemaEval {
              fixtureKeySemantics.chan.category = "channel";
              modules = [
                (
                  { config, ... }:
                  {
                    config.aspects.y = {
                      chan.any = "o";
                      loop = config.aspects.y;
                    };
                  }
                )
              ];
            }).config.aspects.y;
          r = row { } typo [ (good // { deep = own; }) ];
        in
        builtins.mapAttrs (_: c: c.nodes) r;
      expected = same "served";
    };
    test-switched-off-namespace = {
      expr = row { } deepTypo [ (good // { deep = genMerge.mkIf false { typo = "v"; }; }) ];
      expected = served;
    };
    test-declared-content-is-not-entered = {
      expr = row { } deepTypo [ (good // { deep.nixos.boom = throw "ENTERED"; }) ];
      expected = served;
    };
  };
}
