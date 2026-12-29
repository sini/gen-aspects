# A plain definition beside a guard is judged as it is alone (lib/types.nix `remainderOf`, `judgePlain`).
# Each row reads the same definitions three ways: with no guard, beside a guard that fires, and beside one
# that does not. The readers of the whole aspect (`nodes`, `includeSitesOf`, `flatten`, `instancesFor`)
# refuse what they refuse with no guard there; a direct read refuses the bad key and serves the good one.
# The row's three columns are one expected record, so no column can pass by itself. The messages are pinned
# on the error plane (`ci/tests-error.nix`, `guard-plain-part`).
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
  refused = same (all "refused" "refused");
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
in
{
  flake.tests.guard-plain-part = {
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
      expected = refused;
    };
    test-open-orphan-leaf-at-a-nested-aspect = {
      expr = rowAt { } "x/sub" typo [ (good // { typo = "v"; }) ];
      expected = refused;
    };
    test-open-orphan-leaf-under-a-property = {
      expr = row { } deepTypo [ (good // { deep.typo = genMerge.mkForce "v"; }) ];
      expected = refused;
    };
    test-open-guard-below-an-undeclared-key = {
      expr = row { } [ "deep" ] [ (good // { deep = a.guard has { typo = "v"; }; }) ];
      expected = refused;
    };
    # Alone the freeform slot reads a derivation as an aspect, so its leaves are refused. Beside a guard it is
    # carried whole: the readers of the whole aspect refuse it, and a direct read still gives it.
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
      expected = refused // {
        fires = all "refused" "served";
        never = all "refused" "served";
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
      expected = refused;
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
    test-a-function-beside-a-set-is-coerced = {
      expr = row recursive typo [
        (good // { typo = fn; })
        { typo.chan.any = "k"; }
      ];
      expected = served;
    };
    # Two strings at a first-level key: the aspect type joins them, so the walk serves the aspect. A direct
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
      expected = refused;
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
