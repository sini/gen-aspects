{
  aspects,
  genMerge,
  genAlgebra,
  genIdentity,
  ...
}:
let
  A = aspects;
  t = (genAlgebra.term genIdentity.hashIdentity).term;
  cnf = {
    elementSemantics.conditional = { };
    nodeKinds = [ "host" ];
  };
  id = n: "entity:" + builtins.hashString "sha256" n;
  request = {
    entity = id "host";
    aspect = "leaf";
    negative = false;
    view = "contained";
  };
  guard = A.guard (A.pred.eq [ "answer" ] true) { includes = [ "leaf" ]; };
  envelop = A.includeElement cnf.elementSemantics "conditional";
  site = envelop { inherit request guard; };
  tree =
    (genMerge.evalModuleTree { } [
      { options.aspects = (A.mkAspectSchema cnf).mkAspectOption { }; }
      {
        config.aspects = {
          leaf.description = "leaf";
          source.includes = [
            site
            "inner"
          ];
          inner = A.guard (A.pred.has "host") (t.lit { includes = [ site ]; });
          malformed.includes = [ (envelop { inherit guard; }) ];
          body.includes = [
            (envelop {
              inherit request;
              guard = guard // {
                body = {
                  value = 1;
                };
              };
            })
          ];
          poison = A.guard (A.pred.eq [ "host" "enabled" ] true) { includes = [ ]; };
        };
      }
    ]).config.aspects;
  env = {
    suppliers = {
      ${id "host"}.host = { };
      ${id "other"}.host = throw "unrelated receiver";
    };
    containment = { };
  };
  one = {
    members = [ "source" ];
    sources.host = id "host";
  };
  rows = {
    inherit one;
    two = one;
    other = {
      members = [ "poison" ];
      sources.host = id "other";
    };
  };
  plan = A.instancesFor cnf tree (
    env
    // {
      placement = {
        local = [ "one" ];
        both = [
          "one"
          "two"
        ];
        bad = [ "missing" ];
        unrelated = [ "other" ];
      };
    }
  ) rows;
  single = A.instancesFor cnf tree env { inherit one; };
  fire = builtins.head plan.placed.one.inner;
  direct = builtins.head plan.facts.includeSitesOf.source;
  applied = builtins.head plan.placedById.one.${fire.id}.sites;
  read = s: {
    inherit (s)
      tag
      pos
      request
      bodySites
      ;
  };
  expected = {
    tag = "conditional";
    pos = [ 0 ];
    inherit request;
    bodySites = [
      {
        kind = "local";
        target = "leaf";
      }
    ];
  };
  refuses = x: !(builtins.tryEval (builtins.deepSeq x true)).success;
in
{
  flake.tests.instance-placement = {
    test-positioned-declaration-and-return = {
      expr = map read [
        direct
        applied
      ];
      expected = [
        expected
        expected
      ];
    };
    test-selected-and-combined = {
      expr = [
        plan.views.local.reaches
        plan.views.both.reaches
        (builtins.attrNames plan.views.both.vertices)
        (builtins.head plan.placed.two.inner).formals
      ];
      expected = [
        single.reaches
        (single.reaches // { two = single.reaches.one; })
        (builtins.attrNames single.vertices)
        one.sources
      ];
    };
    test-reached-refusals = {
      expr = map refuses [
        plan.views.bad
        plan.views.unrelated.reaches
        (builtins.head plan.facts.includeSitesOf.malformed).request
        (builtins.head plan.facts.includeSitesOf.body).bodySites
      ];
      expected = [
        true
        true
        true
        true
      ];
    };
  };
}
