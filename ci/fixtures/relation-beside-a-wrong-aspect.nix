# THE INSTANCE RELATION WHERE DESK d USES A WRONG ASPECT AND DESK o DOES NOT. `read how what` gives what each reader of the
# relation has of it: `how` is who wrote the mistake, beside which guard, and `what` the mistake. Whether what an aspect says
# stands is asked where the relation gives an entry out (lib/instance.nix `vertices`), and nowhere before, so every reader of an
# entry is a witness of that one place. A program that ends an evaluation uncatchably is asked by
# ci/fixtures/process-wrong-aspect.nix.
{
  aspects,
  genIdentity,
  genMerge,
  mkSchemaEval,
  ...
}:
let
  inherit (aspects) guard pred;
  inherit (builtins)
    attrNames
    concatMap
    head
    length
    mapAttrs
    tryEval
    deepSeq
    ;
  m = x: { T.marks = [ x ]; };
  f = v: { lib, ... }: v;
  on = guard (pred.has "desk");
  forPens = guard (pred.has "pen");
  listed = m "G" // {
    includes = [ "y" ];
  };
  mistakes = {
    none = { };
    typo.X.marks = [ "lost" ];
    typo-below.sub.X.marks = [ "lost" ];
    throws.sub.a = throw "a value that nobody reads";
    # what no `tryEval` catches: asked in a process of its own
    misses.sub.a = { }.nope;
    misses-in-a-function.sub = { config, ... }: { a = config.nope; };
  };
  written = {
    function = w: [
      (on (m "G"))
      (f (m "r" // w))
    ];
    set = w: [
      (on (m "G"))
      (m "r" // w)
    ];
    function-beside-a-list = w: [
      (on listed)
      (f (m "r" // w))
    ];
    set-beside-a-list = w: [
      (on listed)
      (m "r" // w)
    ];
    function-for-pens = w: [
      (forPens (m "G"))
      (f (m "r" // w))
    ];
    set-for-pens = w: [
      (forPens (m "G"))
      (m "r" // w)
    ];
    # the mistake stands alone, and the guard says nothing of a class
    function-alone = w: [
      (on { })
      (f w)
    ];
    set-alone = w: [
      (on { })
      w
    ];
    both = w: [
      (on listed)
      (f (m "r" // w))
      (m "p" // w)
    ];
  };
  id = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
  kinds = {
    d = "desk";
    o = "desk";
    p = "pen";
  };
  cnf = {
    nodeKinds = [
      "desk"
      "pen"
    ];
    keySemantics.T.category = "class";
    keySemantics.without.category = "cut";
  };
  # `cuts`: what desk d does not visit
  make =
    { cuts, through }:
    defs:
    let
      values =
        (mkSchemaEval (
          cnf
          // {
            modules = map (x: { config.aspects.x = x; }) defs ++ [
              {
                config.aspects = {
                  y = m "y";
                  z = m "z";
                  top.includes = [
                    "x"
                    "z"
                  ];
                };
              }
            ];
          }
        )).config.aspects;
      desk.desk = id "d";
      members = if through then [ "top" ] else [ "x" ];
    in
    {
      inherit values;
      relation =
        aspects.instancesFor cnf values
          {
            suppliers = builtins.listToAttrs (
              map (n: {
                name = id n;
                value.${kinds.${n}} = n;
              }) (attrNames kinds)
            );
            containment = mapAttrs (n: key: {
              inherit key;
              parent = if n == "p" then "d" else null;
              identity = id n;
              marked = false;
              bindings = { };
            }) kinds;
            inherit cuts;
          }
          {
            d = {
              inherit members;
              sources = desk;
            };
            p = {
              inherit members;
              sources = desk // {
                pen = id "p";
              };
            };
            o = {
              members = [ "y" ];
              sources.desk = id "o";
            };
          };
    };
  caught =
    v:
    let
      r = tryEval (deepSeq v true);
    in
    if r.success then "served" else "refused";
  marksOf =
    v:
    (genMerge.evalModuleTree { } [
      {
        options.marks = genMerge.mkOption {
          type = genMerge.types.listOf genMerge.types.str;
          default = [ ];
        };
      }
      # a class that nobody wrote
      (if v == null then { } else v)
    ]).config.marks;
  fleet = [
    "instantiates"
    "nestedAt"
    "outranked"
    "reaches"
    "vertices"
  ];
in
rec {
  ways = attrNames written;
  tree =
    {
      cuts ? { },
      through ? false,
    }:
    how: what: make { inherit cuts through; } (written.${how} mistakes.${what});
  # the five fields that ask every receiver: their names, and what they say of desk o
  fields =
    { relation, ... }:
    map (k: {
      names = attrNames relation.${k};
      of-o = relation.${k}.o or null;
    }) fleet;
  # every reader of an entry, each alone
  readers =
    { values, relation }:
    let
      ours = builtins.filter (v: relation.instantiates.${v} == [ "x" ]) (attrNames relation.instantiates);
      entries = map (v: relation.vertices.${v}.entry) ours;
      wid = {
        context = {
          desk = "d";
          pen = "p";
        };
        sources = {
          desk = id "d";
          pen = id "p";
        };
      };
      byHand = aspects.mkGuardVocab cnf;
      fired = (aspects.flatten values).x;
    in
    {
      an-entry-s-names = map attrNames entries;
      a-class = map (e: marksOf (e.T or { })) entries;
      a-list = map (e: length (e.includes or [ ])) entries;
      a-key-that-is-not-there = map (e: e ? nowhere) entries;
      a-row = map (v: attrNames v.entry) (builtins.attrValues relation.byNode.d.vertices);
      a-row-of-a-pen = map (v: attrNames v.entry) (builtins.attrValues relation.byNode.p.vertices);
      a-row-s-sites = mapAttrs (_: length) relation.byNode.d.sites;
      the-sites-of-an-instance = map (
        v: length (aspects.includeSitesOfInstance cnf values relation v)
      ) ours;
      a-copy-made-of-it = marksOf (((head entries) // { description = "mine"; }).T or { });
      fired-by-hand = attrNames (byHand.applyGuard wid.context fired);
      fired-in-a-scope = attrNames (byHand.applyGuardWith (wid // { scope = { }; }) fired);
      one-instance = attrNames (aspects.instanceOf cnf { } (wid // { aspect = "x"; }) fired).entry;
    };
  # what stands beside an entry is known without it
  beside =
    { relation, ... }:
    concatMap (v: [
      (attrNames v.formals)
      v.scope
      (v.parts or null)
    ]) (builtins.attrValues relation.vertices);
  content-of =
    n:
    { relation, ... }:
    map (v: marksOf (v.entry.T or { })) (builtins.attrValues relation.byNode.${n}.vertices);
  inherit caught marksOf;
}
