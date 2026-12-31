# A FUNCTION IN A PLAIN ASPECT'S LIST, REACHED THROUGH AN INSTANCE, read off the relation. Where a way of the
# scope's own leads to it, the scope decides it; where only an instance does that received what the scope does not
# hold, it stays undecided for whom it stands. The programs are `../fixtures/own-ways.nix`.
{
  aspects,
  genAlgebra,
  genIdentity,
  mkSchemaEval,
  ...
}:
let
  doorOver = import ../fixtures/closure-door.nix {
    inherit aspects;
    T = genAlgebra.term genIdentity.hashIdentity;
  };
  inherit (builtins)
    attrNames
    concatMap
    elem
    filter
    ;
  src = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
  entity = parent: key: n: {
    inherit parent key;
    identity = src n;
    marked = false;
    bindings = { };
  };
  inc = includes: { inherit includes; };
  cut = without: { inherit without; };
  m = n: { T.marks = [ n ]; };
  programs = import ../fixtures/own-ways.nix {
    inherit inc cut m;
    undecided = aspects.guard (aspects.pred.has "someone");
    off = aspects.guard (aspects.pred.not (aspects.pred.has "host"));
    on = aspects.guard (aspects.pred.has "host");
    inList = a: "${a}/includes/[\"a:2\",\"aspects\",\"${a}\",\"includes\",0]";
  };
  rev =
    xs: builtins.genList (i: builtins.elemAt xs (builtins.length xs - 1 - i)) (builtins.length xs);
  set =
    xs:
    builtins.listToAttrs (
      map (name: {
        inherit name;
        value = null;
      }) xs
    );
  words = xs: builtins.concatStringsSep " " (attrNames (set xs));
  indexed =
    f: xs: builtins.concatLists (builtins.genList (i: f i (builtins.elemAt xs i)) (builtins.length xs));

  run =
    keyed: p:
    let
      lowered = programs.lower doorOver p;
      door = doorOver (p.fns // lowered.closures);
      cnf = {
        nodeKinds = null;
        inherit (door) ref;
        keySemantics = {
          T.category = "class";
        }
        // (if keyed then { without.category = "cut"; } else { });
      };
      tree =
        (mkSchemaEval (
          cnf
          // {
            modules = map (d: { config.aspects = d; }) [
              lowered.tree
              (builtins.intersectAttrs p.fns door.nodes)
            ];
          }
        )).config.aspects;
      facts = aspects.graphFacts cnf tree;
      relationWith =
        cuts:
        aspects.instancesFor cnf tree
          {
            suppliers = {
              ${src "h"}.host = p.values.host or "h";
              ${src "ann"}.user = p.values.user or "ann";
              ${src "bob"}.user = p.values.user or "bob";
            };
            containment = {
              h = entity null "host" "h";
              ann = entity "h" "user" "ann";
              bob = entity "h" "user" "bob";
            };
            inherit cuts;
          }
          (
            builtins.mapAttrs (_: s: {
              inherit (s) members;
              sources = {
                host = src "h";
              }
              // (if s.user or false then { user = src "ann"; } else { });
            }) p.scopes
          );
      at =
        aspect: user:
        let
          row = (relationWith { }).byNode.h;
          inList = "${aspect}/includes/";
        in
        filter (
          i:
          let
            of = builtins.head row.instantiates.${i};
          in
          (of == aspect || builtins.substring 0 (builtins.stringLength inList) of == inList)
          && (row.vertices.${i}.formals.user or null) == (if user == null then null else src user)
        ) (attrNames row.instantiates);
      relation = relationWith ((p.cuts or (_: { })) at);
      # What a reader of the relation finds at `n`: a plain aspect's includes are read at the scope, an
      # instance's in `nestedAt`, and an include the relation says nothing of is a refusal.
      has =
        n:
        let
          row = relation.byNode.${n};
          stopped =
            place: target: relation.cut != null && elem target (relation.cut.${n}.decided.${place} or [ ]);
          targets =
            place: sites:
            indexed (
              i: s:
              if s.kind == "content" then
                targets "${place}/includes/${toString i}" s.sites
              else if s.kind == "local" && !(s.part or false) && !(stopped place s.target) then
                [ s.target ]
              else
                [ ]
            ) sites;
          classMarks = c: (c.marks or [ ]) ++ concatMap classMarks (c.imports or [ ]);
          marks =
            v:
            classMarks (v.T or { })
            ++ concatMap (x: if builtins.isAttrs x && !(x.__guard or false) then marks x else [ ]) (
              v.includes or [ ]
            );
          isStatic = k: tree ? ${k} && !(tree.${k}.__guard or false);
          fire =
            edges: declined: undecided: k:
            if edges ? ${k} then
              edges.${k}
            else if elem k declined then
              [ ]
            else if undecided ? ${k} then
              [ "REFUSED ${builtins.elemAt (builtins.split ": " undecided.${k}) 2}" ]
            else
              [ "REFUSED sealed" ];
          atScope = fire row.reaches row.declined.reaches row.undecided.reaches;
          isRefusal = k: builtins.substring 0 7 k == "REFUSED";
          keys = map (key: {
            inherit key;
          });
          seen = map (x: x.key) (
            builtins.genericClosure {
              startSet = keys (
                concatMap (
                  k:
                  if stopped "" k then
                    [ ]
                  else if isStatic k then
                    [ k ]
                  else
                    atScope k
                ) p.scopes.${n}.members
              );
              operator =
                { key }:
                let
                  sites = targets key (row.sites.${key} or facts.includeSitesOf.${key});
                  led = builtins.partition isStatic sites;
                  nested = row.nestedAt.${key};
                  own = builtins.head row.instantiates.${key};
                in
                if isRefusal key then
                  [ ]
                else if isStatic key then
                  keys (led.right ++ concatMap atScope led.wrong)
                else
                  keys (
                    led.right
                    ++ concatMap (fire nested row.declined.nestedAt.${key} row.undecided.nestedAt.${key}) led.wrong
                    # its inner functions are instances of its own aspect
                    ++ nested.${own} or [ ]
                  );
            }
          );
          refused = filter isRefusal seen;
        in
        words (
          if refused != [ ] then
            refused
          else
            concatMap (k: marks (if isStatic k then tree.${k} else row.vertices.${k}.entry)) seen
        );
    in
    {
      inherit relation;
      has = builtins.mapAttrs (n: _: has n) p.scopes;
      row = relation.byNode.h;
    };
  inBothOrders =
    f:
    builtins.mapAttrs (
      _: p: [
        (f (p (xs: xs)))
        (f (p rev))
      ]
    );
  served = keyed: inBothOrders (p: (run keyed p).has);
  wanted = inBothOrders (p: p.want);
  asWritten = f: f (xs: xs);
  tried =
    x:
    let
      r = builtins.tryEval (builtins.deepSeq x x);
    in
    if r.success then r.value else "THROWS";
  # the program of `x`, with other aspects
  over =
    p: tree: fns:
    p
    // {
      tree = p.tree // tree;
      fns = p.fns // fns;
    };
  unlike = asWritten programs.plain.x;
  onlyReason =
    p: builtins.concatStringsSep "" (builtins.attrValues (run true p).row.undecided.reaches);
  uncovered =
    { by, brings }:
    "gen-aspects.instancesFor (node 'h'): function-uncovered: the function at 'rel/includes/[\"a:2\",\"aspects\",\"rel\",\"includes\",0]' is reached on a way of this node's own, and also below an instance that received what the node does not hold, where other aspects are cut. It is decided for the node, and ${by}. Cut '${brings}' on both ways, or include it where the node's own way reaches it.";
  below = "k/includes/[\"a:2\",\"aspects\",\"k\",\"includes\",0]";
  # the reasons with the ids of instances taken out
  idless =
    t:
    builtins.concatStringsSep "<instance>" (
      filter builtins.isString (builtins.split "aspect-instance:[0-9a-f]{64}" t)
    );
in
{
  flake.tests.own-ways = {
    test-each-way-without-a-cut-key = {
      expr = served false programs.ways;
      expected = wanted programs.ways;
    };
    test-each-way-with-a-cut-key-nobody-uses = {
      expr = served true programs.ways;
      expected = wanted programs.ways;
    };
    test-unlike-cuts-where-the-own-way-is-a-plain-aspect = {
      expr = served true programs.plain;
      expected = wanted programs.plain;
    };
    test-unlike-cuts-where-the-own-way-is-a-function = {
      expr = served true programs.function;
      expected = wanted programs.function;
    };
    test-unlike-cuts-handed-at-places = {
      expr = served true programs.places;
      expected = wanted programs.places;
    };
    # An uncovered function is in none of the edges, is not said to be off, and has its reason.
    test-an-uncovered-function-leaves-what-the-relation-lists = {
      expr =
        let
          r = (run true unlike).row;
          named = builtins.attrValues r.undecided.reaches;
        in
        {
          reaches = attrNames r.reaches;
          nested = builtins.concatLists (map attrNames (builtins.attrValues r.nestedAt));
          declined = r.declined.reaches;
          reasons = builtins.length named;
          # one whose condition is false is said to be off, and nothing else
          off =
            let
              row = (run true (asWritten programs.ways.a-condition-nobody-meets)).row;
            in
            [
              (builtins.length row.declined.reaches)
              row.undecided.reaches
            ];
        };
      expected = {
        reaches = [ "foreign" ];
        nested = [ ];
        declined = [ ];
        reasons = 1;
        off = [
          1
          { }
        ];
      };
    };
    test-the-reasons = {
      expr = {
        a-plain-aspect = idless (onlyReason unlike);
        a-function-nothing-decides = idless (onlyReason (asWritten programs.plain.x-is-undecided));
        a-function-in-a-list = idless (onlyReason (asWritten programs.plain.a-function-in-a-list));
        a-function-in-a-list-nothing-decides = idless (
          onlyReason (asWritten programs.plain.a-function-in-a-list-nothing-decides)
        );
        an-inner-function = idless (onlyReason (asWritten programs.plain.an-inner-function-for-one-user));
        undecided = onlyReason (asWritten programs.ways.undecided);
      };
      expected = {
        a-plain-aspect = uncovered {
          by = "'x', included at '<instance>', would be missing, since only the other way brings it";
          brings = "x";
        };
        a-function-nothing-decides = uncovered {
          by = "'x', included at '<instance>', is reached on the other way alone, where nothing decides its condition";
          brings = "x";
        };
        a-function-in-a-list = uncovered {
          by = "'${below}', included at 'k', would be missing, since only the other way brings it";
          brings = below;
        };
        a-function-in-a-list-nothing-decides = uncovered {
          by = "'${below}', included at 'k', is reached on the other way alone, where nothing decides its condition";
          brings = below;
        };
        an-inner-function = uncovered {
          by = "the function at '<instance>/includes/0', inside 'y', would be missing, since only the other way brings it";
          brings = "y";
        };
        undecided = "gen-aspects.instancesFor (node 'h'): function-undecided: no condition decides the function at 'w/includes/[\"a:2\",\"aspects\",\"w\",\"includes\",0]', which is reached through an instance that received only what this node holds: it tests `someone`, and no entry of `suppliers` supplies what decides it. Correct a misspelt name, or supply the one left out.";
      };
    };
    # What a cut stops behind a function that nothing decides is published (`pending`), on the scope's own way to it.
    # With a second way that does not cut, it is not: a question about `x` stays open there.
    test-what-is-stopped-behind-an-undecided-function = {
      expr =
        let
          leads = aspects.guard (aspects.pred.has "someone") (m "r" // inc [ "x" ]);
          known = aspects.guard (aspects.pred.has "host") (m "r" // inc [ "x" ]);
          behind =
            p: builtins.attrValues (run true (over p { rel = inc [ leads ]; } { })).relation.cut.h.pending;
          alone = f: f (xs: xs) // { scopes.h.members = [ "cutter" ]; };
        in
        {
          plain = behind (alone programs.plain.x);
          function = behind (alone programs.function.x);
          uncovered =
            builtins.attrValues
              (run true (over unlike { rel = inc [ known ]; } { })).relation.cut.h.pending;
        };
      expected = {
        plain = [ [ "x" ] ];
        function = [ [ "x" ] ];
        uncovered = [ ];
      };
    };
    # Whose a way is, is read off the sources: no value, no body and no class content is opened for it. The body of
    # a function that the scope decides is opened, as below a plain aspect. The number of aspects with an edge at the
    # scope, without a cut key and with one: a foreign way adds none for the function.
    test-what-the-question-does-not-open = {
      expr =
        let
          boom = throw "opened";
          edges = p: keyed: tried (builtins.length (attrNames (run keyed p).row.reaches));
          each =
            way: p:
            map (edges p) [
              false
              true
            ];
          poisoned =
            f:
            let
              p = asWritten f;
              body = { host, ... }: boom;
              class = { host, ... }: { T = boom; };
            in
            builtins.mapAttrs each {
              host = p // {
                values.host = boom;
              };
              user = p // {
                values.user = boom;
              };
              body = over p {
                plain = inc [ body ];
                each = inc [ body ];
              } { };
              class = over p {
                plain = inc [ class ];
                each = inc [ class ];
              } { };
              plain-class = over p {
                plain = p.tree.plain // {
                  T = boom;
                };
                each = p.tree.each // {
                  T = boom;
                };
              } { };
              unreached = over p { nobody = inc [ body ]; } { };
            };
        in
        {
          own = poisoned programs.ways.below-one;
          foreign = poisoned programs.ways.below-a-user;
        };
      expected =
        let
          each = n: [
            n
            n
          ];
          all = n: {
            host = each n;
            user = each n;
            body = each n;
            class = each n;
            plain-class = each n;
            unreached = each n;
          };
        in
        {
          own = all 2 // {
            body = each "THROWS";
          };
          foreign = all 1;
        };
    };
    # An aspect names what it cuts, and a function in a list has no name: its id is refused there, never ignored.
    test-an-aspect-cannot-cut-a-function-in-a-list-by-its-id = {
      expr = tried (
        attrNames (run true (over unlike { cutter = cut [ below ] // inc [ "rel" ]; } { })).row.reaches
      );
      expected = "THROWS";
    };
    # `x` stands nowhere uncut, so the scope opened neither its cuts nor what stands below it, nor does the question.
    test-the-cuts-of-what-is-lost-stay-closed = {
      expr = tried (
        builtins.length (
          builtins.attrValues
            (run true (
              over unlike {
                x = m "x" // {
                  without = throw "opened";
                };
              } { }
            )).row.undecided.reaches
        )
      );
      expected = 1;
    };
    test-what-else-a-way-decides = {
      expr = served true programs.others;
      expected = wanted programs.others;
    };
  };
}
