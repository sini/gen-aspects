# A SCOPE CUTS AT A PLACE INSIDE AN ASPECT, read off the relation. `cuts.h.kit = [ "pin" ]` says: at `h`, below
# `kit`, `pin` is not visited; nobody else's `kit` moves, and another way to `pin` stays open. The programs
# are `../fixtures/cuts-at-a-place.nix`; the refusals are `cuts.*` in `../tests-error.nix`.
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
  inherit (aspects) guard pred;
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
  programs = import ../fixtures/cuts-at-a-place.nix { inherit inc cut m; };
  rev =
    xs: builtins.genList (i: builtins.elemAt xs (builtins.length xs - 1 - i)) (builtins.length xs);
  words =
    xs:
    builtins.concatStringsSep " " (
      builtins.attrNames (
        builtins.listToAttrs (
          map (name: {
            inherit name;
            value = null;
          }) xs
        )
      )
    );
  marks =
    v:
    if builtins.isList v then
      builtins.concatMap marks v
    else if !(builtins.isAttrs v) then
      [ ]
    # a class function that takes what nobody supplies
    else if v ? __functor then
      marks (v {
        nobody = null;
      })
    else
      (v.marks or [ ]) ++ marks (v.imports or [ ]);

  run =
    p:
    let
      door = doorOver (p.fns or { });
      # the door of a program with a part that is minted last gives its result `pin` beside the class value
      ref =
        args:
        let
          r = door.ref args;
        in
        if (builtins.fromJSON args.id) ? nested then
          r
          // {
            right = r.right // {
              output = r.right.output // inc [ "pin" ];
            };
          }
        else
          r;
      cnf = {
        nodeKinds =
          if p.lastPart or false then
            {
              host = true;
              user = true;
              nobody = false;
            }
          else
            null;
        ref = if p.lastPart or false then ref else door.ref;
        providerPrefix = p.origin or [ ];
        keySemantics = {
          T.category = "class";
          without.category = "cut";
        };
      };
      tree =
        (mkSchemaEval (
          cnf
          // {
            modules = map (d: { config.aspects = d; }) [
              p.tree
              door.nodes
            ];
          }
        )).config.aspects;
      relationWith =
        cuts:
        aspects.instancesFor cnf tree
          {
            suppliers = {
              ${src "h"}.host = "h";
              ${src "ann"}.user = "ann";
              ${src "bob"}.user = "bob";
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
              sources.host = src "h";
            }) p.scopes
          );
      plain = relationWith { };
      at.reached = scope: aspect: plain.byNode.${scope}.reaches.${aspect};
      at.instances =
        scope: aspect: user:
        let
          row = plain.byNode.${scope};
        in
        builtins.filter (
          i:
          row.instantiates.${i} == [ aspect ]
          && (row.vertices.${i}.formals.user or null) == (if user == null then null else src user)
        ) (builtins.attrNames row.instantiates);
      relation = relationWith (p.cuts at);
      # What a scope has: its instances, and what the static includes that no cut stopped lead to.
      hasIn =
        r: n:
        let
          row = r.byNode.${n};
          stopped = place: target: builtins.elem target (r.cut.${n}.decided.${place} or [ ]);
          # the elements written at an element's places, itself among them, and the names listed there
          go =
            place: elem:
            builtins.foldl'
              (a: b: {
                elems = a.elems ++ b.elems;
                targets = a.targets ++ b.targets;
              })
              {
                elems = [ elem ];
                targets = [ ];
              }
              (
                builtins.genList (
                  i:
                  let
                    x = builtins.elemAt elem.includes i;
                  in
                  if builtins.isString x then
                    {
                      elems = [ ];
                      targets = if r.cut != null && stopped place x then [ ] else [ x ];
                    }
                  else if (x.__guard or false) == true then
                    {
                      elems = [ ];
                      targets = [ ];
                    }
                  else
                    go "${place}/includes/${toString i}" x
                ) (builtins.length (elem.includes or [ ]))
              );
          read = key: {
            inherit key;
            inherit (go key (row.vertices.${key}.entry or tree.${key})) elems targets;
          };
          isStatic = k: (tree.${k}.__guard or false) != true;
          seen = builtins.genericClosure {
            startSet = map read (
              builtins.filter (k: isStatic k && !(r.cut != null && stopped "" k)) p.scopes.${n}.members
              ++ builtins.attrNames row.instantiates
            );
            operator = x: map read (builtins.filter isStatic x.targets);
          };
        in
        words (builtins.concatMap (x: builtins.concatMap (e: marks (e.T or null)) x.elems) seen);
    in
    {
      inherit relation plain;
      facts = aspects.graphFacts cnf tree;
      ids = builtins.attrNames relation.instantiates;
      has = hasIn relation;
      hadIn = hasIn plain;
      stopped = n: relation.cut.${n}.decided;
      behind = n: relation.cut.${n}.pending;
    };
  bothOrders = read: f: [
    (read (f (xs: xs)))
    (read (f rev))
  ];
  refuses = v: !(builtins.tryEval (builtins.deepSeq v v)).success;

  kit = {
    tree = {
      kit =
        m "kit"
        // inc [
          "pin"
          "thread"
        ];
      pin = m "pin";
      thread = m "thread";
      other = m "other" // inc [ "pin" ];
    };
    scopes = {
      h.members = [ "kit" ];
      k.members = [ "kit" ];
    };
  };
  asks = cuts: run (kit // { cuts = _: cuts; });
  nowhere = "aspect-instance:${builtins.hashString "sha256" "nobody"}";
in
{
  flake.tests.cuts-at-a-place = {
    test-a-root-cut-can-stop-an-explicit-inline-member = {
      expr =
        let
          part = inc [ "x" ];
          program = {
            tree = {
              r = inc [
                part
                part
              ];
              x = m "x";
            };
            scopes.h.members = [ "r" ];
            cuts = _: { };
          };
          id = builtins.head (run program).facts.includesOf.r;
          atRoot = program // {
            scopes.h.members = [ id ];
          };
        in
        {
          uncut = refuses ((run atRoot).relation.byNode.h.vertices);
          unrelated = refuses ((run (atRoot // { cuts = _: { h = [ "x" ]; }; })).stopped "h");
          stopped = (run (atRoot // { cuts = _: { h = [ id ]; }; })).stopped "h" == { "" = [ id ]; };
          atThePlace = (run (program // { cuts = _: { h."r/includes/0" = [ "x" ]; }; })).stopped "h";
        };
      expected = {
        uncut = true;
        unrelated = true;
        stopped = true;
        atThePlace."r/includes/0" = [ "x" ];
      };
    };
    test-a-placed-guard-is-a-cut-target-even-when-unreached = {
      expr =
        let
          program = {
            tree = {
              r = inc [ (guard pred.always (inc [ "x" ])) ];
              x = m "x";
            };
            scopes.h.members = [ "r" ];
            cuts = _: { };
          };
          uncut = run program;
          id = builtins.head uncut.facts.includesOf.r;
          cutGuard = program // {
            cuts = _: { h = [ id ]; };
          };
        in
        {
          reached = uncut.relation.byNode.h.reaches.${id} != [ ];
          stopped = (run cutGuard).stopped "h" == { r = [ id ]; };
          idle = (run (cutGuard // { scopes.h.members = [ "x" ]; })).stopped "h";
        };
      expected = {
        reached = true;
        stopped = true;
        idle = { };
      };
    };
    test-each-program-in-both-orders = {
      expr = builtins.mapAttrs (
        _: f:
        bothOrders (
          p:
          let
            r = run p;
          in
          builtins.mapAttrs (n: _: r.has n) p.scopes
        ) f
      ) programs.rows;
      expected = builtins.mapAttrs (_: f: bothOrders (p: p.want) f) programs.rows;
    };
    # 16 cases for each kind of shared aspect: `pin` stays where a way without the cut is left, and neither
    # another name nor an instance moves.
    test-a-shared-aspect-in-several-places = {
      expr = builtins.mapAttrs (
        _: c:
        map
          (
            x:
            bothOrders (
              p:
              let
                r = run p;
                had = builtins.filter builtins.isString (builtins.split " " (r.hadIn "h"));
              in
              {
                pin = builtins.elem "pin" (builtins.filter builtins.isString (builtins.split " " (r.has "h")));
                the-rest = r.has "h" == words had || r.has "h" == words (builtins.filter (n: n != "pin") had);
                had-it = builtins.elem "pin" had;
                ids = r.ids == builtins.attrNames r.plain.instantiates;
              }
            ) (programs.sharedProgram c x)
          )
          [
            "s"
            "f"
            "g"
          ]
      ) programs.shared;
      expected = builtins.mapAttrs (
        _: c:
        let
          each = {
            pin = c.keeps;
            the-rest = true;
            had-it = true;
            ids = true;
          };
        in
        builtins.genList (_: [
          each
          each
        ]) 3
      ) programs.shared;
    };
    test-two-scopes-of-one-host-share-the-function = {
      expr =
        let
          r = run (programs.rows.two-scopes-cut-above-the-function (xs: xs));
        in
        {
          instances = builtins.length r.ids;
          each-scopes = map (n: builtins.attrNames r.relation.byNode.${n}.instantiates == r.ids) [
            "h"
            "k"
          ];
          stopped = map (n: builtins.length (builtins.attrNames (r.stopped n))) [
            "h"
            "k"
          ];
        };
      expected = {
        instances = 1;
        each-scopes = [
          true
          true
        ];
        stopped = [
          1
          0
        ];
      };
    };
    # The place a cut is written for is the place the relation publishes.
    test-the-stopped-place-is-the-place-that-was-named = {
      expr = {
        an-aspect = (asks { h.kit = [ "pin" ]; }).stopped "h";
        inline =
          (run {
            tree = kit.tree // {
              kit = inc [
                "thread"
                (inc [ "pin" ])
              ];
            };
            scopes.h.members = [ "kit" ];
            cuts = _: { h."kit/includes/1" = [ "pin" ]; };
          }).stopped
            "h";
        the-scope = (asks { h."" = [ "kit" ]; }).stopped "h";
      };
      expected = {
        an-aspect.kit = [ "pin" ];
        inline."kit/includes/1" = [ "pin" ];
        the-scope."" = [ "kit" ];
      };
    };
    # Under an origin an aspect's own id can end as a position does.
    test-an-aspect-whose-id-ends-as-a-position-does = {
      expr =
        let
          with' =
            place:
            (run {
              origin = [ "north" ];
              tree = {
                inherit (kit.tree) pin;
                includes."0".includes = [
                  "pin"
                  (inc [ "pin" ])
                ];
              };
              scopes.h.members = [ "north/includes/0" ];
              cuts = _: { h.${place} = [ "north/pin" ]; };
            }).stopped
              "h";
        in
        {
          itself = with' "north/includes/0";
          inside = with' "north/includes/0/includes/1";
        };
      expected = {
        itself = {
          "north/includes/0" = [ "north/pin" ];
          "north/includes/0/includes/1" = [ "north/pin" ];
        };
        inside."north/includes/0/includes/1" = [ "north/pin" ];
      };
    };
    # A list is the scope itself alone, and an empty map is nothing.
    test-a-list-means-the-scope-itself = {
      expr =
        let
          read = r: {
            inherit (r.relation)
              cut
              reaches
              nestedAt
              instantiates
              ;
          };
          same = a: b: read (asks a) == read (asks b);
        in
        {
          a-list = same { h = [ "pin" ]; } { h."" = [ "pin" ]; };
          an-empty-list = same { h = [ ]; } { h = { }; };
          the-control = same { h = [ "pin" ]; } { h.kit = [ "kit" ]; };
        };
      expected = {
        a-list = true;
        an-empty-list = true;
        the-control = false;
      };
    };
    test-what-no-visit-reaches-is-not-read = {
      expr =
        let
          loud = throw "opened";
        in
        {
          # a list at a place this scope does not visit
          an-unvisited-place =
            (asks {
              h = {
                kit = [ "pin" ];
                other = loud;
              };
            }).has
              "h";
          # a position it would not have is refused where the element is visited, and not before
          an-unvisited-position =
            (asks {
              h = {
                kit = [ "pin" ];
                "other/includes/9" = [ "pin" ];
              };
            }).has
              "h";
          a-peers-map =
            (asks {
              h.kit = [ "pin" ];
              k = loud;
            }).has
              "h";
          a-peers-wrong-place =
            (asks {
              h.kit = [ "pin" ];
              k.kitt = [ "pin" ];
            }).has
              "h";
          the-control-refuses = refuses ((asks { k = loud; }).has "k");
          # behind the cut at a place nothing is asked: neither the condition nor the function
          behind-it =
            let
              r = run {
                tree = kit.tree // {
                  kit =
                    m "kit"
                    // inc [
                      "wait"
                      "bang"
                      "thread"
                    ];
                  wait = guard (pred.has "home") (m "wait");
                };
                fns.bang = { host, ... }: throw "applied";
                scopes.h.members = [ "kit" ];
                cuts = _: {
                  h.kit = [
                    "wait"
                    "bang"
                  ];
                };
              };
            in
            {
              has = r.has "h";
              undecided = r.relation.byNode.h.undecided.reaches;
            };
        };
      expected = {
        an-unvisited-place = "kit thread";
        an-unvisited-position = "kit thread";
        a-peers-map = "kit thread";
        a-peers-wrong-place = "kit thread";
        the-control-refuses = true;
        behind-it = {
          has = "kit thread";
          undecided = { };
        };
      };
    };
    # Nobody can tell a stale id from one of another scope: nothing stands there, so nothing is cut. The check a
    # caller has is the relation's own list.
    test-an-instance-that-is-not-reached-cuts-nothing = {
      expr =
        let
          r = asks { h.${nowhere} = [ "pin" ]; };
        in
        {
          has = r.has "h";
          listed = r.relation.byNode.h.instantiates ? ${nowhere};
        };
      expected = {
        has = "kit pin thread";
        listed = false;
      };
    };
    # One aspect can stand in several instances, and a cut at one leaves what the others bring.
    test-a-cut-at-one-of-several-instances = {
      expr =
        let
          with' =
            users:
            let
              p = programs.rows.every-users-instance (xs: xs);
            in
            (run (
              p
              // {
                cuts = at: {
                  h = builtins.listToAttrs (
                    map (name: {
                      inherit name;
                      value = [ "pin" ];
                    }) (builtins.concatMap (at.instances "h" "f") users)
                  );
                };
              }
            )).has
              "h";
        in
        {
          none = with' [ ];
          one = with' [ "bob" ];
          each = with' [
            "ann"
            "bob"
          ];
        };
      expected = {
        none = "f pin thread";
        one = "f pin thread";
        each = "f thread";
      };
    };
    # What is behind a guard that nothing decided is held back by a cut at the place that lists the guard, and by
    # one at a static element behind it; `f` is a function on the way.
    test-a-place-on-the-way-to-what-is-undecided = {
      expr =
        let
          with' =
            cuts:
            (run {
              tree = kit.tree // {
                kit = m "kit" // inc [ "f" ];
                wait = guard (pred.has "home") (m "wait" // inc [ "other" ]);
              };
              fns.f = { host, ... }: m "f" // inc [ "wait" ];
              scopes.h.members = [ "kit" ];
              cuts = at: { h = cuts at; };
            }).behind
              "h";
        in
        {
          above = with' (_: {
            kit = [ "pin" ];
          });
          at-the-function = with' (at: {
            ${builtins.head (at.instances "h" "f" null)} = [ "pin" ];
          });
          below = with' (_: {
            other = [ "pin" ];
          });
          elsewhere = with' (_: {
            thread = [ "pin" ];
          });
        };
      expected = {
        above.other = [ "pin" ];
        at-the-function.other = [ "pin" ];
        below.other = [ "pin" ];
        elsewhere = { };
      };
    };
  };
}
