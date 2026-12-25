# AN ASPECT OF SEVERAL DEFINITIONS IN THE INSTANCE RELATION. Each definition is resolved for whom it says, as a function defined once is: those that
# hold in the scope are one instance there, and one that holds only for entities below it is an instance for each of those. `h1` holds the users
# `ann` and `bob`, `ann` holds the dot `mail`; `h0` holds nobody.
{
  aspects,
  genMerge,
  mkSchemaEval,
  ...
}:
let
  inherit (aspects) guard pred;
  src = n: "entity:${builtins.hashString "sha256" n}";
  entities = {
    h0 = {
      key = "host";
      parent = null;
    };
    h1 = {
      key = "host";
      parent = null;
    };
    ann = {
      key = "user";
      parent = "h1";
    };
    bob = {
      key = "user";
      parent = "h1";
    };
    mail = {
      key = "dot";
      parent = "ann";
    };
  };
  nameOf = builtins.listToAttrs (
    map (n: {
      name = src n;
      value = n;
    }) (builtins.attrNames entities)
  );
  cnf = {
    nodeKinds = [
      "host"
      "user"
      "dot"
    ];
    keySemantics.nixos.category = "class";
  };
  mark = n: { nixos.marks = [ n ]; };
  has = ks: guard (pred.all (map pred.has ks));
  relationOf =
    defs:
    let
      values =
        (mkSchemaEval {
          inherit (cnf) nodeKinds keySemantics;
          modules = map (d: { config.aspects = d; }) defs;
        }).config.aspects;
      member = (aspects.graphFacts cnf values).nodeIdOf.main;
    in
    aspects.instancesFor cnf values
      {
        suppliers = builtins.listToAttrs (
          map (n: {
            name = src n;
            value.${entities.${n}.key} = n;
          }) (builtins.attrNames entities)
        );
        containment = builtins.mapAttrs (n: e: {
          inherit (e) parent key;
          identity = src n;
          marked = false;
          bindings = { };
        }) entities;
      }
      {
        h0 = {
          members = [ member ];
          sources.host = src "h0";
        };
        h1 = {
          members = [ member ];
          sources.host = src "h1";
        };
      };
  # what an instance was given, as names
  whom =
    r: i:
    builtins.concatStringsSep "+" (map (s: nameOf.${s}) (builtins.attrValues r.vertices.${i}.formals));
  sorted = builtins.sort builtins.lessThan;
  reached = r: builtins.mapAttrs (_: e: sorted (map (whom r) (e.main or [ ]))) r.reaches;
  main = map (main: {
    inherit main;
  });
in
{
  flake.tests.each-definition-is-for-whom-it-says = {
    # RED before: one instance at `h1`, for nobody
    test-one-for-the-users-beside-one-for-all = {
      expr = map (ds: reached (relationOf (main ds))) [
        [
          (has [ "user" ] (mark "k"))
          { }
        ]
        [
          (mark "p")
          (has [ "user" ] (mark "k"))
        ]
      ];
      expected = [
        {
          h0 = [ "" ];
          h1 = [
            ""
            "ann"
            "bob"
          ];
        }
        {
          h0 = [ "" ];
          h1 = [
            ""
            "ann"
            "bob"
          ];
        }
      ];
    };
    # Definitions for the same entities are one instance for each of those. Where nobody is, the aspect is declined, as a function defined once is.
    # RED before: an instance that holds nothing, which a reader could not read.
    test-two-for-the-users = {
      expr =
        let
          r = relationOf (main [
            (has [ "user" ] (mark "k"))
            (has [ "user" ] (mark "q"))
          ]);
        in
        {
          reached = reached r;
          declined = r.declined.reaches;
        };
      expected = {
        reached = {
          h0 = [ ];
          h1 = [
            "ann"
            "bob"
          ];
        };
        declined = {
          h0 = [ "main" ];
          h1 = [ ];
        };
      };
    };
    # one for the host, one for its users, one for each dot of a user
    test-three-levels = {
      expr = reached (
        relationOf (main [
          (has [ "host" ] (mark "h"))
          (has [ "user" ] (mark "k"))
          (has [ "user" "dot" ] (mark "d"))
        ])
      );
      expected = {
        h0 = [ "h0" ];
        h1 = [
          "ann"
          "bob"
          "h1"
          "mail+ann"
        ];
      };
    };
    # A definition for a dot alone does not pass the level of the users, as such a function defined once does not.
    test-a-level-nobody-takes = {
      expr = reached (
        relationOf (main [
          (has [ "dot" ] (mark "d"))
          (mark "p")
        ])
      );
      expected = {
        h0 = [ "" ];
        h1 = [ "" ];
      };
    };
    # The same below a selected user, whose function lists the aspect. RED before: nothing for the dot.
    test-below-a-user = {
      expr =
        let
          r = relationOf (
            main [ (has [ "user" ] { includes = [ "x" ]; }) ]
            ++ [
              { x = has [ "user" "dot" ] (mark "d"); }
              { x = mark "p"; }
            ]
          );
        in
        builtins.listToAttrs (
          map (i: {
            name = whom r i;
            value = sorted (map (whom r) r.arrives.h1.${i}.x);
          }) r.reaches.h1.main
        );
      expected = {
        ann = [
          ""
          "mail+ann"
        ];
        bob = [ "" ];
      };
    };
    # listed by the host and by a user's function, an instance is the same one
    test-one-instance-whoever-lists-it = {
      expr =
        let
          r = relationOf (
            main [
              (has [ "user" ] { includes = [ "x" ]; })
              { includes = [ "x" ]; }
            ]
            ++ [
              { x = has [ "user" ] (mark "k"); }
              { x = mark "p"; }
            ]
          );
        in
        builtins.length (
          builtins.filter (i: r.instantiates.${i} == [ "x" ]) (builtins.attrNames r.vertices)
        );
      # one for `ann`, one for `bob`, one for all
      expected = 3;
    };
    # `outranked`: at which host, for which class, whose content a priority drops. RED before: no such answer, and the forced one is lost.
    test-outranked = {
      expr =
        let
          at =
            ds:
            let
              r = relationOf (main ds);
            in
            builtins.mapAttrs (_: builtins.mapAttrs (_: lost: map (whom r) (builtins.attrNames lost))) (
              r.outranked or { }
            );
          forced = n: { nixos = genMerge.mkForce { marks = [ n ]; }; };
        in
        {
          rest = at [
            (has [ "user" ] (forced "f"))
            (mark "p")
          ];
          users = map (x: sorted x.h1.nixos or [ ]) [
            (at [
              (has [ "user" ] (mark "k"))
              (forced "f")
            ])
          ];
          alone = at [ (has [ "user" ] (forced "f")) ];
        };
      expected = {
        rest = {
          h0 = { };
          h1.nixos = [ "" ];
        };
        users = [
          [
            "ann"
            "bob"
          ]
        ];
        alone = { };
      };
    };
  };
}
