# A FUNCTION WRITTEN IN A PLAIN ASPECT'S LIST IS WHAT THE SAME FUNCTION LISTED BY NAME IS: it is there for whom the one who
# includes the plain aspect is, at every scope that asks. Each program is read twice, written and named, and the two
# must give the same instances, by what they received. A room holds the desks d and e; d the pens p0 and p1, with a cup
# each, and e the pen q0.
{
  aspects,
  genIdentity,
  mkSchemaEval,
  ...
}:
let
  inherit (builtins) attrNames concatMap filter;
  inherit (aspects) guard pred;
  src = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
  entity = key: parent: n: {
    inherit key parent;
    identity = src n;
    marked = false;
    bindings = { };
  };
  containment = builtins.mapAttrs (n: f: f n) {
    r = entity "room" null;
    d = entity "desk" "r";
    e = entity "desk" "r";
    p0 = entity "pen" "d";
    p1 = entity "pen" "d";
    q0 = entity "pen" "e";
    c0 = entity "cup" "p0";
    c1 = entity "cup" "p1";
  };
  nameOf = builtins.listToAttrs (
    map (n: {
      name = src n;
      value = n;
    }) (attrNames containment)
  );
  chain =
    n:
    let
      e = containment.${n};
    in
    (if e.parent == null then { } else chain e.parent) // { ${e.key} = e.identity; };
  inc = includes: { inherit includes; };
  of = keys: guard (pred.all (map pred.has keys));
  cnf = {
    nodeKinds = [
      "room"
      "desk"
      "pen"
      "cup"
      "nobody"
    ];
    keySemantics.T.category = "class";
  };
  # What the scope at `at` has of the function: the entities that each of its instances received.
  has =
    {
      members,
      tree,
      cuts ? { },
    }:
    where: written:
    let
      # `f`: the function, as the list holds it
      given = tree (if written then of f.keys f.body else "f");
      f = {
        keys = [ "pen" ];
        body = { };
      }
      // given.f or { };
      all =
        (mkSchemaEval (
          cnf
          // {
            modules = [
              {
                config.aspects = removeAttrs given [ "f" ] // (if written then { } else { f = of f.keys f.body; });
              }
            ];
          }
        )).config.aspects;
      row =
        (aspects.instancesFor cnf all
          {
            inherit containment;
            suppliers = builtins.listToAttrs (
              map (n: {
                name = src n;
                value.${containment.${n}.key} = n;
              }) (attrNames containment)
            );
            cuts = if cuts == { } then { } else { s = cuts; };
          }
          {
            s = {
              inherit members;
              sources = chain where;
            };
          }
        ).byNode.s;
      isF =
        i:
        let
          a = builtins.head row.instantiates.${i};
        in
        if written then builtins.match ".*/includes/.*" a != null else a == "f";
    in
    {
      for = builtins.sort builtins.lessThan (
        map (
          i:
          builtins.concatStringsSep " " (map (s: nameOf.${s}) (builtins.attrValues row.vertices.${i}.formals))
        ) (filter isF (attrNames row.instantiates))
      );
      open = attrNames row.undecided.reaches;
      inherit row;
    };
  places = [
    "r"
    "d"
    "p0"
    "c0"
  ];
  read = p: written: map (where: (has p where written).for) places;
  both = p: [
    (read p true)
    (read p false)
  ];
  twice = x: [
    x
    x
  ];
  # `c` leads through two plain aspects to one for a cup, and to `a`, whose list holds the function
  ring = back: {
    members = [ "c" ];
    tree = f: {
      c = inc [ "k" ];
      k = inc [
        "b"
        "a"
      ];
      b = of [
        "desk"
        "pen"
        "cup"
      ] (inc [ back ]);
      a = inc [ f ];
    };
  };
in
{
  flake.tests.written-in-a-plain-list = {
    # The room itself lists a plain aspect that leads there: nothing below the room that no cup asks for.
    test-where-an-aspect-for-a-cup-leads-to-it = {
      expr = both (ring "a");
      expected = twice [
        [
          "p0"
          "p1"
        ]
        [
          "p0"
          "p1"
        ]
        [ "p0" ]
        [ "p0" ]
      ];
    };
    test-in-a-ring = {
      expr = both (ring "c");
      expected = twice [
        [
          "p0"
          "p1"
        ]
        [
          "p0"
          "p1"
        ]
        [ "p0" ]
        [ "p0" ]
      ];
    };
    # Only the cups ask: the pen without a cup gets nothing.
    test-for-those-who-ask-alone = {
      expr = both {
        members = [ "b" ];
        tree = f: {
          b = of [
            "desk"
            "pen"
            "cup"
          ] (inc [ "a" ]);
          a = inc [ f ];
        };
      };
      expected = twice [
        [
          "p0"
          "p1"
        ]
        [
          "p0"
          "p1"
        ]
        [ "p0" ]
        [ "p0" ]
      ];
    };
    # A function of the cup alone, asked for by the pens. It is for a cup only where the scope holds all that stands
    # above the cup: nobody crosses a pen that the function does not name.
    test-a-function-that-takes-more-than-the-asker = {
      expr = both {
        members = [ "b" ];
        tree = f: {
          f.keys = [ "cup" ];
          b = of [
            "desk"
            "pen"
          ] (inc [ "a" ]);
          a = inc [ f ];
        };
      };
      expected = twice [
        [ ]
        [ ]
        [ "c0" ]
        [ "c0" ]
      ];
    };
    # The way that the cut stands on brings nothing, and the other way does.
    test-a-cut-on-one-way = {
      expr =
        let
          p = also: {
            members = [ "x" ] ++ also;
            cuts.x = [ "a" ];
            tree = f: {
              x = inc [ "a" ];
              b = of [
                "desk"
                "pen"
                "cup"
              ] (inc [ "a" ]);
              a = inc [ f ];
            };
          };
        in
        {
          alone = both (p [ ]);
          beside = both (p [ "b" ]);
        };
      expected = {
        alone = twice [
          [ ]
          [ ]
          [ ]
          [ ]
        ];
        beside = twice [
          [
            "p0"
            "p1"
          ]
          [
            "p0"
            "p1"
          ]
          [ "p0" ]
          [ "p0" ]
        ];
      };
    };
    # The desk asks for the function itself, for everybody, and p0 includes the plain aspect too: what the function brings
    # for p0 is p0's alone. By the occurrences of `f`: the one that the desk asked for, and the one p0's `b` leads to.
    test-what-it-leads-to-is-for-each-who-asks = {
      expr =
        map
          (
            written:
            let
              inherit
                (has {
                  members = [
                    "a"
                    "b"
                  ];
                  tree = f: {
                    f = {
                      keys = [ "desk" ];
                      body = inc [ "label" ];
                    };
                    a = inc [ f ];
                    b = of [ "pen" ] (inc [ "a" ]);
                    label = of [ "pen" ] { };
                  };
                } "d" written)
                row
                ;
              occ = row.occurrences;
              f = if written then "a/includes/[\"a:2\",\"aspects\",\"a\",\"includes\",0]" else "f";
              labels =
                key:
                builtins.sort builtins.lessThan (
                  map (k: nameOf.${row.vertices.${occ.${k}.instance}.formals.pen}) (
                    concatMap (k: occ.${k}.leads.label) occ.${key}.leads.${f}
                  )
                );
              pensOf = key: nameOf.${row.vertices.${occ.${key}.instance}.formals.pen};
            in
            {
              everybody = labels "";
              each = builtins.listToAttrs (
                map (key: {
                  name = pensOf key;
                  value = labels key;
                }) occ."".leads.b
              );
            }
          )
          [
            true
            false
          ];
      expected = twice {
        everybody = [
          "p0"
          "p1"
        ];
        each = {
          p0 = [ "p0" ];
          p1 = [ "p1" ];
        };
      };
    };
  };
}
