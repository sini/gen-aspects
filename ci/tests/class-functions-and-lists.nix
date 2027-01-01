# A FUNCTION WRITTEN AT A CLASS KEY IS NO PART OF THE INCLUDE LIST. The door lowers it into `includes`, marked, and what
# definitions say of their lists does not touch it: it stays where its definition's list loses, and it makes no list of a
# definition that wrote none. It ranks at its class key, so one who forces that key takes it away. A desk d holds the pens
# p0 and p1. What a scope has are the marks of every instance that it reaches.
{
  aspects,
  genAlgebra,
  genIdentity,
  genMerge,
  mkSchemaEval,
  ...
}:
let
  doorOver = import ../fixtures/closure-door.nix {
    inherit aspects;
    T = genAlgebra.term genIdentity.hashIdentity;
  };
  inherit (builtins) attrNames attrValues concatMap;
  src = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
  entity = key: parent: n: {
    inherit key parent;
    identity = src n;
    marked = false;
    bindings = { };
  };
  containment = builtins.mapAttrs (n: f: f n) {
    d = entity "desk" null;
    p0 = entity "pen" "d";
    p1 = entity "pen" "d";
  };
  chain =
    n:
    let
      e = containment.${n};
    in
    (if e.parent == null then { } else chain e.parent) // { ${e.key} = e.identity; };
  sort = builtins.sort builtins.lessThan;
  classMarks =
    c:
    if builtins.isFunction c || c ? __functor then
      classMarks (c { })
    else
      (c.marks or [ ]) ++ concatMap classMarks (c.imports or [ ]);
  marks =
    e:
    (if (e.T or null) == null then [ ] else classMarks e.T)
    ++ concatMap (x: if builtins.isAttrs x && !(x.__guard or false) then marks x else [ ]) (
      e.includes or [ ]
    );
  # `definitions.<aspect>`: a list, one for each module that defines it; a function is handed to the door.
  has =
    p:
    builtins.mapAttrs (_: row: sort (concatMap (v: marks v.entry) (attrValues row.vertices))) (
      rowsOf p
    );
  rowsOf =
    {
      members ? [ "x" ],
      cuts ? null,
      listed ? { },
      ...
    }@p:
    let
      defs = removeAttrs p [
        "members"
        "cuts"
        "listed"
      ];
      sites = builtins.listToAttrs (
        concatMap (
          a:
          builtins.genList (i: {
            name = "${a}/${toString i}";
            value = builtins.elemAt defs.${a} i;
          }) (builtins.length defs.${a})
        ) (attrNames defs)
      );
      functions = builtins.listToAttrs (
        concatMap (
          name:
          if builtins.isFunction sites.${name} then
            [
              {
                inherit name;
                value = sites.${name};
              }
            ]
          else
            [ ]
        ) (attrNames sites)
      );
      door = doorOver (functions // listed);
      cnf = {
        nodeKinds = [
          "desk"
          "pen"
        ];
        inherit (door) ref;
        keySemantics = {
          T.category = "class";
          without.category = "cut";
        };
      };
      tree =
        (mkSchemaEval (
          cnf
          // {
            modules = builtins.genList (i: {
              config.aspects = builtins.listToAttrs (
                concatMap (
                  a:
                  let
                    name = "${a}/${toString i}";
                  in
                  if sites ? ${name} then
                    [
                      {
                        name = a;
                        value = door.nodes.${name} or sites.${name};
                      }
                    ]
                  else
                    [ ]
                ) (attrNames defs)
              );
            }) 3;
          }
        )).config.aspects;
      relation =
        aspects.instancesFor cnf tree
          {
            inherit containment;
            suppliers = builtins.listToAttrs (
              map (n: {
                name = src n;
                value.${containment.${n}.key} = n;
              }) (attrNames containment)
            );
            cuts = { };
          }
          (
            builtins.mapAttrs (n: _: {
              inherit members;
              sources = chain n;
            }) containment
          );
    in
    relation.byNode;

  m = x: { T.marks = [ x ]; };
  force = genMerge.mkForce;
  for = d: p0: p1: { inherit d p0 p1; };
  # what the door makes of `T = { pen, ... }: …`, beside a list and alone
  at = fn: {
    writtenAtClassKey = "T";
    inherit fn;
  };
  alone = fn: at fn // { writtenAlone = true; };
  ofPen = { pen, ... }: { marks = [ "fn-${pen}" ]; };
  ofDesk = { desk, ... }: { marks = [ "fn-${desk}" ]; };
  asks = { pen, ... }: m "a-${pen}" // { includes = [ "x" ]; };
  forcedFor = who: { pen, ... }: { includes = if pen == who then force [ ] else [ ]; };
  besideFunction =
    fn: wrap:
    let
      listed.f = fn;
      f = (doorOver listed).nodes.f;
    in
    has {
      inherit listed;
      members = [ "a" ];
      a = [ asks ];
      x = [
        (wrap f)
        ({ desk, ... }: m "shared-${desk}")
      ];
    };
  askedForBoth = for [
    "a-p0"
    "a-p1"
    "fn-p0"
    "fn-p1"
    "shared-d"
  ] [ "a-p0" "fn-p0" "shared-d" ] [ "a-p1" "fn-p1" "shared-d" ];
in
{
  flake.tests.class-functions-and-lists = {
    test-plain-list-beside-a-function = {
      expr = besideFunction ({ pen, ... }: m "fn-${pen}") (f: {
        includes = [ f ];
      });
      expected = askedForBoth;
    };
    test-plain-class-beside-a-function = {
      expr = besideFunction (at ofPen) (f: {
        includes = [ (f // { writtenAlone = true; }) ];
      });
      expected = askedForBoth;
    };
    test-inline-list-beside-a-function = {
      expr = besideFunction ({ pen, ... }: m "fn-${pen}") (f: {
        includes = [ { includes = [ f ]; } ];
      });
      expected = askedForBoth;
    };
    test-a-list-forced-for-one-pen = {
      expr = {
        direct = has {
          x = [
            ({ desk, ... }: { includes = [ (alone ofPen) ]; })
            (forcedFor "p0")
          ];
        };
        asked = has {
          members = [ "a" ];
          a = [ asks ];
          y = [ ({ desk, ... }: m "y") ];
          x = [
            (
              { desk, ... }:
              {
                includes = [
                  "y"
                  (at ofPen)
                ];
              }
            )
            (forcedFor "p0")
          ];
        };
        # answered by the instance that it is written in
        in-place = has {
          members = [ "a" ];
          a = [ asks ];
          x = [
            ({ desk, ... }: { includes = [ (alone ofDesk) ]; })
            (forcedFor "p0")
          ];
        };
      };
      expected = {
        direct = for [
          "fn-p0"
          "fn-p1"
        ] [ "fn-p0" ] [ "fn-p1" ];
        asked =
          for
            [
              "a-p0"
              "a-p1"
              "fn-p0"
              "fn-p1"
              "y"
            ]
            [
              "a-p0"
              "fn-p0"
            ]
            [
              "a-p1"
              "fn-p1"
              "y"
            ];
        in-place =
          for
            [
              "a-p0"
              "a-p1"
              "fn-d"
            ]
            [
              "a-p0"
              "fn-d"
            ]
            [
              "a-p1"
              "fn-d"
            ];
      };
    };
    # Both definitions are for the desk, or the list is forced by a plain one: they are one instance.
    test-a-list-forced-beside-it = {
      expr =
        let
          beside =
            other:
            has {
              y = [ ({ desk, ... }: m "y") ];
              x = [
                (
                  { desk, ... }:
                  {
                    includes = [
                      "y"
                      (at ofPen)
                    ];
                  }
                )
                other
              ];
            };
        in
        {
          function = beside ({ desk, ... }: { includes = force [ ]; });
          plain = beside { includes = force [ ]; };
        };
      expected =
        let
          kept = for [
            "fn-p0"
            "fn-p1"
          ] [ "fn-p0" ] [ "fn-p1" ];
        in
        {
          function = kept;
          plain = kept;
        };
    };
    # A definition that writes no list takes away nobody's default one; one that writes a list does.
    test-it-makes-no-list = {
      expr =
        let
          beside =
            includes:
            has {
              y = [ ({ desk, ... }: m "y") ];
              x = [
                ({ desk, ... }: { inherit includes; })
                ({ desk, ... }: { includes = genMerge.mkDefault [ "y" ]; })
              ];
            };
        in
        {
          none = (beside [ (alone ofDesk) ]).d;
          empty = (beside [ (at ofDesk) ]).d;
        };
      expected = {
        none = [
          "fn-d"
          "y"
        ];
        empty = [ "fn-d" ];
      };
    };
    # One who forces the class key takes it, for whom that one speaks, with the list forced and without.
    test-a-forced-class-key-wins = {
      expr =
        let
          forced = {
            T = force { marks = [ "F" ]; };
          };
          asked =
            f:
            has {
              members = [ "a" ];
              a = [ asks ];
              x = [
                ({ desk, ... }: { includes = [ (alone ofPen) ]; })
                f
              ];
            };
        in
        {
          beside = has {
            x = [
              ({ desk, ... }: { includes = [ (alone ofPen) ]; })
              ({ desk, ... }: forced)
            ];
          };
          one-pen = asked ({ pen, ... }: if pen == "p0" then forced else { });
          one-pen-and-its-list = asked (
            { pen, ... }: if pen == "p0" then forced // { includes = force [ ]; } else { }
          );
        };
      expected =
        let
          one =
            for
              [
                "F"
                "a-p0"
                "a-p1"
                "fn-p1"
              ]
              [
                "F"
                "a-p0"
              ]
              [
                "a-p1"
                "fn-p1"
              ];
        in
        {
          beside = for [ "F" ] [ "F" ] [ "F" ];
          one-pen = one;
          one-pen-and-its-list = one;
        };
    };
    # A cut still cuts: `x` itself, and what stands beside the function in its list.
    test-a-cut-still-cuts = {
      expr =
        let
          x = [
            (
              { desk, ... }:
              {
                without = [ "y" ];
                includes = [
                  "y"
                  (at ofPen)
                ];
              }
            )
            (forcedFor "p0")
          ];
        in
        {
          the-aspect = has {
            members = [ "a" ];
            a = [ ({ pen, ... }: asks { inherit pen; } // { without = [ "x" ]; }) ];
            inherit x;
          };
          beside-it = has {
            members = [ "a" ];
            a = [ asks ];
            y = [ ({ desk, ... }: m "y") ];
            inherit x;
          };
        };
      expected = {
        the-aspect = for [
          "a-p0"
          "a-p1"
        ] [ "a-p0" ] [ "a-p1" ];
        beside-it =
          for
            [
              "a-p0"
              "a-p1"
              "fn-p0"
              "fn-p1"
            ]
            [
              "a-p0"
              "fn-p0"
            ]
            [
              "a-p1"
              "fn-p1"
            ];
      };
    };
    # A body that holds functions at several places: its first one has the edge to all of them, and each of the others is
    # marked where it stands, so that a reader can say of each place what is written there.
    test-every-place-of-a-written-function-is-marked = {
      expr =
        let
          row =
            (rowsOf {
              x = [
                (
                  { desk, ... }:
                  {
                    includes = [
                      (m "A" // { includes = [ ({ pen, ... }: m "P-${pen}") ]; })
                      (m "B" // { includes = [ ({ pen, ... }: m "Q-${pen}") ]; })
                      (m "C")
                    ];
                  }
                )
              ];
            }).d;
          holder = builtins.head (builtins.filter (i: row.vertices.${i} ? parts) (attrNames row.vertices));
        in
        map (s: map (s: removeAttrs s [ "target" ]) s.sites) row.sites.${holder};
      expected = [
        [
          {
            kind = "local";
            part = true;
          }
        ]
        [
          {
            kind = "content";
            sites = [ ];
            part = true;
          }
        ]
        [ ]
      ];
    };
  };
}
