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
  doorOver =
    nestedKeys:
    import ../fixtures/closure-door.nix {
      inherit aspects nestedKeys;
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
  deskWithPens = builtins.mapAttrs (n: f: f n) {
    d = entity "desk" null;
    p0 = entity "pen" "d";
    p1 = entity "pen" "d";
    p2 = entity "pen" "d";
  };
  chain =
    containment: n:
    let
      e = containment.${n};
    in
    (if e.parent == null then { } else chain containment e.parent) // { ${e.key} = e.identity; };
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
  rowsOf = p: (fixtureOf p).rows;
  fixtureOf =
    {
      members ? [ "x" ],
      cuts ? null,
      room ? false,
      listed ? { },
      pens ? 2,
      classLookupFailure ? null,
      ...
    }@p:
    let
      defs = removeAttrs p [
        "members"
        "cuts"
        "room"
        "listed"
        "pens"
        "classLookupFailure"
      ];
      baseContainment = if pens == 2 then removeAttrs deskWithPens [ "p2" ] else deskWithPens;
      containment =
        if room then
          baseContainment
          // {
            d = entity "desk" "r" "d";
            r = entity "room" null "r";
          }
        else
          baseContainment;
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
      door = doorOver (if room then [ "without" ] else [ ]) (functions // listed);
      cnf = {
        nodeKinds = [
          "desk"
          "pen"
        ]
        ++ (if room then [ "room" ] else [ ]);
        ref =
          if classLookupFailure == null then
            door.ref
          else
            args: if args.id == door.nodes.f.body.id then classLookupFailure { } else door.ref args;
        keySemantics = {
          T.category = "class";
          U.category = "class";
          without.category = "cut";
        }
        // (if room then { withoutOther.category = "cut"; } else { });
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
            cuts = if cuts == null then { } else cuts;
          }
          (
            builtins.mapAttrs (n: _: {
              inherit members;
              sources = chain containment n;
            }) containment
          );
    in
    {
      inherit tree relation;
      rows = relation.byNode;
    };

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
      f = (doorOver [ ] listed).nodes.f;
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
  plainLift =
    fn: includes:
    let
      listed.f = at fn;
      f = (doorOver [ ] listed).nodes.f // (if includes == null then { writtenAlone = true; } else { });
    in
    {
      inherit listed;
      definition = {
        T = { };
        U.marks = [ "unrelated" ];
        includes = genMerge.liftedMerge (includes != null) (if includes == null then [ ] else includes) [
          f
        ];
      };
    };
  modulesMarks =
    ms:
    (genMerge.evalModuleTree { } (
      [
        {
          options.marks = genMerge.mkOption {
            type = genMerge.types.listOf genMerge.types.str;
            default = [ ];
          };
        }
      ]
      ++ ms
    )).config.marks;
  plainCase =
    f: includes: other:
    let
      lift = plainLift f includes;
    in
    {
      inherit (lift) listed;
      x = [
        lift.definition
        other
      ];
      z = [ ({ pen, ... }: m "list-${pen}") ];
    };
  classAt =
    n: program:
    let
      result = fixtureOf program;
      entry = result.tree.x;
    in
    sort (
      modulesMarks (if (entry.T or null) == null then [ ] else [ entry.T ])
      ++ concatMap (v: marks v.entry) (attrValues result.rows.${n}.vertices)
    );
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
    test-a-surviving-list-keeps-its-cuts-when-its-class-lift-loses = {
      expr =
        let
          k = p: p { marks = [ "K" ]; };
          room = {
            c = [ ({ desk, ... }: m "C") ];
            z = [ ({ desk, ... }: m "Z") ];
            room = true;
          };
          run =
            cls: parts:
            let
              program = room // {
                x = [
                  ({ desk, ... }: parts)
                  ({ includes = [ ]; } // cls)
                ];
              };
              r = (fixtureOf program).relation;
              atScope =
                n:
                let
                  row = r.byNode.${n};
                  accepted = removeAttrs row.vertices (attrNames (row.outranked.T or { }));
                in
                {
                  marks = sort (concatMap (v: marks v.entry) (attrValues accepted));
                  stops = sort (builtins.concatLists (attrValues r.cut.${n}.decided));
                };
            in
            {
              above = atScope "r";
              direct = atScope "d";
            };
          base = {
            T = { };
            includes = [
              "c"
              (at ofDesk)
            ];
            without = [ "c" ];
          };
        in
        {
          forced = run { T = k force; } base;
          priority99 = run { T = k (genMerge.mkOverride 99); } base;
          equal = run { T = k (x: x); } base;
          default = run { T = k genMerge.mkDefault; } base;
          absent = run { } base;
          noCut = run { T = k force; } (removeAttrs base [ "without" ]);
          noLift = run { T = k force; } (base // { includes = [ "c" ]; });
          twoKeys = run { T = k force; } {
            includes = [
              "c"
              "z"
              (at ofDesk)
            ];
            without = [ "c" ];
            withoutOther = [ "z" ];
          };
          deeper = run { T = k force; } {
            includes = [
              {
                includes = [
                  "c"
                  "z"
                ];
                without = [ "c" ];
              }
              (at ofDesk)
            ];
          };
        };
      expected =
        let
          both =
            marks: stops:
            let
              r = { inherit marks stops; };
            in
            {
              above = r;
              direct = r;
            };
        in
        {
          forced = both [ "K" ] [ "c" ];
          priority99 = both [ "K" ] [ "c" ];
          equal = both [ "K" "fn-d" ] [ "c" ];
          default = both [ "fn-d" ] [ "c" ];
          absent = both [ "fn-d" ] [ "c" ];
          noCut = both [ "C" "K" ] [ ];
          noLift = both [ "K" ] [ "c" ];
          twoKeys = both [ "K" ] [ "c" "z" ];
          deeper = both [ "K" "Z" ] [ "c" ];
        };
    };
    test-a-listless-part-does-not-carry-the-lost-lists-cut = {
      expr =
        let
          program = {
            room = true;
            x = [
              ({ desk, ... }: {
                includes = genMerge.mkDefault [
                  "c"
                  (at ofDesk)
                ];
                without = [ "c" ];
              })
              { includes = [ "y" ]; }
            ];
            y = [ ({ desk, ... }: { includes = [ "c" ]; }) ];
            c = [ ({ desk, ... }: m "C") ];
          };
          r = (fixtureOf program).relation;
        in
        {
          marks = (has program).r;
          cuts = builtins.concatLists (attrValues r.cut.r.decided);
          hasLostCut = builtins.any (v: (v.entry.without or [ ]) != [ ]) (attrValues r.byNode.r.vertices);
        };
      expected = {
        marks = [
          "C"
          "fn-d"
        ];
        cuts = [ ];
        hasLostCut = false;
      };
    };
    test-a-plain-forced-class-key-wins-with-either-list = {
      expr =
        let
          k.T = force { marks = [ "K" ]; };
          requested =
            program:
            map (n: classAt n program) [
              "d"
              "p0"
              "p1"
            ];
        in
        {
          noList = requested (plainCase ofPen null (k // { includes = force [ ]; }));
          forcedList = requested (plainCase ofPen [ "z" ] (k // { includes = force [ ]; }));
          keyOnly = requested (plainCase ofPen null k);
          classOnly = requested (plainCase ofPen [ "z" ] k);
          losing = requested (plainCase ({ pen, ... }: throw "losing class function applied") null k);
        };
      expected = {
        noList = [
          [ "K" ]
          [ "K" ]
          [ "K" ]
        ];
        forcedList = [
          [ "K" ]
          [ "K" ]
          [ "K" ]
        ];
        keyOnly = [
          [ "K" ]
          [ "K" ]
          [ "K" ]
        ];
        classOnly = [
          [
            "K"
            "list-p0"
            "list-p1"
          ]
          [
            "K"
            "list-p0"
          ]
          [
            "K"
            "list-p1"
          ]
        ];
        losing = [
          [ "K" ]
          [ "K" ]
          [ "K" ]
        ];
      };
    };
    test-a-class-condition-is-unread-from-the-list-and-other-class = {
      expr =
        let
          k = {
            T = force { marks = [ "K" ]; };
          };
          unread = {
            T = genMerge.mkIf (throw "unread class condition") { marks = [ "K" ]; };
          };
          program = other: plainCase ofPen [ "z" ] other;
          seen =
            other:
            let
              f = fixtureOf (program other);
              row = f.rows.d;
            in
            {
              unrelated = modulesMarks [ f.tree.x.U ];
              inherit (row) occurrences nestedAt;
              vertices = attrNames row.vertices;
            };
          condition = classAt "d" (program unread);
        in
        {
          withForce = seen k == seen { };
          withThrow = seen unread == seen { };
          unrelated = (seen unread).unrelated;
          classThrows = !(builtins.tryEval (builtins.deepSeq condition condition)).success;
          reachesLift = (seen unread).vertices != [ ];
        };
      expected = {
        withForce = true;
        withThrow = true;
        unrelated = [ "unrelated" ];
        classThrows = true;
        reachesLift = true;
      };
    };
    test-an-empty-force-clears-kept-class-functions = {
      expr =
        let
          ask = T: {
            plain = classAt "d" (plainCase ofPen null { inherit T; });
            rankedList = classAt "d" (
              plainCase ofPen [ "z" ] {
                inherit T;
                includes = force [ ];
              }
            );
            mixed =
              (has {
                x = [
                  ({ desk, ... }: { includes = [ (alone ofPen) ]; })
                  ({ desk, ... }: { inherit T; })
                ];
              }).d;
          };
          disabled = genMerge.mkIf false { marks = [ (throw "disabled class payload read") ]; };
        in
        {
          null = ask (force null);
          disabled = ask (force disabled);
          behindDisabled = ask (
            genMerge.mkMerge [
              (force disabled)
              (genMerge.mkOverride 80 { marks = [ "J" ]; })
            ]
          );
          conditionOutside = ask (
            genMerge.mkIf false (force {
              marks = [ (throw "inactive force read") ];
            })
          );
        };
      expected =
        let
          clear = {
            plain = [ ];
            rankedList = [ ];
            mixed = [ ];
          };
          kept = [
            "fn-p0"
            "fn-p1"
          ];
        in
        {
          null = clear;
          disabled = clear;
          behindDisabled = clear;
          conditionOutside = {
            plain = kept;
            rankedList = kept;
            mixed = kept;
          };
        };
    };
    test-a-generated-lift-opens-its-condition-and-door-only-on-class-demand = {
      expr =
        let
          test =
            condition: winner: fail:
            let
              listed.f = at ofPen;
              f = (doorOver [ ] listed).nodes.f // {
                __writtenClassCondition = condition;
              };
              program = {
                inherit listed;
                classLookupFailure = fail;
                x = [
                  {
                    T = { };
                    U.marks = [ "other" ];
                    includes = genMerge.liftedMerge true [ ] [ f ];
                  }
                  winner
                ];
              };
              f' = fixtureOf program;
              readClass = classAt "d" program;
              row = f'.rows.d;
            in
            {
              other =
                let
                  other = e: if (e.U or null) == null then [ ] else [ e.U ];
                in
                modulesMarks (other f'.tree.x ++ concatMap (v: other v.entry) (attrValues row.vertices));
              graph = builtins.deepSeq row.occurrences (attrNames row.vertices != [ ]);
              marks =
                let
                  t = builtins.tryEval (builtins.deepSeq readClass readClass);
                in
                if t.success then t.value else "refused";
            };
          unread = condition: winner: test condition winner (_: throw "class lookup opened");
          infinite =
            let
              loop = loop;
            in
            loop;
        in
        {
          on = unread true { };
          off = unread false { };
          winningCondition = unread (throw "condition demanded") { };
          losingCondition = unread (throw "a losing condition was demanded") {
            T = force { marks = [ "K" ]; };
          };
          losingLoop = test true { T = force null; } (_: infinite);
          losingMixed = unread (throw "a losing condition was demanded") (
            { pen, ... }: { T = force { marks = [ "K-${pen}" ]; }; }
          );
        };
      expected =
        let
          row = marks: {
            inherit marks;
            other = [ "other" ];
            graph = true;
          };
        in
        {
          on = row "refused";
          off = row [ ];
          winningCondition = row "refused";
          losingCondition = row [ "K" ];
          losingLoop = row [ ];
          losingMixed = row [
            "K-p0"
            "K-p1"
          ];
        };
    };
    test-a-cut-refuses-the-former-kept-part-of-a-reached-holder = {
      expr =
        let
          program = {
            x = [
              ({ desk, ... }: {
                includes = [
                  "z"
                  (at ofPen)
                ];
              })
              ({ pen, ... }: if pen == "p0" then { T = force { marks = [ "K-p0" ]; }; } else { })
            ];
            z = [ ({ desk, ... }: m "Z") ];
          };
          row = (rowsOf program).d;
          live = builtins.head (builtins.filter (id: !(row.vertices.${id}.formals ? pen)) row.reaches.x);
          old = genIdentity.hashIdentity "aspect-instance" [ "aspect" "formals" ] (
            k:
            {
              aspect = "${live}/lifted/[true,false]";
              inherit (row.vertices.${live}) formals;
            }
            .${k}
          );
          unrelated = "aspect-instance:" + builtins.hashString "sha256" "unreached-instance";
          readWithCuts = cuts: (has (program // { inherit cuts; })).d;
          refuses = v: !(builtins.tryEval (builtins.deepSeq v v)).success;
        in
        {
          old = refuses (readWithCuts {
            d.${old} = [ "z" ];
          });
          nested = refuses (readWithCuts {
            d."${old}/includes/0" = [ "z" ];
          });
          live = readWithCuts { d.${live} = [ "z" ]; };
          masked = readWithCuts {
            d = {
              "" = [ "x" ];
              ${old} = throw "masked cut opened";
            };
          };
          unknown = readWithCuts { d.${unrelated} = throw "an unrelated cut opened"; };
        };
      expected = {
        old = true;
        nested = true;
        live = [
          "K-p0"
          "fn-p1"
        ];
        masked = [ ];
        unknown = [
          "K-p0"
          "Z"
          "fn-p1"
        ];
      };
    };
    test-a-partial-plain-list-keeps-its-class-part-beside-a-guard = {
      expr =
        let
          ask =
            value: includes: extra:
            let
              lift = plainLift ({ desk, ... }: genMerge.mkIf (desk == value) { marks = [ "lift" ]; }) includes;
              p = {
                inherit (lift) listed;
                x = [
                  (aspects.guard (aspects.pred.has "desk") { T.marks = genMerge.mkDefault [ "fallback" ]; })
                  lift.definition
                ]
                ++ extra;
              };
              row = (rowsOf p).d;
              ms = concatMap (v: if (v.entry.T or null) == null then [ ] else [ v.entry.T ]) (
                attrValues row.vertices
              );
            in
            {
              marks = modulesMarks ms;
              parts = builtins.any (o: o.parts != { }) (attrValues row.occurrences);
            };
        in
        {
          forced = ask "off" (force [ ]) [ ];
          noList = ask "d" null [ ];
          poison = ask "d" (force [ ]) [
            { includes = genMerge.mkDefault [ (throw "losing include element opened") ]; }
          ];
        };
      expected = {
        forced = {
          marks = [ "fallback" ];
          parts = true;
        };
        noList = {
          marks = [ "lift" ];
          parts = true;
        };
        poison = {
          marks = [ "lift" ];
          parts = true;
        };
      };
    };
    test-a-cut-refuses-a-former-place-beside-a-plain-forced-list = {
      expr =
        let
          listed.q = at ({ pen, ... }: { marks = [ "Q-${pen}" ]; });
          q = (doorOver [ ] listed).nodes.q;
          plain = {
            T = { };
            includes = genMerge.liftedMerge true (force [ "z" ]) [ q ];
          };
          desk = { desk, ... }: { includes = [ (alone ofPen) ]; };
          users = { pen, ... }: { T = force { marks = [ "K-${pen}" ]; }; };
          program = members: x: {
            inherit listed members x;
            a = [ ({ pen, ... }: { includes = [ "x" ]; }) ];
            z = [ ({ desk, ... }: m "Z") ];
          };
          read = p: id: (has (p // { cuts.d.${id} = [ "z" ]; })).d;
          refuses = v: !(builtins.tryEval (builtins.deepSeq v v)).success;
          current =
            p:
            let
              row = (rowsOf p).d;
            in
            builtins.head (
              builtins.filter (
                id: row.instantiates.${id} == [ "x" ] && (row.vertices.${id}.entry.includes or [ ]) != [ ]
              ) (attrNames row.vertices)
            );
          oldWithDesk =
            p:
            let
              id = current p;
              v = (rowsOf p).d.vertices.${id};
              ref = e: (e.__part.guard or e).body.id or null;
              oldList = builtins.filter (e: ref e != q.body.id) v.entry.includes;
              mask = map (e: ref e == null) oldList;
            in
            genIdentity.hashIdentity "aspect-instance" [ "aspect" "formals" ] (
              k:
              {
                aspect = "${id}/lifted/${builtins.toJSON mask}";
                inherit (v) formals;
              }
              .${k}
            );
          plainForcedAll = program [ "x" ] [ plain desk users ];
          plainFirst = program [ "x" ] [ desk plain users ];
          plainOnly = program [ "a" ] [ plain users ];
          oldOnly =
            program
              [ "a" ]
              [
                (plain // { includes = force [ "z" ]; })
                users
              ];
          both = program [ "x" "a" ] [ plain desk users ];
          row = (rowsOf both).d;
          carriesZ = id: builtins.any (site: site.kind == "local" && site.target == "z") row.sites.${id};
          hostWays = builtins.filter carriesZ row.reaches.x;
          penWays = attrNames (
            builtins.listToAttrs (
              map (id: {
                name = id;
                value = null;
              }) (builtins.filter carriesZ (concatMap (id: row.nestedAt.${id}.x or [ ]) row.reaches.a))
            )
          );
          penOnly = builtins.filter (id: !(builtins.elem id hostWays)) penWays;
          liveBoth = hostWays ++ penOnly;
        in
        {
          plainForcedAll = refuses (read plainForcedAll (oldWithDesk plainForcedAll));
          plainFirst = refuses (read plainFirst (oldWithDesk plainFirst));
          plainOnly = refuses (read plainOnly (current oldOnly));
          ordinaryControl = read oldOnly (current oldOnly);
          remedy = read plainOnly (current plainOnly);
          bothValid =
            builtins.length hostWays == 1
            && builtins.length penOnly == 1
            && builtins.length liveBoth == 2
            && builtins.all (id: !(refuses (read both id))) liveBoth;
        };
      expected = {
        plainForcedAll = true;
        plainFirst = true;
        plainOnly = true;
        ordinaryControl = [
          "K-p0"
          "K-p1"
        ];
        remedy = [
          "K-p0"
          "K-p1"
        ];
        bothValid = true;
      };
    };
    test-a-static-class-stays-lost-where-the-host-and-a-pen-ask = {
      expr =
        let
          forceForPen = { pen, ... }: { T = force { marks = [ "K-${pen}" ]; }; };
          run =
            members: x:
            let
              row =
                (rowsOf {
                  inherit members x;
                  a = [ ({ pen, ... }: { includes = if pen == "p0" then [ "x" ] else [ ]; }) ];
                  host = [ ({ desk, ... }: { includes = [ "x" ]; }) ];
                }).d;
              lost = row.outranked.T or { };
            in
            sort (
              concatMap (
                id:
                marks (
                  if lost ? ${id} then removeAttrs row.vertices.${id}.entry [ "T" ] else row.vertices.${id}.entry
                )
              ) (attrNames row.vertices)
            );
          one = [
            ({ desk, ... }: {
              T.marks = [ "S" ];
              includes = [
                ({ desk, ... }: m "J")
                (at ofPen)
              ];
            })
            forceForPen
          ];
          js = [
            ({ desk, ... }: m "S")
            ({ desk, ... }: {
              includes = [
                (m "Js")
                (at ofPen)
              ];
            })
            forceForPen
          ];
        in
        {
          one = run [ "x" "a" ] one;
          js = run [ "x" "a" ] js;
          viaHost = run [ "host" "a" ] one;
          justAsker = run [ "a" ] one;
        };
      expected = {
        one = [
          "J"
          "K-p0"
          "K-p1"
        ];
        js = [
          "Js"
          "K-p0"
          "K-p1"
        ];
        viaHost = [
          "J"
          "K-p0"
          "K-p1"
        ];
        justAsker = [
          "J"
          "K-p0"
        ];
      };
    };
    test-a-plain-cut-follows-the-kept-forced-or-defaulted-list = {
      expr =
        let
          forceForPen = { pen, ... }: { T = force { marks = [ "K-${pen}" ]; }; };
          run =
            rank: split:
            let
              lift = plainLift ofPen (if split then null else rank [ "z" ]);
              program = {
                inherit (lift) listed;
                members = [ "a" ];
                a = [ ({ pen, ... }: { includes = [ "x" ]; }) ];
                z = [ ({ desk, ... }: m "l") ];
                x =
                  (
                    if split then
                      [
                        lift.definition
                        {
                          includes = rank [ "z" ];
                          without = [ "z" ];
                        }
                      ]
                    else
                      [
                        (lift.definition // { without = [ "z" ]; })
                      ]
                  )
                  ++ [ forceForPen ];
              };
            in
            has program;
        in
        {
          allForce = run force false;
          split = run force true;
          dflt = run genMerge.mkDefault false;
        };
      expected =
        let
          answer = for [ "K-p0" "K-p1" ] [ "K-p0" ] [ "K-p1" ];
        in
        {
          allForce = answer;
          split = answer;
          dflt = answer;
        };
    };
    test-a-listed-class-function-keeps-what-the-other-pen-receives = {
      expr =
        let
          request =
            pens: selected: members:
            has {
              inherit pens members;
              x = [
                ({ desk, ... }: { includes = [ (alone ofPen) ]; })
                ({ pen, ... }: if selected pen then { T = force { marks = [ "K-${pen}" ]; }; } else { })
              ];
              z = [
                ({ desk, ... }: { includes = [ (alone ({ pen, ... }: { marks = [ "Z-${pen}" ]; })) ]; })
                ({ desk, ... }: m "other")
              ];
            };
        in
        {
          alone = request 2 (p: p == "p0") [ "x" ];
          alongside = request 2 (p: p == "p0") [
            "x"
            "z"
          ];
          oneOfThree = request 3 (p: p == "p0") [ "x" ];
          all = request 3 (_: true) [ "x" ];
          none = request 3 (_: false) [ "x" ];
        };
      expected = {
        alone = for [ "K-p0" "fn-p1" ] [ "K-p0" ] [ "fn-p1" ];
        alongside = for [
          "K-p0"
          "Z-p0"
          "Z-p1"
          "fn-p1"
          "other"
        ] [ "K-p0" "Z-p0" "other" ] [ "Z-p1" "fn-p1" "other" ];
        oneOfThree = (for [ "K-p0" "fn-p1" "fn-p2" ] [ "K-p0" ] [ "fn-p1" ]) // {
          p2 = [ "fn-p2" ];
        };
        all = (for [ "K-p0" "K-p1" "K-p2" ] [ "K-p0" ] [ "K-p1" ]) // {
          p2 = [ "K-p2" ];
        };
        none = (for [ "fn-p0" "fn-p1" "fn-p2" ] [ "fn-p0" ] [ "fn-p1" ]) // {
          p2 = [ "fn-p2" ];
        };
      };
    };
    test-a-class-force-follows-the-asker-even-if-the-function-takes-the-desk = {
      expr =
        let
          run =
            who: ask:
            has {
              members = [ "a" ];
              a = [ ({ pen, ... }: { includes = if ask pen then [ "x" ] else [ ]; }) ];
              x = [
                ({ desk, ... }: { includes = [ (alone ofDesk) ]; })
                ({ pen, ... }: if who pen then { T = force { marks = [ "K-${pen}" ]; }; } else { })
              ];
            };
        in
        {
          one = run (p: p == "p0") (p: p == "p0");
          all = run (_: true) (_: true);
          other = run (p: p == "p0") (_: true);
        };
      expected = {
        one = for [ "K-p0" ] [ "K-p0" ] [ ];
        all = for [ "K-p0" "K-p1" ] [ "K-p0" ] [ "K-p1" ];
        other = for [ "K-p0" "fn-d" ] [ "K-p0" ] [ "fn-d" ];
      };
    };
    test-a-class-force-leaves-what-is-written-inside-the-list = {
      expr = has {
        members = [ "a" ];
        a = [ asks ];
        y = [ ({ desk, ... }: m "y") ];
        x = [
          ({ desk, ... }: {
            includes = [
              "y"
              (at ofPen)
              { includes = [ (alone ({ pen, ... }: { marks = [ "I-${pen}" ]; })) ]; }
            ];
          })
          ({ pen, ... }: if pen == "p0" then { T = force { marks = [ "K-p0" ]; }; } else { })
        ];
      };
      expected = for [
        "I-p0"
        "I-p1"
        "K-p0"
        "a-p0"
        "a-p1"
        "fn-p1"
        "y"
      ] [ "I-p0" "K-p0" "a-p0" "y" ] [ "I-p1" "a-p1" "fn-p1" "y" ];
    };
    test-a-class-force-at-the-holder-selects-its-list = {
      expr =
        let
          x = [
            ({ desk, ... }: {
              includes = [
                (at ofPen)
                "y"
              ];
            })
            ({ desk, ... }: { T = force { marks = [ "K" ]; }; })
          ];
          p = {
            inherit x;
            y = [ ({ desk, ... }: m "y") ];
          };
          row = (rowsOf p).d;
        in
        {
          marks = (has p).d;
          hasClassPart = builtins.any (o: o.parts != { }) (attrValues row.occurrences);
          hasListTarget = builtins.any (o: o.leads ? y) (attrValues row.occurrences);
        };
      expected = {
        marks = [
          "K"
          "y"
        ];
        hasClassPart = false;
        hasListTarget = true;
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
    # WHAT ONE WHO LOST THE LIST STILL LEADS TO, by the row that says it for each occurrence: p0 forces the list of `x` away,
    # and p1 does not. Every `a` keeps its own function, and p1's alone leads to `y`, also where the desk lists `x` as
    # well, and where content is written in the list in place of `y`. RED (the kept part listed under the whole `x`, and its row silent on it): p0's `a` leads to `y`.
    test-a-forced-list-leads-nobody-on-beside-a-class-function = {
      expr =
        let
          program = beside: members: second: {
            inherit members;
            a = [ asks ];
            y = [ ({ desk, ... }: m "y") ];
            x = [
              (
                { desk, ... }:
                {
                  includes = [
                    beside
                    (at ofPen)
                  ];
                }
              )
              second
            ];
          };
          leadsIn =
            p:
            let
              row = (rowsOf p).d;
              occ = row.occurrences;
              # from an occurrence, all it leads to; `follows` says which targets of the instance are its own
              below =
                key:
                map (x: x.key) (
                  builtins.genericClosure {
                    startSet = [ { inherit key; } ];
                    operator =
                      { key }:
                      map (key: { inherit key; }) (
                        builtins.concatLists (
                          map (to: if occ.${key}.follows == null then occ.${key}.leads.${to} else [ ]) (
                            attrNames occ.${key}.leads
                          )
                          ++ attrValues occ.${key}.parts
                        )
                      );
                  }
                );
              # one whose list was lost has nothing that is written in it
              own =
                key:
                let
                  inherit (row.vertices.${occ.${key}.instance}) entry;
                in
                marks (if occ.${key}.follows == { } then removeAttrs entry [ "includes" ] else entry);
            in
            builtins.listToAttrs (
              map (key: {
                name = builtins.head (own key);
                value = sort (concatMap own (builtins.tail (below key)));
              }) occ."".leads.a
            );
        in
        {
          plain = leadsIn (program "y" [ "a" ] (forcedFor "p0"));
          inline = leadsIn (program (m "in") [ "a" ] (forcedFor "p0"));
          listed = leadsIn (program "y" [ "a" "x" ] ({ pen, ... }: { includes = force [ ]; }));
        };
      expected = {
        plain = {
          a-p0 = [ "fn-p0" ];
          a-p1 = [
            "fn-p1"
            "y"
          ];
        };
        inline = {
          a-p0 = [ "fn-p0" ];
          a-p1 = [
            "fn-p1"
            "in"
          ];
        };
        listed = {
          a-p0 = [ "fn-p0" ];
          a-p1 = [ "fn-p1" ];
        };
      };
    };
    # The function is an edge of each instance it stands in: where the desk lists `x` itself, p0's kept part and the whole
    # `x` both have it. RED (said of the first of them alone): a reader of the kept part's edges finds nothing.
    test-a-function-in-two-instances-is-an-edge-of-both = {
      expr =
        let
          row =
            (rowsOf {
              members = [
                "a"
                "x"
              ];
              a = [ asks ];
              x = [
                ({ desk, ... }: { includes = [ (at ofPen) ]; })
                ({ pen, ... }: { includes = force [ ]; })
              ];
            }).d;
          withParts = builtins.filter (o: o.parts != { }) (attrValues row.occurrences);
          instanceOf = key: row.occurrences.${key}.instance;
        in
        {
          instances = builtins.length withParts;
          all-edges = builtins.all (
            o:
            builtins.all (key: builtins.elem (instanceOf key) (row.nestedAt.${o.instance}.x or [ ])) (
              builtins.concatLists (attrValues o.parts)
            )
          ) withParts;
        };
      expected = {
        instances = 3;
        all-edges = true;
      };
    };
    # A function that `x` itself answers is content of `x`: the desk has it once, and p0's row follows no include of `x`.
    # Beside content written in the same list the two cannot be told apart, and the row refuses.
    test-what-is-answered-in-place-is-said-or-refused = {
      expr =
        let
          follows =
            beside:
            let
              p = {
                members = [ "a" ];
                a = [ asks ];
                y = [ ({ desk, ... }: m "y") ];
                x = [
                  (
                    { desk, ... }:
                    {
                      includes = [
                        beside
                        (at ofDesk)
                      ];
                    }
                  )
                  (forcedFor "p0")
                ];
              };
              row = (rowsOf p).d;
              said = map (o: o.follows) (
                builtins.filter (o: o.instance != null && o.leads == { } && o.parts == { }) (
                  attrValues row.occurrences
                )
              );
            in
            {
              content = (has p).d;
              said = map (
                f:
                let
                  r = builtins.tryEval (builtins.deepSeq f f);
                in
                if !r.success then
                  "refused"
                else if f == null then
                  "all"
                else if f == { } then
                  "lost"
                else
                  builtins.concatLists (attrValues f)
              ) said;
            };
        in
        builtins.mapAttrs (_: r: r // { said = builtins.filter (x: x == [ ] || x == "refused") r.said; }) {
          named = follows "y";
          inline = follows (m "in");
        };
      expected = {
        named = {
          content = [
            "a-p0"
            "a-p1"
            "fn-d"
            "y"
          ];
          said = [ [ ] ];
        };
        inline = {
          content = [
            "a-p0"
            "a-p1"
            "fn-d"
            "in"
          ];
          said = [ "refused" ];
        };
      };
    };
  };
}
