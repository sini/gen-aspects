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
  allContainment = builtins.mapAttrs (n: f: f n) {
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
  rowsOf =
    {
      members ? [ "x" ],
      cuts ? null,
      listed ? { },
      penCount ? 2,
      readPlain ? null,
      ...
    }@p:
    let
      defs = removeAttrs p [
        "members"
        "cuts"
        "listed"
        "penCount"
        "readPlain"
      ];
      containment = if penCount == 2 then removeAttrs allContainment [ "p2" ] else allContainment;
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
              sources = chain containment n;
            }) containment
          );
    in
    if readPlain == null then
      relation.byNode
    else
      let
        e = tree.${readPlain};
        entry.T.marks =
          (genMerge.evalModuleTree { } [
            {
              options.marks = genMerge.mkOption {
                type = genMerge.types.listOf genMerge.types.str;
                default = [ ];
              };
            }
            e.T
          ]).config.marks;
      in
      builtins.mapAttrs (
        _: row:
        row
        // {
          vertices = row.vertices // {
            plain = { inherit entry; };
          };
        }
      ) relation.byNode;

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
    test-a-plain-class-ranks-independently-of-its-list = {
      expr =
        let
          listed.f = at ofPen;
          f = (doorOver listed).nodes.f // {
            writtenAlone = true;
          };
          define = T: { inherit T; };
          call =
            order: T: includes:
            has {
              inherit listed;
              readPlain = "x";
              x = order [
                {
                  T = { };
                  includes = genMerge.liftedMerge false [ ] [ f ];
                }
                (define T // includes)
              ];
            };
          direct = x: x;
          reverse = x: [
            (builtins.elemAt x 1)
            (builtins.head x)
          ];
          plain = {
            marks = [ "K" ];
          };
          cells = order: {
            forced = call order (force plain) { includes = force [ ]; };
            override = call order (genMerge.mkOverride 70 plain) { };
            weak = call order (genMerge.mkDefault plain) { };
            equal = call order plain { };
            wrapped = call order (genMerge.mkMerge [
              (genMerge.mkIf false (force (throw "losing class forced")))
              (genMerge.mkIf true (genMerge.mkOverride 70 plain))
            ]) { };
            disabled = call order (genMerge.mkMerge [
              (force (genMerge.mkIf false { marks = [ (throw "disabled class forced") ]; }))
              (genMerge.mkOverride 80 { marks = [ "J" ]; })
            ]) { };
            disabledOutside = call order (genMerge.mkMerge [
              (genMerge.mkIf false (force (throw "disabled class forced")))
              (genMerge.mkOverride 80 { marks = [ "J" ]; })
            ]) { };
            absent = call order (genMerge.mkMerge [
              (genMerge.mkIf false (force (throw "losing class forced")))
              (genMerge.mkDefault plain)
            ]) { };
          };
        in
        map cells [
          direct
          reverse
        ];
      expected =
        let
          winning = for [ "K" ] [ "K" ] [ "K" ];
          both = for [ "K" "fn-p0" "fn-p1" ] [ "K" "fn-p0" ] [ "K" "fn-p1" ];
          onlyFunction = for [ "fn-p0" "fn-p1" ] [ "fn-p0" ] [ "fn-p1" ];
          out = {
            forced = winning;
            override = winning;
            weak = onlyFunction;
            equal = both;
            wrapped = winning;
            disabled = onlyFunction;
            disabledOutside = for [ "J" ] [ "J" ] [ "J" ];
            absent = onlyFunction;
          };
        in
        [
          out
          out
        ];
    };
    test-a-listed-class-lift-ranks-for-each-pen = {
      expr =
        let
          call =
            penCount: selected:
            has {
              inherit penCount;
              x = [
                ({ desk, ... }: { includes = [ (alone ofPen) ]; })
                ({ pen, ... }: if selected pen then { T = force { marks = [ "K-${pen}" ]; }; } else { })
              ];
            };
        in
        builtins.concatMap
          (
            n:
            map (call n) [
              (p: p == "p0")
              (_: true)
              (_: false)
            ]
          )
          [
            2
            3
          ];
      expected = [
        (for [ "K-p0" "fn-p1" ] [ "K-p0" ] [ "fn-p1" ])
        (for [ "K-p0" "K-p1" ] [ "K-p0" ] [ "K-p1" ])
        (for [ "fn-p0" "fn-p1" ] [ "fn-p0" ] [ "fn-p1" ])
        ((for [ "K-p0" "fn-p1" "fn-p2" ] [ "K-p0" ] [ "fn-p1" ]) // { p2 = [ "fn-p2" ]; })
        ((for [ "K-p0" "K-p1" "K-p2" ] [ "K-p0" ] [ "K-p1" ]) // { p2 = [ "K-p2" ]; })
        ((for [ "fn-p0" "fn-p1" "fn-p2" ] [ "fn-p0" ] [ "fn-p1" ]) // { p2 = [ "fn-p2" ]; })
      ];
    };
    test-a-plain-include-may-have-a-key-named-like-the-class-marker = {
      expr =
        let
          tree =
            (mkSchemaEval {
              modules = [
                { config.aspects.x.includes = [ { writtenAtClassKey.description = "ordinary aspect data"; } ]; }
              ];
            }).config.aspects;
        in
        (builtins.head tree.x.includes).writtenAtClassKey.description;
      expected = "ordinary aspect data";
    };
    test-the-active-class-ranks-at-the-asker = {
      expr =
        let
          outcome =
            disabled:
            has {
              x = [
                ({ desk, ... }: { includes = [ (alone ofPen) ]; })
                ({ pen, ... }: {
                  T = genMerge.mkMerge [
                    disabled
                    (genMerge.mkOverride 80 { marks = [ "J-${pen}" ]; })
                  ];
                })
              ];
            };
          poison = {
            marks = [ (throw "disabled class payload read") ];
          };
        in
        {
          inside = outcome (force (genMerge.mkIf false poison));
          outside = outcome (genMerge.mkIf false (force poison));
          winning = has {
            x = [
              ({ desk, ... }: {
                includes = [ (alone ({ pen, ... }: throw "losing class function was applied")) ];
              })
              ({ pen, ... }: { T = force { marks = [ "K-${pen}" ]; }; })
            ];
          };
        };
      expected = {
        inside = for [ "fn-p0" "fn-p1" ] [ "fn-p0" ] [ "fn-p1" ];
        outside = for [ "J-p0" "J-p1" ] [ "J-p0" ] [ "J-p1" ];
        winning = for [ "K-p0" "K-p1" ] [ "K-p0" ] [ "K-p1" ];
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
