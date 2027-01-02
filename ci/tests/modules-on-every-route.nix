# WHAT AN ASPECT'S MODULES SAY HOLDS FOR EVERY INSTANCE OF IT, whatever shape its definitions have: plain, a guard, a
# function, mixed, or written in a list. Each row reads one body through every shape beside its plain twin, in which
# the guard or function is its own body. A desk d holds the pens p0 and p1. What a scope has are the marks of every
# instance it reaches, sorted; a content that refuses reads "refused".
{
  aspects,
  genAlgebra,
  genIdentity,
  genMerge,
  mkSchemaEval,
  ...
}:
let
  inherit (aspects) guard pred;
  inherit (genMerge)
    mkDefault
    mkForce
    mkIf
    mkOption
    mkOverride
    types
    ;
  inherit (builtins) attrNames attrValues concatMap;
  doorOver =
    nestedKeys:
    import ../fixtures/closure-door.nix {
      inherit aspects nestedKeys;
      T = genAlgebra.term genIdentity.hashIdentity;
    };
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
    everyone: n:
    let
      e = everyone.${n};
    in
    (if e.parent == null then { } else chain everyone e.parent) // { ${e.key} = e.identity; };
  sort = builtins.sort builtins.lessThan;
  tried =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "refused";
  classMarks =
    c:
    if c == null then
      [ ]
    else
      (genMerge.evalModuleTree { } [
        {
          options.marks = mkOption {
            type = types.listOf types.str;
            default = [ ];
          };
        }
        c
      ]).config.marks;
  marksAt =
    k: e:
    classMarks (e.${k} or null)
    ++ concatMap (x: if builtins.isAttrs x && !(x.__guard or false) then marksAt k x else [ ]) (
      e.includes or [ ]
    );
  # `defs.<aspect>`: a list, one for each module that defines it; a function of `desk` or `pen` is handed to the door.
  treeOf =
    {
      defs,
      modules ? [ ],
      keys ? { },
      schema ? { },
      # more pens of the desk
      pens ? [ ],
      # keys below which the door looks, and the properties of a list with them
      nestedKeys ? [ ],
    }:
    let
      everyone =
        containment
        // builtins.listToAttrs (
          map (name: {
            inherit name;
            value = entity "pen" "d" name;
          }) pens
        );
      sites = builtins.listToAttrs (
        concatMap (
          a:
          builtins.genList (i: {
            name = "${a}/${toString i}";
            value = builtins.elemAt defs.${a} i;
          }) (builtins.length defs.${a})
        ) (attrNames defs)
      );
      isClosure =
        f:
        builtins.isFunction f
        && builtins.any (k: builtins.functionArgs f ? ${k}) [
          "desk"
          "pen"
        ];
      functions = builtins.listToAttrs (
        concatMap (
          name:
          if isClosure sites.${name} then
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
      door = doorOver nestedKeys functions;
      cnf = {
        nodeKinds = [
          "desk"
          "pen"
        ];
        inherit (door) ref;
        aspectModules = modules;
        keySemantics = {
          T.category = "class";
          U.category = "class";
        }
        // keys;
      };
      written = builtins.genList (i: {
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
      values =
        if schema == { } then
          (mkSchemaEval (cnf // { modules = written; })).config.aspects
        else
          (
            let
              s = aspects.mkAspectSchema cnf;
            in
            genMerge.evalModuleTree { } (
              [
                (s.mkAspectModule { })
                { options.schema = s.schemaOption; }
                { schema.aspect = schema; }
              ]
              ++ written
            )
          ).config.aspects;
      relation =
        aspects.instancesFor cnf values
          {
            containment = everyone;
            suppliers = builtins.listToAttrs (
              map (n: {
                name = src n;
                value.${everyone.${n}.key} = n;
              }) (attrNames everyone)
            );
            cuts = { };
          }
          (
            builtins.mapAttrs (n: _: {
              members = [ "x" ];
              sources = chain everyone n;
            }) everyone
          );
    in
    {
      inherit cnf values relation;
      facts = aspects.graphFacts cnf values;
    };
  rowAt = n: p: (treeOf p).relation.byNode.${n};
  entriesAt = n: p: map (v: v.entry) (attrValues (rowAt n p).vertices);
  # the marks of class `k` at scope `n`, over every instance there
  has = has' "T";
  has' =
    k: n: p:
    tried (
      let
        row = rowAt n p;
        lost = row.outranked.${k} or { };
      in
      sort (
        concatMap (
          i:
          let
            inherit (row.vertices.${i}) entry;
          in
          # a class that another part of the aspect outranks is left out, as a reader leaves it out
          marksAt k (if lost ? ${i} then entry // { ${k} = null; } else entry)
        ) (attrNames row.vertices)
      )
    );
  twin' = k: p: tried (sort (marksAt k (treeOf p).values.x));
  the =
    k: p:
    let
      es = entriesAt "d" p;
    in
    (builtins.head es).${k} or (genMerge.mkMerge [ ]);

  m = x: { T.marks = [ x ]; };
  on = guard (pred.has "desk");
  off = guard (pred.eq [ "desk" ] "another");
  perDesk = body: { desk, ... }: body;
  perPen = body: { pen, ... }: body;
  named = f: { name, ... }: { config = mkIf (name == "x") f; };
  class = {
    T.marks = [ "am" ];
  };
  routes = body: {
    guard = [ (on body) ];
    function = [ (perDesk body) ];
    beside = [
      (m "p")
      (on body)
    ];
    two = [
      (on body)
      (perDesk (m "q"))
    ];
  };
  twins = body: rec {
    guard = [ body ];
    function = guard;
    beside = [
      (m "p")
      body
    ];
    two = [
      body
      (m "q")
    ];
  };
  # every route and every twin of one body under `p`, a class read
  through = k: p: body: {
    got = builtins.mapAttrs (_: x: has' k "d" (p // { defs.x = x; })) (routes body);
    twin = builtins.mapAttrs (_: x: twin' k (p // { defs.x = x; })) (twins body);
  };
  row = k: p: body: expected: {
    expr = through k p body;
    expected = {
      got = expected;
      twin = expected;
    };
  };
  alike = v: {
    guard = v;
    function = v;
    beside = sort (v ++ [ "p" ]);
    two = sort (v ++ [ "q" ]);
  };
  split = p: defs: {
    desk = has "d" (p // { defs.x = defs; });
    pen = has "p0" (p // { defs.x = defs; });
  };
  fn = { lib, ... }: m "f";
  # the marks at the desk, of a plain aspect too, which is no instance
  held = p: if (treeOf p).values.x.__guard or false then has "d" p else twin' "T" p;
  besideFunctions = {
    alone = [ ];
    plain = [ (m "b") ];
    guard = [ (on (m "b")) ];
    desk = [ (perDesk (m "b")) ];
    pen = [ (perPen (m "b")) ];
    function = [ ({ config, ... }: m "b") ];
    offGuard = [ (off (m "b")) ];
    three = [
      (m "p")
      (on (m "b"))
    ];
    listed = [ (on { includes = [ (m "b") ]; }) ];
  };
  reads = { config, ... }: { T.marks = [ "am ${config.description}" ]; };
  reads' = { name, config, ... }: { T.marks = mkIf (name == "a") [ "am ${config.description}" ]; };
in
{
  flake.tests.modules-on-every-route = {
    # ── the one fold ──
    test-a-class = row "T" { modules = [ class ]; } (m "b") (alike [
      "am"
      "b"
    ]);
    test-a-list = row "T" { modules = [ (named { includes = [ (m "child") ]; }) ]; } (m "b") (alike [
      "b"
      "child"
    ]);
    test-a-child-is-an-aspect-too =
      row "T" { modules = [ class ]; }
        {
          includes = [ (m "c") ];
        }
        {
          guard = [
            "am"
            "am"
            "c"
          ];
          function = [
            "am"
            "am"
            "c"
          ];
          beside = [
            "am"
            "am"
            "c"
            "p"
          ];
          two = [
            "am"
            "am"
            "c"
            "q"
          ];
        };
    test-a-module-asks-what-the-instance-says = {
      expr = {
        said = (through "T" { modules = [ reads ]; } { description = "B"; }).got;
        where =
          (through "T" {
            modules = [
              ({ config, ... }: { T.marks = mkIf (config.description == "B") [ "am" ]; })
            ];
          } { description = "C"; }).got;
      };
      expected = {
        said = alike [ "am B" ];
        where = alike [ ];
      };
    };
    test-a-module-that-forces =
      row "T" { modules = [ { T = mkForce { marks = [ "amF" ]; }; } ]; } (m "b")
        {
          guard = [ "amF" ];
          function = [ "amF" ];
          beside = [ "amF" ];
          two = [ "amF" ];
        };
    test-a-module-s-default =
      row "T" { modules = [ { T = mkDefault { marks = [ "amD" ]; }; } ]; } (m "b")
        (alike [
          "b"
        ]);
    test-an-option-with-its-setting = row "T" {
      modules = [
        (
          { config, ... }:
          {
            options.level = mkOption {
              type = types.int;
              default = 1;
              apply = x: x * 10;
            };
            config.T.marks = [ "level ${toString config.level}" ];
          }
        )
      ];
    } { level = 2; } (alike [ "level 20" ]);
    # a typed channel keeps the form its reader merges at its option
    test-a-channel = {
      expr =
        let
          option = mkOption {
            type = types.listOf types.str;
            default = [ "none" ];
          };
          at =
            module: defs:
            (genMerge.evalModuleTree { } [
              { options.chan = option; }
              {
                chan = the "chan" {
                  modules = [ module ];
                  keys.chan = {
                    category = "channel";
                    inherit option;
                  };
                  defs.x = defs;
                };
              }
            ]).config.chan;
        in
        {
          both = at { chan = [ "am" ]; } [ (on { chan = [ "b" ]; }) ];
          forced = at { chan = mkForce [ "am" ]; } [
            (on { chan = [ "b" ]; })
            (m "p")
          ];
          lost = at { chan = mkDefault [ "am" ]; } [ (on { chan = [ "b" ]; }) ];
          alone = at class [ (on { chan = [ "b" ]; }) ];
          unsaid = at class [ (on (m "b")) ];
        };
      expected = {
        both = [
          "am"
          "b"
        ];
        forced = [ "am" ];
        lost = [ "b" ];
        alone = [ "b" ];
        unsaid = [ "none" ];
      };
    };
    # ── whether the aspect is there ──
    # A guard decides it, and with no definition that holds there is nothing for a module to write into. An off guard
    # beside a plain definition takes nothing away.
    test-off = {
      expr = {
        alone = has "d" {
          modules = [ class ];
          defs.x = [ (off (m "b")) ];
        };
        both = has "d" {
          modules = [ class ];
          defs.x = [
            (off (m "b"))
            (off (m "c"))
          ];
        };
        beside = has "d" {
          modules = [ class ];
          defs.x = [
            (m "p")
            (off (m "b"))
          ];
        };
      };
      expected = {
        alone = [ ];
        both = [ ];
        beside = [
          "am"
          "p"
        ];
      };
    };
    # ── one that is written in a list ──
    test-written-in-a-list = {
      expr = has "d" {
        modules = [ class ];
        defs.x = [ { includes = [ (on (m "b")) ]; } ];
      };
      expected = [
        "am"
        "b"
      ];
    };
    # ── an aspect that stands at a desk and, for some definitions, at its pens ──
    # The modules are in the part held at the desk. At a pen all of it is held, and they are there once as well.
    test-once-where-the-aspect-stands = {
      expr = {
        plain = split { modules = [ class ]; } [
          (m "p")
          (perPen (m "u"))
        ];
        function = split { modules = [ class ]; } [
          (perDesk (m "p"))
          (perPen (m "u"))
        ];
        each = split { modules = [ class ]; } [ (perPen (m "u")) ];
      };
      expected = {
        plain = {
          desk = [
            "am"
            "p"
            "u"
            "u"
          ];
          pen = [
            "am"
            "p"
            "u"
          ];
        };
        function = {
          desk = [
            "am"
            "p"
            "u"
            "u"
          ];
          pen = [
            "am"
            "p"
            "u"
          ];
        };
        each = {
          desk = [
            "am"
            "u"
            "u"
          ];
          pen = [
            "am"
            "u"
          ];
        };
      };
    };
    # An aspect that is a function of the pen is one aspect for the desk that reads it: what the modules write is there
    # once, for two pens and for three, listed by name or written in the list, whichever way leads to it.
    test-once-for-who-reads-it = {
      expr =
        let
          marked = named' "a" { T.marks = [ "am" ]; };
          named' = n: f: { name, ... }: { config = mkIf (name == n) f; };
          u = perPen' (pen: m pen);
          perPen' = f: { pen, ... }: f pen;
          at =
            modules: defs:
            builtins.mapAttrs (_: pens: has "d" { inherit modules defs pens; }) {
              two = [ ];
              three = [ "p2" ];
            }
            // {
              pen = has "p0" { inherit modules defs; };
            };
          lists = x: { x = [ (on { includes = x; }) ]; };
        in
        {
          name = at [ marked ] (lists [ "a" ] // { a = [ u ]; });
          place = at [ class ] { x = [ (perDesk { includes = [ u ]; }) ]; };
          ways = at [ marked ] (
            lists [
              "a"
              "b"
            ]
            // {
              a = [ u ];
              b = [ (perPen { includes = [ "a" ]; }) ];
            }
          );
          child = at [ (named' "a" { includes = [ (m "child") ]; }) ] (lists [ "a" ] // { a = [ u ]; });
          forced = at [ (named' "a" { T = mkForce { marks = [ "amF" ]; }; }) ] (
            lists [ "a" ] // { a = [ u ]; }
          );
          default = at [ (named' "a" { T = mkDefault { marks = [ "amD" ]; }; }) ] (
            lists [ "a" ] // { a = [ u ]; }
          );
          alike = at [ reads' ] (
            lists [ "a" ] // { a = [ (perPen' (pen: m pen // { description = "B"; })) ]; }
          );
          apart = at [ reads' ] (
            lists [ "a" ] // { a = [ (perPen' (pen: m pen // { description = pen; })) ]; }
          );
        };
      expected =
        let
          with' = xs: {
            two = sort (
              xs
              ++ [
                "p0"
                "p1"
              ]
            );
            three = sort (
              xs
              ++ [
                "p0"
                "p1"
                "p2"
              ]
            );
            pen = sort (xs ++ [ "p0" ]);
          };
          only = v: {
            two = v;
            three = v;
            pen = v;
          };
        in
        {
          name = with' [ "am" ];
          place = with' [
            "am"
            "am"
          ];
          ways = with' [ "am" ];
          child = with' [ "child" ];
          forced = only [ "amF" ];
          default = with' [ ];
          alike = with' [ "am B" ];
          apart = {
            two = "refused";
            three = "refused";
            pen = [
              "am p0"
              "p0"
            ];
          };
        };
    };
    # An aspect written in a pen's function is one of its own, and the modules are for it there too.
    test-written-in-a-function-of-the-pen = {
      expr = has "d" {
        modules = [ class ];
        defs.x = [
          (m "p")
          (perPen { includes = [ (m "c") ]; })
        ];
      };
      expected = [
        "am"
        "am"
        "am"
        "c"
        "c"
        "p"
      ];
    };
    # What a module cuts is cut for the whole aspect, for the lists of its pens' definitions too.
    test-a-module-s-cut-reaches-what-stands-below = {
      expr =
        let
          at =
            x:
            (rowAt "d" {
              modules = [ (named { without = [ "q" ]; }) ];
              keys.without.category = "cut";
              defs = {
                x = x ++ [ (perPen { includes = [ "q" ]; }) ];
                q = [ (on (m "q")) ];
              };
            }).vertices;
          reached = v: builtins.any (e: marksAt "T" e.entry == [ "q" ]) (attrValues v);
        in
        {
          alone = reached (at [ ]);
          held = reached (at [ (m "p") ]);
          forThePens =
            reached
              (rowAt "d" {
                modules = [
                  ({ name, config, ... }: { config.without = mkIf (name == "x" && config.U != null) [ "q" ]; })
                ];
                keys.without.category = "cut";
                defs = {
                  x = [
                    (m "p")
                    (perPen {
                      U.marks = [ "h" ];
                      includes = [ "q" ];
                    })
                  ];
                  q = [ (on (m "q")) ];
                };
              }).vertices;
        };
      expected = {
        alone = false;
        held = false;
        forThePens = false;
      };
    };
    # What the pens' definition says changes what the module writes at the desk, where it says the same for every pen.
    test-what-a-definition-below-changes = {
      expr =
        let
          u = body: [
            (m "p")
            (perPen (m "u" // body))
          ];
          when = { config, ... }: { T.marks = mkIf (config.description == "B") [ "am" ]; };
          other = { config, ... }: {
            T.marks = [ "am" ];
            U.marks = [ "of ${config.description}" ];
          };
          p = {
            modules = [ other ];
            defs.x = u { description = "B"; };
          };
        in
        {
          value = split { modules = [ reads ]; } (u {
            description = "B";
          });
          condition = split { modules = [ when ]; } (u {
            description = "B";
          });
          sameCondition = split { modules = [ when ]; } (u {
            description = "C";
          });
          sameValue = split { modules = [ reads ]; } [
            (m "p" // { description = "B"; })
            (perPen (m "u" // { description = "B"; }))
          ];
          inAFunction =
            split
              {
                modules = [
                  ({ config, ... }: { T = { ... }: { marks = [ "am ${config.description}" ]; }; })
                ];
              }
              (u {
                description = "B";
              });
          option = has "d" {
            modules = [
              (
                { config, ... }:
                {
                  options.level = mkOption {
                    type = types.int;
                    default = 1;
                  };
                  config.T.marks = [ "level ${toString config.level}" ];
                }
              )
            ];
            defs.x = u { level = 2; };
          };
          notAsked = split { modules = [ reads ]; } (u { });
          otherClass = {
            T = has' "T" "d" p;
            U = has' "U" "d" p;
          };
          whetherThereIsContent = has' "U" "d" {
            modules = [ ({ config, ... }: { U.marks = mkIf (config.T != null) [ "am" ]; }) ];
            defs.x = [
              { U.marks = [ "p" ]; }
              (perPen (m "u"))
            ];
          };
        };
      expected =
        let
          served = more: {
            desk = sort (
              more
              ++ [
                "p"
                "u"
                "u"
              ]
            );
            pen = sort (
              more
              ++ [
                "p"
                "u"
              ]
            );
          };
        in
        {
          value = served [ "am B" ];
          condition = served [ "am" ];
          sameCondition = served [ ];
          sameValue = served [ "am B" ];
          inAFunction = served [ "am B" ];
          option = [
            "level 2"
            "p"
            "u"
            "u"
          ];
          notAsked = served [ "am Aspect x" ];
          otherClass = {
            T = [
              "am"
              "p"
              "u"
              "u"
            ];
            U = [ "of B" ];
          };
          whetherThereIsContent = [
            "am"
            "p"
          ];
        };
    };
    # For each pen everything is folded, and what survives of the module's content is kept: it loses to what outranks it there,
    # and takes away what it outranks there. Two pens that differ in it are refused; what loses for both is no difference.
    test-what-survives-for-each-pen = {
      expr =
        let
          at =
            f: held: own:
            has "d" {
              modules = [ ({ name, config, ... }: { config = mkIf (name == "x") (f config); }) ];
              defs = {
                x = (if held == null then [ ] else [ held ]) ++ [ own ];
                w = [ (on (m "w")) ];
                k = [ (on (m "k")) ];
              };
            };
          z = v: c: mkIf (c.description == "Z") v;
          bare = v: c: mkIf (c.U == null) v;
          own = f: { pen, ... }: f pen;
          u = perPen { U.marks = [ "h" ]; };
          listed = m "p" // {
            includes = [ "w" ];
          };
        in
        {
          defaultLoses = at (z { T = mkDefault { marks = [ "am" ]; }; }) { includes = [ "w" ]; } (
            own (pen: m pen // { description = "Z"; })
          );
          defaultLosesAlone = at (z { T = mkDefault { marks = [ "am" ]; }; }) null (
            own (pen: m pen // { description = if pen == "p1" then "n" else "Z"; })
          );
          forceWins = at (z (m "am")) (m "p") (
            own (pen: {
              T = mkForce { marks = [ pen ]; };
              description = "Z";
            })
          );
          forcedHere = at (z { T = mkForce { marks = [ "am" ]; }; }) (m "p" // { description = "Z"; }) (
            own (pen: m pen // { description = mkForce "n"; })
          );
          forcedHome = at (bare { T = mkForce { marks = [ "am" ]; }; }) (m "p") u;
          forcedHomeU = at (bare { T = mkForce { marks = [ "am" ]; }; }) (m "p") (
            perPen (m "u" // { U.marks = [ "h" ]; })
          );
          forcedList = at (bare { includes = mkForce [ "k" ]; }) listed u;
          forcedListEmpty = at (bare { includes = mkForce [ ]; }) listed u;
          forcedEmpty = at (bare { T = mkForce { }; }) (m "p") u;
          plainUnset = at (bare (m "am")) (m "p") u;
          # the same modules where the condition holds for the pens alone
          forcesForThem = at (c: mkIf (c.U != null) { T = mkForce { marks = [ "am" ]; }; }) (m "p") (
            perPen (m "u" // { U.marks = [ "h" ]; })
          );
          emptiesTheList = at (c: mkIf (c.U != null) { includes = mkForce [ ]; }) listed u;
          # a list that the module gives by default yields to the pens' own; one that the desk gives so does not
          defaultList = at (_: { includes = mkDefault [ "k" ]; }) (m "p") (perPen {
            includes = [ "w" ];
          });
          defaultListUnasked = has "d" {
            modules = [ { includes = mkDefault [ "k" ]; } ];
            defs = {
              x = [
                (m "p")
                (perPen { includes = [ "w" ]; })
              ];
              w = [ (on (m "w" // { includes = [ ]; })) ];
              k = [ (on (m "k" // { includes = [ ]; })) ];
            };
          };
          # the function at a class key that the door keeps beside a forced list stays there, once
          keptBesideAList =
            map
              (
                modules:
                has "d" {
                  inherit modules;
                  nestedKeys = [ "none" ];
                  defs = {
                    x = [
                      (perDesk {
                        includes = genMerge.liftedMerge true (mkForce [ "w" ]) [
                          {
                            writtenAtClassKey = "T";
                            fn = { desk, ... }: { marks = [ "of ${desk}" ]; };
                          }
                        ];
                      })
                      u
                    ];
                    w = [ (on (m "w")) ];
                    k = [ (on (m "k")) ];
                  };
                }
              )
              [
                [ (named { includes = [ "k" ]; }) ]
                [ (named { includes = mkForce [ "k" ]; }) ]
                [ (named { includes = mkOverride 40 [ "k" ]; }) ]
              ];
          # one pen writes a list and the other none, and the module writes none for either; beside the desk's empty default
          # stands the option's own, which is nobody's
          listOfOne =
            at (bare { includes = [ "k" ]; }) (m "p" // { includes = genMerge.mkOptionDefault [ ]; })
              (
                own (pen: {
                  U.marks = [ "h" ];
                  ${if pen == "p0" then "includes" else null} = [ "w" ];
                })
              );
          # the module's order among the definitions stays
          ordered = builtins.filter (l: l != [ ]) (
            map (e: e.includes or [ ]) (
              entriesAt "d" {
                modules = [
                  (
                    { name, config, ... }:
                    {
                      includes = mkIf (name == "x" && config.U != null) (genMerge.mkBefore [ "k" ]);
                    }
                  )
                ];
                defs = {
                  x = [
                    { includes = [ "w" ]; }
                    u
                  ];
                  w = [ (m "w") ];
                  k = [ (m "k") ];
                };
              }
            )
          );
          # the class of the desk is one contest: what a pen forces away is there for none
          forcedByOne = at (c: { T.marks = [ c.description ]; }) (m "p") (
            own (pen: {
              T = (if pen == "p0" then mkForce else (x: x)) { marks = [ pen ]; };
              description = pen;
            })
          );
          desksDefaultList = at (bare { }) (m "p" // { includes = mkDefault [ "k" ]; }) (perPen {
            U.marks = [ "h" ];
            includes = [ "w" ];
          });
          # a guard that holds for one pen: the other is asked too
          ofOnePen = at (z (m "am")) (m "p") (guard (pred.eq [ "pen" ] "p0") { description = "Z"; });
          ofOnePenAlike = at (z (m "am")) (m "p" // { description = "Z"; }) (
            guard (pred.eq [ "pen" ] "p0") { description = mkForce "Z"; }
          );
        };
      expected =
        let
          pens =
            xs:
            xs
            ++ [
              "p0"
              "p1"
            ];
        in
        {
          defaultLoses = pens [ ] ++ [ "w" ];
          defaultLosesAlone = pens [ ];
          forceWins = pens [ ];
          forcedHere = pens [ "p" ];
          forcedHome = [ "p" ];
          forcedHomeU = [
            "p"
            "u"
            "u"
          ];
          forcedList = [
            "p"
            "w"
          ];
          forcedListEmpty = [
            "p"
            "w"
          ];
          forcedEmpty = [ "p" ];
          plainUnset = [ "p" ];
          forcesForThem = [ "am" ];
          emptiesTheList = [ "p" ];
          defaultList = [
            "p"
            "w"
          ];
          defaultListUnasked = [
            "p"
            "w"
          ];
          keptBesideAList = [
            [
              "of d"
              "w"
            ]
            [
              "k"
              "of d"
              "w"
            ]
            [
              "k"
              "of d"
            ]
          ];
          listOfOne = [
            "p"
            "w"
          ];
          ordered = [
            [
              "k"
              "w"
            ]
          ];
          forcedByOne = [ "p0" ];
          desksDefaultList = [
            "k"
            "p"
            "w"
          ];
          ofOnePen = "refused";
          ofOnePenAlike = [
            "am"
            "p"
          ];
        };
    };
    # A definition of a module that adds nothing to what a pen has, and takes nothing from it, is none for that pen. So the
    # desk is served where one thing said there gives each pen what its own fold gives it, and refused where none does.
    test-what-says-nothing-for-a-pen =
      let
        at = among [ ];
        among =
          pens: modules: held: own:
          has "d" {
            inherit pens;
            modules = map (
              f:
              { name, config, ... }:
              {
                config = mkIf (name == "x") (f config);
              }
            ) modules;
            defs = {
              x = (if held == null then [ ] else [ held ]) ++ [ ({ pen, ... }: own pen) ];
              w = [ (on (m "w")) ];
              k = [ (on (m "k")) ];
              q = [ (on (m "q")) ];
              l = [ { includes = [ "w" ]; } ];
            };
          };
        # the module speaks for the pen p0 alone, or for p1 alone
        z = v: c: mkIf (c.description == "Z") v;
        other = v: c: mkIf (c.description != "Z") v;
        list = xs: { includes = xs; };
        says = pen: { description = if pen == "p0" then "Z" else "n"; };
        both = body: pen: says pen // body;
        each =
          a: b: pen:
          says pen // (if pen == "p0" then a else b);
        p = m "p";
        listed = m "p" // list [ "w" ];
        u = {
          U.marks = [ "h" ];
        };
        pw = [
          "p"
          "w"
        ];
        # a function written at the class key, as the door hands it
        fn = {
          includes = [
            {
              writtenAtClassKey = "T";
              writtenAlone = true;
              fn = { pen, ... }: { marks = [ "of ${pen}" ]; };
            }
          ];
        };
      in
      {
        expr = {
          emptyPlainList = at [ (z (list [ ])) ] listed says;
          emptyDefaultList = at [ (z (list (mkDefault [ ]))) ] p says;
          emptyForcedListNone = at [ (z (list (mkForce [ ]))) ] p says;
          emptyForcedListTakes = at [ (z (list (mkForce [ ]))) ] listed says;
          listedAlready = at [ (z (list [ "w" ])) ] listed says;
          listedAnew = at [ (z (list [ "k" ])) ] listed says;
          # one aspect, named by its key, by its value or by a reference: those that are not served
          listedOtherwise =
            let
              inherit
                (treeOf {
                  defs = {
                    w = [ (on (m "w")) ];
                    l = [ { includes = [ "w" ]; } ];
                  };
                })
                values
                ;
              ways = {
                guard = at [ (z (list [ "w" ])) ] p (both (list [ values.w ]));
                guardTwice = at [ (z (list [ values.w ])) ] p (both (list [ values.w ]));
                aspect = at [ (z (list [ "l" ])) ] p (both (list [ values.l ]));
                aspectTwice = at [ (z (list [ values.l ])) ] p (both (list [ "l" ]));
                reference = at [ (z (list [ "w" ])) ] p (both (list [ (aspects.keyRef { path = [ "w" ]; }) ]));
              };
            in
            builtins.filter (k: ways.${k} != pw) (attrNames ways);
          emptyClass = at [ (z { T = { }; }) ] p says;
          emptyClassDefault = at [ (z { T = mkDefault { }; }) ] u says;
          emptyClassInIf = at [ (z { T = mkIf true { }; }) ] p says;
          # a force takes where there is something to take
          forcedClassNone = at [ (z { T = mkForce { }; }) ] u says;
          forcedClassTakes = at [ (z { T = mkForce { }; }) ] p says;
          forcedClassOverEmpty = at [ (z { T = mkForce { }; }) ] u (each { T = { }; } (m "p1"));
          forcedClassOfOne = at [ (other { T = mkForce { }; }) ] u (each { } (m "p1"));
          forcedClassTakesAFunction = at [ (z { T = mkForce { }; }) ] u (both fn);
          forcedClassLeavesAFunction = at [ (z { T = mkForce { }; }) ] u (each { } fn);
          forcedClassTakesTheOnlyFunction = at [ (other { T = mkForce { }; }) ] u (each { } fn);
          # one content of two modules, where a third thing is nothing
          besideContent = at [
            (z { T = { }; })
            (_: m "am")
          ] p says;
          # one module takes what another writes
          takesAModule = at [
            (z { T = mkForce { }; })
            (_: m "am")
          ] u says;
          # what one pen lists itself and the module lists for the other
          listedByOne = at [ (other (list [ "w" ])) ] p (each (list [ "w" ]) { });
          forcedForOne = at [ (other (list (mkForce [ "w" ]))) ] p (each (list [ "w" ]) (list [ "k" ]));
          forcedTheSame = at [ (z (list (mkForce [ "w" ]))) ] p (both (list [ "w" ]));
          forcedFewer = at [ (z (list (mkForce [ "w" ]))) ] p (
            both (list [
              "w"
              "k"
            ])
          );
          eachItsOwn = at [ (c: list [ (if c.description == "Z" then "w" else "k") ]) ] p (
            each (list [ "w" ]) (list [ "k" ])
          );
          eachItsOwnForced = at [ (c: list (mkForce [ (if c.description == "Z" then "w" else "k") ])) ] p (
            each (list [ "w" ]) (list [ "k" ])
          );
          partly = at [ (c: list ([ "k" ] ++ (if c.description == "Z" then [ "w" ] else [ ]))) ] listed says;
          eachItsOwnBeside = at [
            (c: list [ (if c.description == "Z" then "w" else "k") ])
            (_: list [ "q" ])
          ] p (each (list [ "w" ]) (list [ "k" ]));
          # a list that the other pen's own outranks is nothing to it
          outranked = at [ (other (list [ "k" ])) ] p (each (list (mkForce [ "w" ])) { });
          # a class is one contest: what one pen's own force outranks is there for none
          outrankedByAnother =
            among
              [ "p2" ]
              [
                (c: { T = mkIf (c.description == "Z") (mkForce { }); })
                (c: { T = mkIf (c.description == "am") { marks = [ "am" ]; }; })
              ]
              u
              (pen: {
                description =
                  {
                    p0 = "Z";
                    p1 = "n";
                    p2 = "am";
                  }
                  .${pen};
                ${if pen == "p1" then "T" else null} = mkForce { marks = [ pen ]; };
              });
          # an aspect written there is one that nobody has yet
          writtenThere = at [ (z (list [ (m "c") ])) ] listed says;
          writtenThereForBoth = at [
            (z (list [ "w" ]))
            (_: list [ (m "c") ])
          ] listed says;
          # the desk's default list stays beside the pens' own, and a list that takes nothing from a pen leaves it there
          deskList = at [ (_: list (mkForce [ ])) ] (p // list (mkDefault [ "w" ])) (
            both (list (mkForce [ "k" ]))
          );
          writtenThereUnlike = at [
            (z (list [ "w" ]))
            (c: list [ (m c.description) ])
          ] listed says;
          nothingHeld = at [ (z (list (mkForce [ ]))) ] null (pen: says pen // m pen);
          nothingHeldTakes = at [ (z (list (mkForce [ ]))) ] null (pen: says pen // listed);
          # what a class says is not read for another class, though a function stands at its key, and an aspect written in
          # the list is not opened
          unread = has' "U" "d" {
            modules = [
              (
                { name, config, ... }:
                {
                  config = mkIf (name == "x") {
                    T = mkIf (config.description == "Z") (throw "read");
                    includes = [
                      {
                        T = throw "read";
                        U.marks = [ "c" ];
                      }
                    ]
                    ++ (if config.description == "Z" then [ "x2" ] else [ ]);
                  };
                }
              )
            ];
            defs = {
              x = [
                (u // list [ "x2" ])
                ({ pen, ... }: says pen // fn)
              ];
              x2 = [ (on { U.marks = [ "h2" ]; }) ];
            };
          };
          # below its head a class is not opened: an empty list within is not seen
          emptyWithin = at [ (z { T.marks = [ ]; }) ] p says;
        };
        expected = {
          emptyPlainList = pw;
          emptyDefaultList = [ "p" ];
          emptyForcedListNone = [ "p" ];
          emptyForcedListTakes = "refused";
          listedAlready = pw;
          listedAnew = "refused";
          listedOtherwise = [ ];
          emptyClass = [ "p" ];
          emptyClassDefault = [ ];
          emptyClassInIf = [ "p" ];
          forcedClassNone = [ ];
          forcedClassTakes = "refused";
          forcedClassOverEmpty = [ "p1" ];
          forcedClassOfOne = [ ];
          forcedClassTakesAFunction = "refused";
          forcedClassLeavesAFunction = [ "of p1" ];
          forcedClassTakesTheOnlyFunction = [ ];
          besideContent = [
            "am"
            "p"
          ];
          takesAModule = "refused";
          listedByOne = pw;
          forcedForOne = pw;
          forcedTheSame = pw;
          forcedFewer = "refused";
          eachItsOwn = [
            "k"
            "p"
            "w"
          ];
          eachItsOwnForced = [
            "k"
            "p"
            "w"
          ];
          partly = [
            "k"
            "p"
            "w"
          ];
          eachItsOwnBeside = [
            "k"
            "p"
            "q"
            "w"
          ];
          outranked = [
            "k"
            "p"
            "w"
          ];
          outrankedByAnother = [ "p1" ];
          writtenThere = "refused";
          writtenThereUnlike = "refused";
          writtenThereForBoth = [
            "c"
            "p"
            "w"
          ];
          deskList = [
            "k"
            "p"
            "w"
          ];
          nothingHeld = [
            "p0"
            "p1"
          ];
          nothingHeldTakes = "refused";
          unread = [
            "c"
            "h"
            "h2"
          ];
          emptyWithin = "refused";
        };
      };
    # A function written at a class key is content of its class that only stands in the list. What a module's list takes away or
    # keeps never decides about it: it is there once for each who asks, and a module that forces its class takes it away. No
    # module is for it, and a module that asks for the list or the class is told what the definition wrote.
    test-a-class-function-and-a-module-s-list = {
      expr =
        let
          fn = alone: {
            writtenAtClassKey = "T";
            ${if alone then "writtenAlone" else null} = true;
            fn = { pen, ... }: { marks = [ "of ${pen}" ]; };
          };
          deskFn = {
            writtenAtClassKey = "T";
            fn = { desk, ... }: { marks = [ "of ${desk}" ]; };
          };
          at =
            f: defs:
            has "d" {
              nestedKeys = [ "none" ];
              modules = [ ({ name, config, ... }: { config = mkIf (name == "a") (f config); }) ];
              defs = {
                x = [ (on { includes = [ "a" ]; }) ];
                w = [ (on (m "w")) ];
                k = [ (on (m "k")) ];
                a = defs;
              };
            };
          ofPens = [ (perPen { includes = [ (fn true) ]; }) ];
          listed = f: [
            (perPen {
              includes = [
                "w"
                f
              ];
            })
          ];
          # the door's list beside one with a priority
          kept = priority: {
            includes = genMerge.liftedMerge true (priority [ "w" ]) [ deskFn ];
          };
          force = l: _: { includes = mkForce l; };
          every = { ... }: { T.marks = [ "am" ]; };
        in
        {
          emptyForced = at (force [ ]) ofPens;
          sameList = at (force [ "w" ]) (listed (fn false));
          otherList = at (force [ "k" ]) (listed (fn false));
          deskFunction = at (force [ "w" ]) (listed deskFn);
          forcedClass = at (_: { T = mkForce { marks = [ "am" ]; }; }) ofPens;
          defaultClass = at (_: { T = mkDefault { marks = [ "am" ]; }; }) ofPens;
          besidePlain = at (_: { includes = [ "w" ]; }) [
            (m "p")
            (perDesk (kept mkDefault))
          ];
          alone = at (_: { includes = [ "w" ]; }) [ (perDesk (kept mkDefault)) ];
          weakerList = at (_: { includes = mkDefault [ "k" ]; }) [
            (m "p")
            (perDesk (kept (x: x)))
          ];
          asksTheList = at (c: {
            U.marks = mkIf (c.includes != [ ]) [ "am" ];
            T = mkIf (c.includes != [ ]) (mkForce { });
          }) ofPens;
          asksTheClass = at (c: { includes = mkIf (c.T == null) [ "k" ]; }) ofPens;
          # the same at the desk, where nobody stands below
          defaultClassAtTheDesk = at (_: { T = mkDefault { marks = [ "am" ]; }; }) [
            (perDesk {
              includes = [ (deskFn // { writtenAlone = true; }) ];
            })
          ];
          asksAtTheDesk = at (c: { T = mkIf (c.includes != [ ]) (mkForce { }); }) [
            (perDesk {
              includes = [ (deskFn // { writtenAlone = true; }) ];
            })
          ];
          # a module that asks nothing writes the same default
          defaultClassUnasked = has "d" {
            modules = [ { T = mkDefault { marks = [ "am" ]; }; } ];
            defs.x = [ (perDesk { includes = [ (deskFn // { writtenAlone = true; }) ]; }) ];
          };
          # nothing held at the desk, and the module forces the class for one pen alone: the other class is served
          otherClassOfThePens =
            let
              p = {
                modules = [
                  (
                    { name, config, ... }:
                    {
                      T = mkIf (name == "a" && config.description == "p0") (mkForce {
                        marks = [ "am" ];
                      });
                    }
                  )
                ];
                defs = {
                  x = [ (on { includes = [ "a" ]; }) ];
                  a = [
                    (
                      { pen, ... }:
                      {
                        description = pen;
                        U.marks = [ "h" ];
                        includes = [ (fn true) ];
                      }
                    )
                  ];
                };
              };
            in
            {
              T = has' "T" "d" p;
              U = has' "U" "d" p;
            };
          # a pen's function makes no list, so the module's default stands
          noListOfThePens = at (_: { includes = mkDefault [ "k" ]; }) ([ (m "p") ] ++ ofPens);
          noModuleIsForIt = has "d" {
            modules = [ every ];
            defs.x = [
              (on (m "h"))
              (perPen { includes = [ (fn true) ]; })
              (perPen { U.marks = [ "h" ]; })
            ];
          };
          # an aspect written in the list, at the desk and by the pens, is folded as one that is listed by name
          inPlace =
            let
              place =
                of: f: child:
                has "d" {
                  modules = [
                    ({ name, config, ... }: { config = mkIf (name != "x" && name != "w" && name != "k") (f config); })
                  ];
                  defs = {
                    x = [ (of { includes = [ child ]; }) ];
                    w = [ (on (m "w")) ];
                    k = [ (on (m "k")) ];
                  };
                };
              child = {
                includes = [
                  "w"
                  deskFn
                ];
              };
              lone.includes = [ (deskFn // { writtenAlone = true; }) ];
            in
            {
              forced = place perDesk (force [ "k" ]) child;
              forcedByPens = place perPen (force [ "k" ]) child;
              defaultList = place perPen (_: { includes = mkDefault [ "k" ]; }) child;
              forcedClass = place perDesk (_: { T = mkForce { marks = [ "am" ]; }; }) child;
              defaultClass = place perDesk (_: { T = mkDefault { marks = [ "am" ]; }; }) child;
              asks = place perDesk (c: { T = mkIf (c.includes != [ ]) (mkForce { }); }) lone;
            };
          # a class that is refused refuses no other, though the function stands in the list
          otherClass = tried (
            let
              p = {
                modules = [
                  (
                    { name, config, ... }:
                    {
                      T = mkIf (name == "x" && config.description == "p0") (mkForce {
                        marks = [ "am" ];
                      });
                    }
                  )
                ];
                defs.x = [
                  (on { U.marks = [ "h" ]; })
                  ({ pen, ... }: {
                    description = pen;
                    includes = [ (fn true) ];
                  })
                ];
              };
            in
            {
              T = has' "T" "d" p;
              U = has' "U" "d" p;
            }
          );
        };
      expected =
        let
          pens = [
            "of p0"
            "of p1"
          ];
        in
        {
          emptyForced = pens;
          sameList = pens ++ [ "w" ];
          otherList = [ "k" ] ++ pens;
          deskFunction = [
            "of d"
            "of d"
            "w"
          ];
          forcedClass = [ "am" ];
          defaultClass = pens;
          besidePlain = [
            "of d"
            "p"
            "w"
          ];
          alone = [
            "of d"
            "w"
          ];
          weakerList = [
            "of d"
            "p"
            "w"
          ];
          asksTheList = pens;
          asksTheClass = pens;
          defaultClassAtTheDesk = [ "of d" ];
          asksAtTheDesk = [ "of d" ];
          defaultClassUnasked = [ "of d" ];
          otherClassOfThePens = {
            T = "refused";
            U = [
              "h"
              "h"
            ];
          };
          noListOfThePens = [ "k" ] ++ pens ++ [ "p" ];
          noModuleIsForIt = [
            "am"
            "h"
          ]
          ++ pens;
          inPlace = {
            forced = [
              "k"
              "of d"
            ];
            forcedByPens = [
              "k"
              "of d"
              "of d"
            ];
            defaultList = [
              "of d"
              "of d"
              "w"
            ];
            forcedClass = [
              "am"
              "w"
            ];
            defaultClass = [
              "of d"
              "w"
            ];
            asks = [ "of d" ];
          };
          otherClass = {
            T = "refused";
            U = [ "h" ];
          };
        };
    };
    # A priority on a whole class ends at its aspect, also where a module says it: it ranks against what the aspect itself and
    # its pens say, and the other aspect at the same desk stands beside it. Read as a deliverer reads it, all in one evaluation.
    test-a-module-s-class-priority-ends-at-the-aspect =
      let
        at =
          f: defs:
          tried (
            let
              row = rowAt "d" {
                modules = [ ({ name, config, ... }: { config = mkIf (name == "a") (f config); }) ];
                defs = {
                  x = [
                    (on {
                      includes = [
                        "a"
                        "y"
                      ];
                    })
                  ];
                  a = defs;
                  y = [ (on (m "y")) ];
                };
              };
              said =
                i:
                let
                  inherit (row.vertices.${i}) entry;
                  c = (aspects.classContentsOf false { T = null; } entry).T or false;
                in
                if c == false || row.outranked.T or { } ? ${i} then
                  [ ]
                else if c == true then
                  [ entry.T ]
                else
                  (if c.module != null then [ c.module ] else [ ]);
            in
            sort (
              (genMerge.evalModuleTree { } (
                [
                  {
                    options.marks = mkOption {
                      type = types.listOf types.str;
                      default = [ ];
                    };
                  }
                ]
                ++ concatMap said (attrNames row.vertices)
              )).config.marks
            )
          );
        forced = x: { T = mkForce { marks = [ x ]; }; };
        u = { pen, ... }: m pen;
        shapes = {
          guard = [ (on (m "p")) ];
          function = [ (perDesk (m "p")) ];
          two = [
            (on (m "p"))
            (perDesk (m "q"))
          ];
          forced = [ (on (forced "p")) ];
          default = [ (perDesk { T = mkDefault { marks = [ "p" ]; }; }) ];
          pens = [ u ];
          penForces = [
            ({ pen, ... }: { T = (if pen == "p0" then mkForce else (x: x)) { marks = [ pen ]; }; })
          ];
          held = [
            (on (m "p"))
            u
          ];
          heldForces = [
            (on (forced "p"))
            u
          ];
          penForcesBeside = [
            (on (m "p"))
            ({ pen, ... }: { T = (if pen == "p0" then mkForce else (x: x)) { marks = [ pen ]; }; })
          ];
        };
        module = priority: _: { T = priority { marks = [ "am" ]; }; };
        differs = pen: m pen // { description = if pen == "p0" then "Z" else "n"; };
        forZ = c: {
          T = mkIf (c.description == "Z") (mkForce {
            marks = [ "am" ];
          });
        };
      in
      {
        expr = {
          plain = builtins.mapAttrs (_: at (module (x: x))) shapes;
          forced = builtins.mapAttrs (_: at (module mkForce)) shapes;
          default = builtins.mapAttrs (_: at (module mkDefault)) shapes;
          # for users who differ: forced for one alone it is refused, and for both it stands
          forOne = at forZ [ ({ pen, ... }: differs pen) ];
          forOneBeside = at forZ [
            (on (m "p"))
            ({ pen, ... }: differs pen)
          ];
          forEach = at forZ [
            (on (m "p"))
            ({ pen, ... }: m pen // { description = "Z"; })
          ];
        };
        expected = {
          plain = {
            guard = [
              "am"
              "p"
              "y"
            ];
            function = [
              "am"
              "p"
              "y"
            ];
            two = [
              "am"
              "p"
              "q"
              "y"
            ];
            forced = [
              "p"
              "y"
            ];
            default = [
              "am"
              "y"
            ];
            pens = [
              "am"
              "p0"
              "p1"
              "y"
            ];
            penForces = [
              "p0"
              "y"
            ];
            held = [
              "am"
              "p"
              "p0"
              "p1"
              "y"
            ];
            heldForces = [
              "p"
              "y"
            ];
            penForcesBeside = [
              "p0"
              "y"
            ];
          };
          forced = {
            forced = [
              "am"
              "p"
              "y"
            ];
            penForces = [
              "am"
              "p0"
              "y"
            ];
            heldForces = [
              "am"
              "p"
              "y"
            ];
            penForcesBeside = [
              "am"
              "p0"
              "y"
            ];
          }
          // builtins.listToAttrs (
            map
              (name: {
                inherit name;
                value = [
                  "am"
                  "y"
                ];
              })
              [
                "guard"
                "function"
                "two"
                "default"
                "pens"
                "held"
              ]
          );
          default = {
            guard = [
              "p"
              "y"
            ];
            function = [
              "p"
              "y"
            ];
            two = [
              "p"
              "q"
              "y"
            ];
            forced = [
              "p"
              "y"
            ];
            default = [
              "am"
              "p"
              "y"
            ];
            pens = [
              "p0"
              "p1"
              "y"
            ];
            penForces = [
              "p0"
              "y"
            ];
            held = [
              "p"
              "p0"
              "p1"
              "y"
            ];
            heldForces = [
              "p"
              "y"
            ];
            penForcesBeside = [
              "p0"
              "y"
            ];
          };
          forOne = "refused";
          forOneBeside = "refused";
          forEach = [
            "am"
            "y"
          ];
        };
      };
    # A key that nobody declared is asked about for each pen too.
    test-an-undeclared-key-for-each-pen = {
      expr =
        let
          at =
            n: own:
            tried (
              concatMap (e: if e ? part then [ e.part.description ] else [ ]) (
                entriesAt n {
                  modules = [
                    (
                      { name, config, ... }:
                      {
                        config.part = mkIf (name == "x") {
                          description = if config.U == null then "none" else "some";
                        };
                      }
                    )
                  ];
                  defs.x = [
                    (m "p")
                    own
                  ];
                }
              )
            );
        in
        {
          alike = at "d" (perPen {
            U.marks = [ "h" ];
          });
          apart = at "d" ({ pen, ... }: if pen == "p0" then { U.marks = [ "h" ]; } else { });
          pen = at "p0" (perPen {
            U.marks = [ "h" ];
          });
        };
      expected = {
        alike = [ "some" ];
        apart = "refused";
        pen = [ "some" ];
      };
    };
    # The module's priority ranks against the pens' definition as the desk's own does.
    test-a-module-that-forces-outranks-what-stands-below = {
      expr =
        let
          r = rowAt "d" {
            modules = [ { T = mkForce { marks = [ "amF" ]; }; } ];
            defs.x = [
              (m "p")
              (perPen (m "u"))
            ];
          };
        in
        map (i: concatMap (marksAt "T") [ r.vertices.${i}.entry ]) (attrNames (r.outranked.T or { }));
      expected = [
        [ "u" ]
        [ "u" ]
      ];
    };
    # Several functions of the pen and nothing held at the desk: refused by name there, as before; each pen is served.
    test-nothing-held-and-two-functions-below = {
      expr = split { modules = [ class ]; } [
        (perPen (m "u"))
        (perPen (m "v"))
      ];
      expected = {
        desk = "refused";
        pen = [
          "am"
          "u"
          "v"
        ];
      };
    };
    # What a module asks for belongs to one entity: two pens' definitions never meet, and a pen's meets the desk's as it was
    # written, with its priority and its condition. An equal answer is served, also where the class is a function.
    test-each-entity-below-by-itself = {
      expr =
        let
          asks =
            { config, ... }:
            {
              T.marks = mkIf (config.description == "Z") [ "am" ];
            };
          own = value: { pen, ... }: m pen // { description = value pen; };
          at =
            modules: held: value:
            has "d" {
              inherit modules;
              defs.x = [
                (m "p" // held)
                (own value)
              ];
            };
          H.description = "H";
          level = {
            options.level = mkOption {
              type = types.int;
              default = 1;
            };
          };
        in
        {
          different = at [ asks ] { } (pen: "of ${pen}");
          oneOfThem = at [ asks ] { } (pen: if pen == "p0" then "Z" else "w");
          integers = has "d" {
            modules = [
              level
              ({ config, ... }: { T.marks = mkIf (config.level > 50) [ "am" ]; })
            ];
            defs.x = [
              (m "p")
              ({ pen, ... }: m pen // { level = if pen == "p0" then 2 else 3; })
            ];
          };
          force = at [ asks ] H (_: mkForce "U");
          default = at [ asks ] H (_: mkDefault "U");
          condition = at [ asks ] H (pen: mkIf (pen == "nobody") "Z");
          forcedInto = at [ asks ] H (_: mkForce "Z");
          function = at [
            (
              { config, ... }:
              {
                T = { ... }: { marks = [ "am" ]; };
                U.marks = [ config.description ];
              }
            )
          ] { } (pen: "of ${pen}");
          conflict = at [ asks ] H (_: "U");
          order = has "d" {
            modules = [
              (
                { config, ... }:
                {
                  options.names = mkOption {
                    type = types.listOf types.str;
                    default = [ ];
                  };
                  config.T.marks = mkIf (config.names != [ ] && builtins.head config.names == "first") [ "am" ];
                }
              )
            ];
            defs.x = [
              (m "p" // { names = [ "host" ]; })
              (perPen (m "u" // { names = genMerge.mkBefore [ "first" ]; }))
            ];
          };
        };
      expected =
        let
          served = [
            "p"
            "p0"
            "p1"
          ];
        in
        {
          different = served;
          oneOfThem = "refused";
          integers = served;
          force = served;
          default = served;
          condition = served;
          forcedInto = sort (served ++ [ "am" ]);
          function = [ "am" ] ++ served;
          conflict = "refused";
          order = [
            "am"
            "p"
            "u"
            "u"
          ];
        };
    };
    # A guard that a module writes into the list is decided for each who reads it: nothing where it is false, its body where
    # it is true, one for each pen where it asks for a pen. The aspect takes nothing, so the desk and its pens share it.
    test-a-guard-that-a-module-writes = {
      expr =
        let
          at =
            condition:
            builtins.mapAttrs
              (
                _: x:
                builtins.mapAttrs
                  (
                    n: _:
                    has n {
                      modules = [ (named { includes = [ (guard condition (m "g")) ]; }) ];
                      defs = { inherit x; };
                    }
                  )
                  {
                    d = 1;
                    p0 = 1;
                  }
              )
              {
                lone = [ (guard pred.always (m "b")) ];
                function = [ (perDesk (m "b")) ];
                beside = [
                  (m "b")
                  (guard pred.always { })
                ];
              };
          each = v: {
            lone = v;
            function = v;
            beside = v;
          };
        in
        {
          "false" =
            at (pred.eq [ "desk" ] "another") == each {
              d = [ "b" ];
              p0 = [ "b" ];
            };
          "true" =
            at (pred.has "desk") == each {
              d = [
                "b"
                "g"
              ];
              p0 = [
                "b"
                "g"
              ];
            };
          eachPen =
            at (pred.has "pen") == each {
              d = [
                "b"
                "g"
                "g"
              ];
              p0 = [
                "b"
                "g"
              ];
            };
          onePen =
            at (pred.eq [ "pen" ] "p1") == each {
              d = [
                "b"
                "g"
              ];
              p0 = [ "b" ];
            };
        };
      expected = {
        "false" = true;
        "true" = true;
        eachPen = true;
        onePen = true;
      };
    };
    # ── a function at a class key is a part of its aspect, at any depth ──
    test-a-class-function-is-no-aspect = {
      expr =
        let
          c = {
            writtenAtClassKey = "T";
            fn = { desk, ... }: { marks = [ "of ${desk}" ]; };
          };
          at =
            body:
            has "d" {
              modules = [ class ];
              defs.x = [ (perDesk body) ];
            };
        in
        {
          one = at { includes = [ c ]; };
          deep = at { includes = [ { includes = [ c ]; } ]; };
        };
      expected = {
        one = [
          "am"
          "of d"
        ];
        deep = [
          "am"
          "am"
          "of d"
        ];
      };
    };
    # Beside a guard it stands in the list of a plain definition. Who forces its class key takes it away, a guard or a module,
    # and the list keeps its places; who forces the list does not.
    test-a-plain-definition-s-class-function-beside-a-guard = {
      expr =
        let
          at =
            modules: T:
            has "d" {
              inherit modules;
              defs = {
                x = [
                  {
                    includes = [
                      (
                        guard (pred.has "pen") (m "of a pen")
                        // {
                          writtenAtClassKey = "T";
                          writtenAlone = true;
                        }
                      )
                    ];
                  }
                  (on { inherit T; })
                ];
                z = [ (on (m "z")) ];
              };
            };
          forced = mkForce { marks = [ "gF" ]; };
        in
        {
          guardForces = at [ class ] forced;
          guardForcesBesideAList = has "d" {
            modules = [ class ];
            defs.x = [
              {
                includes = [
                  (guard (pred.has "pen") (m "of a pen") // { writtenAtClassKey = "T"; })
                ];
              }
              (on { T = forced; })
            ];
          };
          moduleForces = at [ { T = mkForce { marks = [ "amF" ]; }; } ] { marks = [ "g" ]; };
          moduleForcesTheList = at [ (named { includes = mkForce [ "z" ]; }) ] forced;
        };
      expected = {
        guardForces = [ "gF" ];
        guardForcesBesideAList = [ "gF" ];
        moduleForces = [ "amF" ];
        moduleForcesTheList = [
          "gF"
          "z"
        ];
      };
    };
    # In the list of a plain definition beside a guard such an element has no node of its own, nor has a guard or a function for
    # a pen. Whoever reads a class is told; whom the relation leads to is known, whatever a module writes.
    test-the-relation-beside-what-has-no-node = {
      expr =
        let
          at =
            element: modules:
            let
              r =
                (treeOf {
                  inherit modules;
                  defs = {
                    x = [
                      (mkIf true { includes = [ element ]; })
                      (on (m "g"))
                    ];
                    q = [ (m "q") ];
                  };
                }).relation;
            in
            tried {
              names = attrNames r.reaches.d;
              below = builtins.length (attrNames r.nestedAt.d);
            };
          each = element: {
            none = at element [ ];
            class = at element [ (named class) ];
            list = at element [ (named { includes = [ "q" ]; }) ];
          };
          ofAPen = guard (pred.has "pen") (m "of a pen") // {
            writtenAtClassKey = "T";
            writtenAlone = true;
          };
        in
        {
          function = each ofAPen;
          inAnAspect = each { includes = [ ofAPen ]; };
        };
      expected =
        let
          served = {
            names = [ "x" ];
            below = 1;
          };
          all = {
            none = served;
            class = served;
            list = served;
          };
        in
        {
          function = all;
          inAnAspect = all;
        };
    };
    # One that yields to a forced class key leaves an empty place in the list of its definition, which is no aspect.
    test-the-place-of-a-class-function-that-yields = {
      expr = has "d" {
        modules = [ class ];
        defs.x = [
          (on (m "h"))
          (perPen {
            includes = [
              {
                writtenAtClassKey = "T";
                fn = { pen, ... }: { marks = [ "of ${pen}" ]; };
              }
            ];
          })
          (perPen { T = mkForce { marks = [ "F" ]; }; })
        ];
      };
      expected = [
        "F"
        "F"
      ];
    };
    test-a-function-in-a-function-s-list = {
      expr = has "p0" {
        modules = [ class ];
        defs.x = [ (perDesk { includes = [ (perPen (m "u")) ]; }) ];
      };
      expected = [
        "am"
        "am"
        "u"
      ];
    };
    # ── places ──
    # Two children written in two guards of one list are two; one with a name keeps its id, and one placed before its place.
    test-places = {
      expr =
        let
          p = modules: {
            inherit modules;
            defs.x = [
              {
                includes = [
                  (on { includes = [ (m "a") ]; })
                  (on { includes = [ (m "b") ]; })
                ];
              }
            ];
          };
          targets =
            modules: defs:
            let
              t = treeOf {
                inherit modules;
                defs.x = defs;
              };
              v = t.relation.vertices;
            in
            map (s: s.target) (
              concatMap (aspects.includeSitesOfInstance t.cnf t.values t.relation) (
                builtins.filter (i: builtins.elem i (t.relation.reaches.d.x or [ ])) (attrNames v)
              )
            );
          nameful = [
            (perDesk {
              includes = [
                {
                  name = "n";
                  T.marks = [ "n" ];
                }
              ];
            })
          ];
          listed = [
            { includes = [ (m "a") ]; }
            (on { includes = [ (m "b") ]; })
          ];
          under = builtins.match "aspect-instance:[0-9a-f]{64}/includes/[0-9]+";
        in
        {
          both = has "d" (p [ class ]);
          name = targets [ class ] nameful == targets [ ] nameful;
          before =
            builtins.filter (t: under t == null) (targets [ class ] listed)
            == builtins.filter (t: under t == null) (targets [ ] listed);
          fired = map (t: under t != null) (targets [ class ] listed);
        };
      expected = {
        both = [
          "a"
          "am"
          "am"
          "am"
          "am"
          "b"
        ];
        name = true;
        before = true;
        fired = [
          false
          true
        ];
      };
    };
    # A module that writes no list leaves the references where they are written.
    test-static-references = {
      expr =
        let
          edges =
            modules:
            (treeOf {
              inherit modules;
              defs = {
                x = [ (on { includes = [ "q" ]; }) ];
                q = [ (m "q") ];
              };
            }).facts.includesOf.x;
        in
        {
          none = edges [ ];
          class = edges [ ({ name, ... }: { T.marks = [ "am" ]; }) ];
          list = edges [ (named { includes = [ "q" ]; }) ];
        };
      expected = {
        none = [ "q" ];
        class = [ "q" ];
        list = [ ];
      };
    };
    # ── where a module comes from ──
    test-facet-and-schema = {
      expr =
        let
          at = p: has "d" (p // { defs.x = [ (on (m "b")) ]; });
        in
        {
          facet = at {
            keys.F = {
              category = "facet";
              module = class;
            };
          };
          schema = at { schema.config.T.marks = [ "am" ]; };
          emptySchema = at { schema.options.extra = mkOption { default = 1; }; };
        };
      expected = {
        facet = [
          "am"
          "b"
        ];
        schema = [
          "am"
          "b"
        ];
        emptySchema = [ "b" ];
      };
    };
    # ── what is left as it was ──
    # Where no module can write anything, the firing keeps its own law.
    test-nothing-to-write = {
      expr =
        let
          speaks =
            modules:
            (treeOf {
              inherit modules;
              defs.x = [ (on (m "b")) ];
            }).values.x.__keys.vocab.modules.active or false;
        in
        {
          none = speaks [ ];
          options = speaks [ { options.extra = mkOption { default = 1; }; } ];
          class = speaks [ class ];
        };
      expected = {
        none = false;
        options = false;
        class = true;
      };
    };
    # A record repeats no class as data: one who renames a class in a tree finds the name where it was written.
    test-the-account-names-no-class = {
      expr =
        let
          account =
            (treeOf {
              modules = [ class ];
              defs.x = [ (on (m "b")) ];
            }).values.x.__keys.vocab.modules;
          named =
            v:
            if builtins.isAttrs v then
              builtins.elem "T" (attrNames v) || builtins.any named (attrValues v)
            else
              false;
        in
        {
          here = named account;
          control = named { deep.T = 1; };
        };
      expected = {
        here = false;
        control = true;
      };
    };
    # A module that throws in one class is not read for another.
    test-unread-stays-unread = {
      expr = has "d" {
        modules = [
          {
            T.marks = [ "am" ];
            U.marks = throw "unread";
          }
        ];
        defs.x = [
          (on (m "b"))
          (perPen (m "u" // { description = throw "unread"; }))
        ];
      };
      expected = [
        "am"
        "b"
        "u"
        "u"
      ];
    };
    # ── a module function is a definition of its aspect ──
    # Whatever stands beside it, the modules run once. RED (gen-aspects c370f812): the function was an element of the
    # list with the modules in it, so each row but `alone` held "am" once more.
    test-a-module-function-beside-every-kind = {
      expr = builtins.mapAttrs (
        _: defs:
        held {
          modules = [ class ];
          defs.x = defs ++ [ fn ];
        }
      ) besideFunctions;
      expected = {
        alone = [
          "am"
          "f"
        ];
        plain = [
          "am"
          "b"
          "f"
        ];
        guard = [
          "am"
          "b"
          "f"
        ];
        desk = [
          "am"
          "b"
          "f"
        ];
        pen = [
          "am"
          "b"
          "b"
          "f"
        ];
        function = [
          "am"
          "b"
          "f"
        ];
        offGuard = [
          "am"
          "f"
        ];
        three = [
          "am"
          "b"
          "f"
          "p"
        ];
        listed = [
          "am"
          "am"
          "b"
          "f"
        ];
      };
    };
    # A module with a `key`, and one at a path, is one module however often it is mounted; two without a key are two.
    test-a-module-function-and-a-module-mounted-twice =
      let
        keyed = class // {
          key = "K";
        };
        atPath = builtins.toFile "m.nix" ''{ T.marks = [ "am" ]; }'';
        unkeyed = class;
        rows =
          module:
          builtins.mapAttrs (
            _: defs:
            builtins.length (
              builtins.filter (x: x == "am") (held {
                modules = [
                  module
                  module
                ];
                defs.x = defs ++ [ fn ];
              })
            )
          ) { inherit (besideFunctions) plain guard desk; };
        all = n: {
          plain = n;
          guard = n;
          desk = n;
        };
      in
      {
        expr = {
          keyed = rows keyed;
          atPath = rows atPath;
          unkeyed = rows unkeyed;
        };
        expected = {
          keyed = all 1;
          atPath = all 1;
          unkeyed = all 2;
        };
      };
    # It reads its aspect as all the definitions make it, those that fired included. RED (gen-aspects c370f812): "f Aspect ["
    test-a-module-function-reads-what-fired = {
      expr =
        let
          asks = { config, ... }: { T.marks = [ "f ${config.description}" ]; };
          say = d: { description = d; };
          at = defs: held { defs.x = defs ++ [ asks ]; };
        in
        {
          plain = at [ (say "B") ];
          guard = at [ (on (say "B")) ];
          desk = at [ (perDesk (say "B")) ];
          reads = at [ ({ desk, ... }: say "B ${desk}") ];
          forced = at [
            (say "P")
            (on { description = mkForce "B"; })
          ];
          outranked = at [
            { description = mkDefault "P"; }
            (on (say "B"))
          ];
          function = at [ ({ lib, ... }: say "B") ];
          off = at [ (off (say "B")) ];
          # a value that is the same for both pens
          pens = at [ (perPen (say "B")) ];
          # and one that differs is refused, where a pen alone has its own
          differ = at [ ({ pen, ... }: say pen) ];
          ofOne = has "p0" {
            defs.x = [
              ({ pen, ... }: say pen)
              asks
            ];
          };
        };
      expected =
        let
          b = [ "f B" ];
        in
        {
          plain = b;
          guard = b;
          desk = b;
          reads = [ "f B d" ];
          forced = b;
          outranked = b;
          function = b;
          off = [ "f Aspect x" ];
          pens = b;
          differ = "refused";
          ofOne = [ "f p0" ];
        };
    };
    # A list that depends on what fired (den-hoag-z86nb F3). RED (gen-aspects c370f812): `says` read [ ]
    test-a-module-function-lists-by-what-fired = {
      expr =
        let
          lists = { config, ... }: { includes = if config.description == "G" then [ "zed" ] else [ ]; };
          visited =
            d:
            has "d" {
              defs = {
                x = [
                  (perDesk { description = d; })
                  lists
                ];
                zed = [ (on (m "z")) ];
              };
            };
        in
        {
          says = visited "G";
          saysNot = visited "H";
        };
      expected = {
        says = [ "z" ];
        saysNot = [ ];
      };
    };
    # A nested aspect with a guard of its own says nothing of its content where the function is applied. Its keys are
    # there and refuse, so that `or` does not read them as absent. RED (gen-aspects c370f812): "none" in each
    # but `name`; `inner` and `inBody` the key a plain part, or the guard itself, writes below it.
    test-a-module-function-and-a-guarded-nested-aspect = {
      expr =
        let
          at =
            f: nested:
            has "d" {
              defs.x = nested ++ [
                (on { description = "B"; })
                ({ config, ... }: { T.marks = [ (f config) ]; })
              ];
            };
          sub = [ { sub = on { description = "S"; }; } ];
        in
        {
          name = at (c: c.sub.name) sub;
          content = at (c: c.sub.description or "none") sub;
          bare = at (c: c.sub.description) sub;
          inner = held {
            defs.x = [
              {
                sub = genMerge.mkMerge [
                  (on { description = "S"; })
                  { inner.description = "I"; }
                ];
              }
              (on { description = "B"; })
              ({ config, ... }: m (config.sub.inner.description or "none"))
            ];
          };
          inBody = at (c: c.sub.inner.description or "none") [ { sub = on { inner.description = "I"; }; } ];
          # without a guard of its own it is read as it is
          plain = at (c: c.sub.inner.description) [ { sub.inner.description = "I"; } ];
          fired = at (c: c.sub.description) [ (on { sub.description = "S"; }) ];
          # an element that was placed in the list is read as it is
          listed = at (c: (builtins.head c.includes).description) [
            { includes = [ { description = "E"; } ]; }
          ];
        };
      expected = {
        name = [ "sub" ];
        content = "refused";
        bare = "refused";
        inner = "refused";
        inBody = "refused";
        plain = [ "I" ];
        fired = [ "S" ];
        listed = [ "E" ];
      };
    };
    # A module function at a nested key is a definition of the aspect there. RED (gen-aspects c370f812): "am" twice
    test-a-module-function-at-a-nested-key = {
      expr =
        let
          nested =
            defs:
            tried (
              sort (
                marksAt "T"
                  (builtins.head (
                    entriesAt "d" {
                      modules = [ class ];
                      defs.x = defs;
                    }
                  )).sub
              )
            );
        in
        {
          guard = nested [
            { sub = fn; }
            (on (m "b"))
          ];
          besidePlain = nested [
            { sub = fn; }
            { sub = m "p"; }
            (on { sub = m "b"; })
          ];
          forced = nested [
            { sub = mkForce fn; }
            { sub = m "p"; }
            (on (m "b"))
          ];
          off = nested [
            { sub = mkIf false fn; }
            { sub = m "p"; }
            (on (m "b"))
          ];
        };
      expected = {
        guard = [
          "am"
          "f"
        ];
        besidePlain = [
          "am"
          "b"
          "f"
          "p"
        ];
        forced = [
          "am"
          "f"
        ];
        off = [
          "am"
          "p"
        ];
      };
    };
    # A function at a class key of what a module function returns is content of its class beside a guard, as one that a
    # definition writes is: no list takes it away, and who forces the class does. RED (gen-aspects c370f812): refused
    # or lost with the element's own list.
    test-a-class-function-that-a-module-function-returns = {
      expr =
        let
          returned = {
            # as the door hands it
            includes = [
              (
                on (m "z")
                // {
                  writtenAtClassKey = "T";
                  writtenAlone = true;
                }
              )
            ];
          };
          at =
            beside: result:
            has "d" {
              modules = [ class ];
              defs.x = [
                (on beside)
                ({ config, ... }: result)
              ];
            };
        in
        {
          beside = at (m "b") returned;
          forcedList = at { includes = mkForce [ (m "i") ]; } returned;
          defaultList = at { includes = mkDefault [ (m "i") ]; } returned;
          ownDefaultList = at (m "b") {
            includes = genMerge.mkMerge [
              (mkDefault [ (m "i") ])
              returned.includes
            ];
          };
          forcedClass = at { T = mkForce { marks = [ "w" ]; }; } returned;
          off = at (m "b") (mkIf false returned);
        };
      expected = {
        beside = [
          "am"
          "b"
          "z"
        ];
        forcedList = [
          "am"
          "am"
          "i"
          "z"
        ];
        defaultList = [
          "am"
          "am"
          "i"
          "z"
        ];
        ownDefaultList = [
          "am"
          "am"
          "b"
          "i"
          "z"
        ];
        forcedClass = [ "w" ];
        off = [
          "am"
          "b"
        ];
      };
    };
    # Among plain definitions too, where one of them is a module function: whichever of the two forces the list. RED
    # (gen-aspects 07f08112): [ "i" ] in `functionForces`, which main (c370f812) served right, and in `setForces`.
    # CONTROL: two sets, where the framework says whether the function is kept (README, `retainsLifts`).
    test-a-class-function-and-a-forced-list-of-a-plain-aspect = {
      expr =
        let
          z = {
            # as the door hands it
            includes = [
              (
                on (m "z")
                // {
                  writtenAtClassKey = "T";
                  writtenAlone = true;
                }
              )
            ];
          };
          forced = {
            includes = mkForce [ (m "i") ];
          };
          at =
            defs:
            sort (
              map (e: if e ? writtenAtClassKey then "function at ${e.writtenAtClassKey}" else "i")
                (treeOf { defs.x = defs; }).values.x.includes
            );
        in
        {
          functionForces = at [
            z
            ({ lib, ... }: forced)
          ];
          setForces = at [
            ({ lib, ... }: z)
            forced
          ];
          besideAnother = at [
            z
            forced
            fn
          ];
          twoSets = at [
            z
            forced
          ];
        };
      expected =
        let
          both = [
            "function at T"
            "i"
          ];
        in
        {
          functionForces = both;
          setForces = both;
          besideAnother = both;
          twoSets = [ "i" ];
        };
    };
    # What such a function stands for is no part of the list that a module function asks for, among plain definitions too, and
    # the list is otherwise as it is written: its number, its order and its values. RED (gen-aspects 3eb4cf6f): "1" and
    # "function" where main had it right.
    test-a-module-function-asks-for-the-list-as-written = {
      expr =
        let
          z = {
            # as the door hands it
            includes = [
              (
                on (m "z")
                // {
                  writtenAtClassKey = "T";
                  writtenAlone = true;
                }
              )
            ];
          };
          at =
            f: defs:
            (classMarks
              (treeOf {
                defs.x = defs ++ [ ({ config, ... }: { T.marks = [ (f config.includes) ]; }) ];
                defs.a = [ (m "a") ];
                defs.b = [ (m "b") ];
              }).values.x.T
            );
          show =
            l:
            "str:"
            + builtins.concatStringsSep "," (
              map (e: if builtins.isString e then e else e.description or "function") l
            );
          both = {
            includes = [
              "b"
              { description = "I"; }
              "a"
            ];
          };
          rows = defs: {
            length = at (l: toString (builtins.length l)) defs;
            values = at show defs;
            empty = at (l: if l == [ ] then "empty" else "not empty") defs;
            elem = at (l: if builtins.elem "a" l then "has a" else "no a") defs;
          };
        in
        {
          none = rows [ z ];
          ofAFunction = rows [ ({ lib, ... }: z) ];
          beside = rows [
            z
            both
          ];
        };
      expected =
        let
          none = {
            length = [ "0" ];
            values = [ "str:" ];
            empty = [ "empty" ];
            elem = [ "no a" ];
          };
        in
        {
          inherit none;
          ofAFunction = none;
          beside = {
            length = [ "3" ];
            values = [ "str:b,I,a" ];
            empty = [ "not empty" ];
            elem = [ "has a" ];
          };
        };
    };
    # Two descriptions refuse who reads one. The graph and the aspect's content are served, where a function gives one of
    # them, where two sets do, and where one throws. RED (gen-aspects 3eb4cf6f): refused in each but `alike`.
    test-two-descriptions-refuse-their-reader-alone = {
      expr =
        let
          say = d: m d // { description = d; };
          at =
            defs:
            let
              t = treeOf {
                defs.x = defs;
                defs.y = [ (m "y") ];
              };
            in
            {
              nodes = tried t.facts.nodes;
              marks = tried (sort (classMarks t.values.x.T));
              description = tried t.values.x.description;
            };
        in
        {
          function = at [
            (say "A")
            ({ lib, ... }: say "B")
          ];
          sets = at [
            (say "A")
            (say "B")
          ];
          throws = at [
            (m "A")
            ({ lib, ... }: m "B" // { description = throw "unread"; })
          ];
          forced = at [
            (say "A")
            ({ lib, ... }: m "B" // { description = mkForce "B"; })
          ];
          alike = at [
            (say "A")
            ({ lib, ... }: m "B" // { description = "A"; })
          ];
        };
      expected =
        let
          served = description: {
            inherit description;
            nodes = [
              "x"
              "y"
            ];
            marks = [
              "A"
              "B"
            ];
          };
        in
        {
          function = served "refused";
          sets = served "refused";
          throws = served "refused";
          forced = served "B";
          alike = served "A";
        };
    };
    # gen-rules registers the closures in a function's result in an option that it mounts into every aspect, and looks for
    # them in the carrier as it is declared. Each function stands there by itself, one at a nested key too; one that asks
    # what its aspect says to know them has none there, and takes none from another.
    test-what-a-module-function-registers-is-found-in-the-carrier = {
      expr =
        let
          table.options.table = mkOption {
            type = types.lazyAttrsOf types.raw;
            default = { };
          };
          found =
            modules: defs:
            sort (
              map (e: toString (attrNames e.table)) (
                concatMap (f: f.body.content.includes) (
                  builtins.filter (f: f ? fires)
                    (treeOf {
                      modules = [ table ] ++ modules;
                      defs.x = [ (on { description = "B"; }) ] ++ defs;
                    }).values.x.fragments
                )
              )
            );
        in
        {
          two =
            found
              [ ]
              [
                ({ lib, ... }: { table.a = 1; })
                ({ config, ... }: { table = mkIf (config.description == "B") { b = 1; }; })
              ];
          nested = found [ class ] [ { sub = { lib, ... }: { table.c = 1; }; } ];
          none = found [ class ] [ { sub = m "p"; } ];
        };
      expected = {
        two = [
          ""
          "a"
        ];
        nested = [ "c" ];
        none = [ ];
      };
    };
    # An aspect written by its value beside a function keeps what both say, the modules once for each of the two.
    test-a-module-function-beside-an-aspect-by-value = {
      expr =
        let
          other =
            (treeOf {
              modules = [ class ];
              defs.x = [ (m "o") ];
            }).values.x;
        in
        has "d" {
          modules = [ class ];
          defs.x = [
            other
            (on { description = "B"; })
            fn
          ];
        };
      expected = [
        "am"
        "am"
        "f"
        "o"
      ];
    };
    # A carrier of a guard and a function, placed by its value beside another definition, brings the function with it.
    test-a-carrier-by-value-brings-its-functions = {
      expr =
        let
          carrier =
            (treeOf {
              defs.x = [
                (on (m "b"))
                fn
              ];
            }).values.x;
        in
        has "d" {
          modules = [ class ];
          defs.x = [
            carrier
            (m "p")
          ];
        };
      expected = [
        "am"
        "b"
        "f"
        "p"
      ];
    };
    # What a function writes and nobody asks for is not read, beside a guard too.
    test-what-a-module-function-writes-stays-unread = {
      expr =
        builtins.mapAttrs
          (
            _: f:
            has "d" {
              modules = [ class ];
              defs.x = [
                (on (m "b"))
                f
              ];
            }
          )
          {
            otherClass = { lib, ... }: m "f" // { U.marks = throw "unread"; };
            description = { lib, ... }: m "f" // { description = throw "unread"; };
            nested = { lib, ... }: m "f" // { sub = throw "unread"; };
            inAnOffGuard = { lib, ... }: m "f";
          };
      expected =
        let
          v = [
            "am"
            "b"
            "f"
          ];
        in
        {
          otherClass = v;
          description = v;
          nested = v;
          inAnOffGuard = v;
        };
    };
    # The account of an aspect whose modules write nothing speaks where a function is among its definitions, for that aspect alone.
    test-a-module-function-speaks-for-its-aspect-alone = {
      expr =
        let
          speaks = defs: (treeOf { defs.x = defs; }).values.x.meta.vocab.modules.active or false;
        in
        {
          function = speaks [
            (on (m "b"))
            fn
          ];
          without = speaks [
            (on (m "b"))
            (m "p")
          ];
          child = has "d" {
            defs.x = [
              (on { includes = [ (m "c") ]; })
              fn
            ];
          };
        };
      expected = {
        function = true;
        without = false;
        child = [
          "c"
          "f"
        ];
      };
    };
    # A PRESENT LIMIT, not a rule: a module function that returns a guard beside a forced class is refused, where the
    # forced class outranks the guard anyway and the earlier main serves it. Served, and to stay so: the guard as a
    # definition of its own, and a context function.
    test-present-limit-a-module-function-returns-a-guard-beside-a-forced-class =
      let
        forced.T = mkForce { marks = [ "F" ]; };
        with' =
          d:
          has "d" {
            defs.x = [
              forced
              d
            ];
          };
      in
      {
        expr = {
          returned = with' ({ lib, ... }: on (m "g"));
          ownDefinition = with' (on (m "g"));
          contextFunction = with' (perDesk (m "g"));
        };
        expected = {
          returned = "refused";
          ownDefinition = [ "F" ];
          contextFunction = [ "F" ];
        };
      };
  };
}
