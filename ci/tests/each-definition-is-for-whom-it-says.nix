# AN ASPECT OF SEVERAL DEFINITIONS IN THE INSTANCE RELATION. Each definition is resolved for whom it
# says, as a function defined once is: those that hold in the scope are one instance there, and one
# that holds only for entities below it is an instance for each of those. `h1` holds the users `ann`
# and `bob`, `ann` holds the dot `mail`; `h0` holds nobody.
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
  t = (genAlgebra.term genIdentity.hashIdentity).term;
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
  relationOf = relationWith [ ];
  # `modules`: the aspect modules (`cnf.aspectModules`); `extra`: more of `cnf`
  relationWith = relationIn { };
  relationIn = relationUsing (n: n);
  relationUsing =
    supply: extra: modules: defs:
    let
      cnf' =
        cnf
        // extra
        // {
          aspectModules = modules;
        };
      values =
        (mkSchemaEval {
          inherit (cnf') nodeKinds keySemantics aspectModules;
          modules = map (d: { config.aspects = d; }) defs;
        }).config.aspects;
      member = (aspects.graphFacts cnf' values).nodeIdOf.main;
    in
    aspects.instancesFor cnf' values
      {
        suppliers = builtins.listToAttrs (
          map (n: {
            name = src n;
            value.${entities.${n}.key} = supply n;
          }) (builtins.attrNames entities)
        );
        containment = builtins.mapAttrs (n: e: {
          inherit (e) parent key;
          identity = src n;
          marked = false;
          bindings = { };
        }) entities;
        cuts = { };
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
  # the aspects `relationWith modules defs` is built from
  aspectsWith =
    modules: defs:
    (mkSchemaEval {
      inherit (cnf) nodeKinds keySemantics;
      aspectModules = modules;
      modules = map (d: { config.aspects = d; }) defs;
    }).config.aspects;
  # `g0` and `g1` each hold one user, `u0` and `u1`: two scopes no user's definition holds at, each with
  # its own user. `relationApart modules defs` is the relation at both.
  apart = {
    g0 = {
      key = "host";
      parent = null;
    };
    g1 = {
      key = "host";
      parent = null;
    };
    u0 = {
      key = "user";
      parent = "g0";
    };
    u1 = {
      key = "user";
      parent = "g1";
    };
  };
  relationApart =
    modules: defs:
    let
      cnf' = cnf // {
        aspectModules = modules;
      };
      values =
        (mkSchemaEval {
          inherit (cnf') nodeKinds keySemantics aspectModules;
          modules = map (d: { config.aspects = d; }) defs;
        }).config.aspects;
      member = (aspects.graphFacts cnf' values).nodeIdOf.main;
    in
    aspects.instancesFor cnf' values
      {
        suppliers = builtins.listToAttrs (
          map (n: {
            name = src n;
            value.${apart.${n}.key} = n;
          }) (builtins.attrNames apart)
        );
        containment = builtins.mapAttrs (n: e: {
          inherit (e) parent key;
          identity = src n;
          marked = false;
          bindings = { };
        }) apart;
        cuts = { };
      }
      {
        g0 = {
          members = [ member ];
          sources.host = src "g0";
        };
        g1 = {
          members = [ member ];
          sources.host = src "g1";
        };
      };
  # for each of `g0` and `g1`: does reading nixos of the instances there refuse, with `module` beside `defs`
  readsAt =
    module: defs:
    let
      r = relationApart [ module ] (main defs);
    in
    builtins.mapAttrs (
      _: e:
      !(builtins.tryEval (
        builtins.deepSeq (map (i: r.vertices.${i}.entry.nixos or null) (e.main or [ ])) null
      )).success
    ) r.reaches;
  # for each of `g0` and `g1`: does reading nixos there refuse, with `modules` beside a definition of `u0`
  # and one of `u1`'s
  readsAt' =
    modules:
    let
      r = relationApart modules (main [
        (forUser "u0" (mark "k"))
        (forUser "u1" (mark "q"))
      ]);
    in
    builtins.mapAttrs (
      _: e:
      !(builtins.tryEval (
        builtins.deepSeq (map (i: r.vertices.${i}.entry.nixos or null) (e.main or [ ])) null
      )).success
    ) r.reaches;
  forUser = u: guard (pred.eq [ "user" ] u);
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
    # Definitions for the same entities are one instance for each of those. Where nobody is, the
    # aspect is declined, as a function defined once is. RED before: an instance that holds nothing,
    # which a reader could not read.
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
    # A definition for a dot alone does not pass the level of the users, as such a function defined
    # once does not.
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
    # `outranked`: at which host, for which class, whose content a priority drops. RED before: no
    # such answer, and the forced one is lost.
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
    # A MODULE WHOSE WRITE DEPENDS ON WHAT A DEFINITION SAYS (the gate's conditional.nix and
    # inverse.nix): the modules are asked about the aspect as the definitions there make it. With
    # `==` the module writes M at h1, where nixpkgs has it, so the reach refuses; with `!=` it writes
    # nothing there and the kit's answer stands. At `h0` nobody says "present". RED before: `eq.h1`
    # false (silent) and `ne.h1` true (a right answer refused).
    test-a-module-reads-what-the-definitions-say = {
      expr =
        let
          refuses =
            same:
            let
              module =
                { config, name, ... }:
                {
                  nixos = genMerge.mkIf (name == "main" && (config.description == "present") == same) {
                    marks = [ "M" ];
                  };
                };
              r = relationWith [ module ] (main [
                (has [ "user" ] ({ description = "present"; } // mark "k"))
                (has [ "user" ] (mark "q"))
              ]);
            in
            builtins.mapAttrs (
              _: e:
              !(builtins.tryEval (
                builtins.deepSeq (map (i: r.vertices.${i}.entry.nixos or null) (e.main or [ ])) null
              )).success
            ) r.reaches;
        in
        {
          eq = refuses true;
          ne = refuses false;
        };
      expected = {
        eq = {
          h0 = false;
          h1 = true;
        };
        ne = {
          h0 = true;
          h1 = false;
        };
      };
    };
    # AN AUTHORED EMPTY LIST IS A DEFINITION (den-hoag-7z9yc (d), the paired-head gate's direct.nix).
    # The users' definition writes `includes = [ ]`: for a user it outranks the `mkDefault` list, and
    # the hosts keep theirs, since it is no definition of theirs. Where the users' definition
    # writes no `includes`, the list stands at both. (A property-wrapped list in a guard body, such as
    # `mkForce [ ]`, is refused by the raw read of a lone body before ranking; that is not this cell's.)
    # RED before: `plain.h1` was `[ ]`, the host's own list removed by its users' definition.
    test-an-authored-empty-list-outranks-a-default-list =
      let
        listed =
          user:
          let
            r = relationOf [
              {
                main.includes = genMerge.mkDefault [ "y" ];
                y = mark "Y";
              }
              { main = has [ "user" ] user; }
            ];
          in
          builtins.mapAttrs (
            _: e: builtins.concatMap (i: r.vertices.${i}.entry.includes or [ ]) (e.main or [ ])
          ) r.reaches;
      in
      {
        expr = {
          plain = listed { includes = [ ]; };
          unwritten = listed (mark "k");
        };
        expected = {
          plain = {
            h0 = [ "y" ];
            h1 = [ "y" ];
          };
          unwritten = {
            h0 = [ "y" ];
            h1 = [ "y" ];
          };
        };
      };
    # A LIST'S PRIORITY RANKS AT ITS OWN RECEIVER. Each row is what `main` lists at `h1`, by whom it is
    # for. `users`: ann's plain list leaves the host's `mkDefault` one alone; `host`: the host's
    # `mkForce` holds for its users too, so theirs yield. RED before: `users.host` was `[ ]`.
    test-a-list-ranks-at-its-own-receiver =
      let
        by =
          defs:
          let
            r = relationOf (
              [
                {
                  y = mark "Y";
                  w = mark "W";
                }
              ]
              ++ map (d: { main = d; }) defs
            );
          in
          builtins.listToAttrs (
            map (
              i:
              let
                v = r.vertices.${i};
              in
              {
                name = if v.formals ? user then nameOf.${v.formals.user} else "host";
                value = v.entry.includes or [ ];
              }
            ) r.reaches.h1.main
          );
      in
      {
        expr = {
          users = by [
            { includes = genMerge.mkDefault [ "w" ]; }
            (guard (pred.eq [ "user" ] "ann") { includes = [ "y" ]; })
            (guard (pred.eq [ "user" ] "bob") (mark "b"))
          ];
          host = by [
            { includes = genMerge.mkForce [ "w" ]; }
            (has [ "user" ] { includes = [ "y" ]; })
          ];
        };
        expected = {
          users = {
            host = [ "w" ];
            ann = [ "y" ];
            bob = [ ];
          };
          host = {
            host = [ "w" ];
            ann = [ ];
            bob = [ ];
          };
        };
      };
    test-a-class-only-guard-does-not-compete-for-a-list =
      let
        read =
          writesList: reverse:
          let
            shell =
              guard
                (pred.all [
                  (pred.has "host")
                  (pred.not (pred.eq [ "user" "shell" ] "zsh"))
                ])
                (
                  (mark "M")
                  // (
                    if writesList then
                      { includes = t.ifThenElse (t.eq [ "host" ] "h1") (t.lit (genMerge.mkForce [ "w" ])) (t.lit [ ]); }
                    else
                      { }
                  )
                );
            other = if writesList then (mark "P") else { includes = genMerge.mkForce [ "w" ]; };
            r =
              relationUsing (n: if entities.${n}.key == "user" then { shell = throw "cold shell"; } else n) { }
                [ ]
                (
                  main (
                    (
                      if reverse then
                        [
                          shell
                          other
                        ]
                      else
                        [
                          other
                          shell
                        ]
                    )
                    ++ [ (has [ "user" ] { includes = [ "y" ]; }) ]
                  )
                  ++ [
                    {
                      w = mark "W";
                      y = mark "Y";
                    }
                  ]
                );
            lists = sorted (builtins.concatMap (i: r.vertices.${i}.entry.includes or [ ]) r.reaches.h1.main);
          in
          (builtins.tryEval (builtins.deepSeq lists lists)).value;
      in
      {
        expr = [
          (read false false)
          (read false true)
          (read true false)
        ];
        expected = [
          [ "w" ]
          [ "w" ]
          false
        ];
      };
    test-list-origins =
      let
        at =
          child:
          let
            r = relationOf [
              {
                main.includes = [ "w" ];
                w = mark "W";
                y = mark "Y";
                z = mark "Z";
              }
              { main = guard (pred.eq [ "user" ] "ann") { includes = genMerge.mkForce child; }; }
              { main = guard (pred.eq [ "user" ] "bob") { includes = [ "z" ]; }; }
            ];
          in
          builtins.listToAttrs (
            map (
              i:
              let
                v = r.vertices.${i};
              in
              {
                name = if v.formals ? user then nameOf.${v.formals.user} else "host";
                value = v.entry.includes or [ ];
              }
            ) r.reaches.h1.main
          );
      in
      {
        expr = map at [
          [ "y" ]
          [ ]
        ];
        expected = [
          {
            host = [ "w" ];
            ann = [ "y" ];
            bob = [ "z" ];
          }
          {
            host = [ "w" ];
            ann = [ ];
            bob = [ "z" ];
          }
        ];
      };
    test-priority-at-an-intermediate-receiver =
      let
        read =
          applies:
          let
            r = relationOf [
              {
                main.includes = genMerge.mkDefault [ "w" ];
                w = mark "W";
                y = mark "Y";
                z = mark "Z";
              }
              {
                main =
                  guard
                    (pred.all [
                      (pred.has "user")
                      applies
                    ])
                    {
                      includes = t.ifThenElse (t.eq [ "user" ] "ann") (t.lit (genMerge.mkForce [ "y" ])) (t.lit [ ]);
                    };
              }
              { main = has [ "user" "dot" ] { includes = [ "z" ]; }; }
            ];
          in
          sorted (builtins.concatMap (i: r.vertices.${i}.entry.includes or [ ]) r.reaches.h1.main);
      in
      {
        expr = [
          (read pred.always)
          (read (pred.not (pred.has "dot")))
        ];
        expected = [
          [
            "w"
            "y"
          ]
          [
            "w"
            "y"
            "z"
          ]
        ];
      };
    # Fire a term so the force reaches the receiver instead of the static list reader.
    test-module-list-without-a-local-definition =
      let
        read =
          moduleList: child:
          let
            r =
              relationWith
                [ ({ name, ... }: { includes = genMerge.mkIf (name == "main") moduleList; }) ]
                [
                  {
                    main = has [ "user" ] {
                      includes = t.ifThenElse (t.eq [ "user" ] "ann") (t.lit child) (t.lit child);
                    };
                    w = mark "W";
                    y = mark "Y";
                  }
                  { main = has [ "user" ] (mark "second"); }
                ];
          in
          (builtins.tryEval (
            builtins.deepSeq (map (i: r.vertices.${i}.entry.nixos or null) r.reaches.h1.main) true
          )).success;
      in
      {
        expr =
          map
            (
              moduleList:
              map (read moduleList) [
                [ "y" ]
                [ ]
                (genMerge.mkDefault [ "y" ])
                (genMerge.mkForce [ "y" ])
                (genMerge.mkForce [ ])
              ]
            )
            [
              [ "w" ]
              (genMerge.mkForce [ "w" ])
              (genMerge.mkDefault [ "w" ])
              (genMerge.mkOptionDefault [ "w" ])
              (genMerge.mkIf false [ "w" ])
            ];
        expected = [
          [
            false
            false
            false
            false
            false
          ]
          [
            false
            false
            false
            false
            false
          ]
          [
            true
            true
            false
            true
            true
          ]
          [
            true
            true
            true
            true
            true
          ]
          [
            true
            true
            true
            true
            true
          ]
        ];
      };
    test-a-list-read-does-not-open-a-module-class =
      let
        r =
          relationWith
            [
              ({ name, ... }: { nixos = genMerge.mkIf (name == "main" && throw "cold class") (mark "M").nixos; })
            ]
            [
              {
                main = has [ "user" ] {
                  includes = t.ifThenElse (t.eq [ "user" ] "ann") (t.lit (genMerge.mkForce [ ])) (t.lit [ "w" ]);
                };
                w = mark "W";
              }
              { main = has [ "user" ] (mark "k"); }
            ];
        at = key: map (i: r.vertices.${i}.entry.${key} or [ ]) r.reaches.h1.main;
      in
      {
        expr = [
          (builtins.concatLists (at "includes"))
          (builtins.tryEval (builtins.deepSeq (at "nixos") true)).success
        ];
        expected = [
          [ "w" ]
          false
        ];
      };
    # THE QUESTION IS ASKED PER CLASS (the gate's direct.nix). The module's home is conditional on a
    # throw, and both definitions write nixos: reading nixos of the reach asks the module about nixos
    # alone; the control reads home. RED before: reading nixos opened home.
    test-a-module-is-asked-about-the-class-read = {
      expr =
        let
          module =
            { name, ... }:
            {
              home = genMerge.mkIf (name == "main" && throw "the home condition was opened") {
                marks = [ "hidden" ];
              };
            };
          r =
            relationIn
              {
                keySemantics = cnf.keySemantics // {
                  home.category = "class";
                };
              }
              [ module ]
              (main [
                (has [ "user" ] (mark "k"))
                (has [ "user" ] (mark "q"))
              ]);
          opens =
            k:
            builtins.mapAttrs (
              _: e:
              !(builtins.tryEval (
                builtins.deepSeq (map (i: r.vertices.${i}.entry.${k} or null) (e.main or [ ])) null
              )).success
            ) r.reaches;
        in
        {
          nixos = opens "nixos";
          home = opens "home";
        };
      expected = {
        nixos = {
          h0 = false;
          h1 = false;
        };
        home = {
          h0 = true;
          h1 = true;
        };
      };
    };
    # AN ASPECT MODULE BESIDE DEFINITIONS THAT ARE ALL FUNCTIONS OF THE USER. A carrier is no aspect
    # submodule, so what the module writes into the aspect reaches none of its instances. Where no
    # definition holds at the host the reach refuses by name, unless every instance there defines
    # the class under a stronger priority, as the module system drops the module's definition then.
    # At `h0`, which holds nobody, nothing outranks it. Each row: does reading `nixos` of the
    # instances at the host refuse. RED before: `two` and `forced.h0` were false (silent).
    test-a-module-beside-functions-of-the-user = {
      expr =
        let
          module =
            { name, ... }:
            {
              nixos = genMerge.mkIf (name == "main") { marks = [ "M" ]; };
            };
          refuses =
            modules: ds:
            let
              r = relationWith modules (main ds);
            in
            builtins.mapAttrs (
              _: e:
              !(builtins.tryEval (builtins.deepSeq (map (i: r.vertices.${i}.entry.nixos) (e.main or [ ])) null))
              .success
            ) r.reaches;
          u = n: has [ "user" ] (mark n);
          forced = n: has [ "user" ] { nixos = genMerge.mkForce { marks = [ n ]; }; };
        in
        {
          two =
            refuses
              [ module ]
              [
                (u "k")
                (u "q")
              ];
          forced =
            refuses
              [ module ]
              [
                (forced "k")
                (forced "q")
              ];
          oneForced =
            refuses
              [ module ]
              [
                (forced "k")
                (u "q")
              ];
          beside =
            refuses
              [ module ]
              [
                (u "k")
                (mark "p")
              ];
          once = refuses [ module ] [ (u "k") ];
          without =
            refuses
              [ ]
              [
                (u "k")
                (u "q")
              ];
        };
      expected =
        let
          both = v: {
            h0 = v;
            h1 = v;
          };
        in
        {
          two = both true;
          forced = {
            h0 = true;
            h1 = false;
          };
          oneForced = {
            h0 = true;
            h1 = false;
          };
          beside = both false;
          once = both false;
          without = both false;
        };
    };
    # THE REFUSING INSTANCE IS THE MINT'S. Its formals are read off the definitions' guards as the
    # relation already checked them, so it receives what the definitions read that the scope binds,
    # by the identity that supplied it, and its id is the one `instanceOf` mints for the aspect at
    # that scope. Definitions of the user (U) receive nothing at a host; definitions of the host and
    # the user (HU) receive the host. Each row: is the mint's instance among the reach's, and what
    # it was given. RED with the formals read without the scope (U throws on the user it does not
    # bind) or with none (HU's id and formals part from the mint's).
    test-the-refusing-instance-is-the-mints = {
      expr =
        let
          module =
            { name, ... }:
            {
              nixos = genMerge.mkIf (name == "main") { marks = [ "M" ]; };
            };
          at =
            ds:
            let
              r = relationWith [ module ] (main ds);
              values = aspectsWith [ module ] (main ds);
              cnf' = cnf // {
                aspectModules = [ module ];
              };
              mint =
                h:
                let
                  sources.host = src h;
                in
                aspects.instanceOf cnf' { } {
                  aspect = "${
                    aspects.aspectId [ ] values.main
                  }/unheld/${builtins.hashString "sha256" (builtins.toJSON sources)}";
                  context.host = h;
                  inherit sources;
                } values.main;
            in
            builtins.mapAttrs (
              h: e:
              let
                m = mint h;
              in
              {
                reached = builtins.elem m.id (e.main or [ ]);
                given = if r.vertices ? ${m.id} then whom r m.id else null;
                mints = builtins.attrNames m.formals;
              }
            ) r.reaches;
          u = n: has [ "user" ] (mark n);
          hu = n: has [ "host" "user" ] (mark n);
        in
        {
          u = at [
            (u "k")
            (u "q")
          ];
          hu = at [
            (hu "k")
            (u "q")
          ];
        };
      expected = {
        u = {
          h0 = {
            reached = true;
            given = "";
            mints = [ ];
          };
          h1 = {
            reached = true;
            given = "";
            mints = [ ];
          };
        };
        hu = {
          h0 = {
            reached = true;
            given = "h0";
            mints = [ "host" ];
          };
          h1 = {
            reached = true;
            given = "h1";
            mints = [ "host" ];
          };
        };
      };
    };
    # A MODULE READS WHAT EACH SCOPE'S INSTANCES SAY. Where the definitions say more than their classes
    # and their list, scopes share one evaluation of the aspect modules only where their instances are
    # the same definitions, written as plain data. `g0` and `g1` each hold one user. `own`: the users'
    # definition says a description that reads its user (an authored term); `same`: it says the same
    # plain description for both. The module writes nixos M where the description is `target`. Each
    # row: does reading nixos at the host refuse. RED with one evaluation shared by every such scope
    # (`own.u1.g1` false, or `own.u0.g0`).
    test-a-module-reads-what-each-scope-says = {
      expr =
        let
          refuses =
            said: target:
            readsAt
              (
                { config, name, ... }:
                {
                  nixos = genMerge.mkIf (name == "main" && config.description == target) { marks = [ "M" ]; };
                }
              )
              [
                (has [ "user" ] ({ description = said; } // mark "k"))
                (has [ "user" ] (mark "q"))
              ];
          own = t.concat [
            (t.lit "for ")
            (t.readCtx "user" [ ])
          ];
        in
        {
          own = {
            u0 = refuses own "for u0";
            u1 = refuses own "for u1";
          };
          same = {
            all = refuses "for all" "for all";
            none = refuses "for all" "for u0";
          };
        };
      expected = {
        own = {
          u0 = {
            g0 = true;
            g1 = false;
          };
          u1 = {
            g0 = false;
            g1 = true;
          };
        };
        same = {
          all = {
            g0 = true;
            g1 = true;
          };
          none = {
            g0 = false;
            g1 = false;
          };
        };
      };
    };
    # A STRING KEEPS ITS CONTEXT. Two definitions, one for each user, say descriptions of the same
    # characters that refer to different store paths (two files of this suite). The module writes
    # nixos M where the description refers to the first path, so only `g0` refuses. RED where the two
    # are taken for one by their characters (`toJSON` and a digest drop the context): one host reads
    # the other's answer.
    test-a-shared-answer-keeps-string-context = {
      expr =
        let
          # the same characters, with the context of a store path each: two files of this suite
          ctx = p: builtins.appendContext "same" (builtins.getContext p);
          first = "${./each-definition-is-for-whom-it-says.nix}";
          second = "${./instances.nix}";
        in
        readsAt
          (
            { config, name, ... }:
            {
              nixos = genMerge.mkIf (
                name == "main"
                &&
                  builtins.attrNames (builtins.getContext config.description)
                  == builtins.attrNames (builtins.getContext first)
              ) { marks = [ "M" ]; };
            }
          )
          [
            (forUser "u0" ({ description = ctx first; } // mark "k"))
            (forUser "u1" ({ description = ctx second; } // mark "q"))
          ];
      expected = {
        g0 = true;
        g1 = false;
      };
    };
    # AN ASPECT MODULE THAT DEFINES NOTHING MINTS NO ASKING VERTEX. Every aspect module declares an
    # option and defines nothing (`decl`, the shape of gen-rules' `lambdasMount`), beside definitions
    # that are functions of the user. There is nothing to ask, so each host reaches what it reaches
    # with no aspect module at all (`none`): the users' instances, and at `h0`, which holds nobody,
    # nothing. A module that writes still mints the asking instance (`writes`). RED where an inert
    # module mints it (`inert` as `writes`), or where a writing one does not.
    test-an-inert-module-mints-no-asking-vertex = {
      expr =
        let
          ds = main [
            (has [ "user" ] (mark "k"))
            (has [ "user" ] (mark "q"))
          ];
          decl = {
            key = "decl";
            options.tag = genMerge.mkOption { default = "t"; };
          };
          at =
            modules:
            let
              r = relationWith modules ds;
            in
            {
              reached = reached r;
              refuses = builtins.mapAttrs (
                _: e:
                !(builtins.tryEval (builtins.deepSeq (map (i: r.vertices.${i}.entry.nixos) (e.main or [ ])) null))
                .success
              ) r.reaches;
            };
        in
        {
          inert = at [ decl ];
          writes = at [ ({ name, ... }: { }) ];
          none = (at [ ]).reached;
        };
      expected =
        let
          kept = {
            reached = {
              h0 = [ "" ];
              h1 = [
                ""
                "ann"
                "bob"
              ];
            };
            refuses = {
              h0 = false;
              h1 = false;
            };
          };
        in
        {
          inert = {
            reached = {
              h0 = [ ];
              h1 = [
                "ann"
                "bob"
              ];
            };
            refuses = {
              h0 = false;
              h1 = false;
            };
          };
          writes = kept;
          none = {
            h0 = [ ];
            h1 = [
              "ann"
              "bob"
            ];
          };
        };
    };
    # AN OPTION ONE MODULE DECLARES STAYS LIVE FOR THE MODULE THAT READS IT. `decl` declares `flag`
    # (default true) and defines nothing; the reading module writes nixos F where `flag` holds. The
    # modules are asked together, so both hosts refuse. RED where only the modules that define are
    # evaluated (`flag` undeclared there: no F, so no host refuses).
    test-an-option-one-module-declares-stays-live = {
      expr = readsAt' [
        {
          key = "decl";
          options.flag = genMerge.mkOption { default = true; };
        }
        (
          { config, ... }:
          {
            nixos = genMerge.mkIf (config.flag or false) { marks = [ "F" ]; };
          }
        )
      ];
      expected = {
        g0 = true;
        g1 = true;
      };
    };
    # A MODULE THAT WRITES IS NOT INERT, whatever else it declares. Beside `decl`, a module writes nixos
    # as shorthand, under `config`, or through `imports`; each host's reach refuses. RED where a module
    # is classed inert by its top-level names alone (`config`, `imports`), or for being an attrset.
    test-a-module-that-writes-is-not-inert = {
      expr =
        let
          decl = {
            key = "decl";
            options.tag = genMerge.mkOption { default = "t"; };
          };
        in
        builtins.mapAttrs
          (
            _: m:
            readsAt' [
              decl
              m
            ]
          )
          {
            shorthand.nixos.marks = [ "Z" ];
            config = {
              key = "c";
              options.tag2 = genMerge.mkOption { default = "x"; };
              config.nixos.marks = [ "C" ];
            };
            imports = {
              key = "i";
              imports = [ { nixos.marks = [ "I" ]; } ];
            };
          };
      expected =
        let
          both = {
            g0 = true;
            g1 = true;
          };
        in
        {
          shorthand = both;
          config = both;
          imports = both;
        };
    };
    # A FACET'S MODULE IS MOUNTED INTO EVERY ASPECT, SO IT IS ASKED AS AN ASPECT MODULE IS. A keySemantics
    # facet whose `module` writes nixos (`facetW`) beside an options-only aspect module (`decl`, the
    # shape of gen-rules' `lambdasMount`): the facet's content would be dropped at both hosts, so both
    # refuse, and so they do with no aspect module at all (`none`). A facet whose module only declares
    # (`facetD`) is inert: no asking vertex, as with `decl` alone. RED where the classifier reads the
    # aspect modules alone (`facetW` silent at both hosts).
    test-a-facet-module-is-asked = {
      expr =
        let
          ds = main [
            (has [ "user" ] (mark "k"))
            (has [ "user" ] (mark "q"))
          ];
          decl = {
            key = "decl";
            options.tag = genMerge.mkOption { default = "t"; };
          };
          facet = module: {
            keySemantics = cnf.keySemantics // {
              fx = {
                category = "facet";
                inherit module;
              };
            };
          };
          facetW = facet { config.nixos.marks = [ "FX" ]; };
          facetD = facet { options.fxv = genMerge.mkOption { default = 1; }; };
          at =
            extra: modules:
            let
              r = relationIn extra modules ds;
            in
            {
              reached = reached r;
              refuses = builtins.mapAttrs (
                _: e:
                !(builtins.tryEval (builtins.deepSeq (map (i: r.vertices.${i}.entry.nixos) (e.main or [ ])) null))
                .success
              ) r.reaches;
            };
        in
        {
          writes = (at facetW [ decl ]).refuses;
          none = (at facetW [ ]).refuses;
          declares = at facetD [ decl ];
        };
      expected = {
        writes = {
          h0 = true;
          h1 = true;
        };
        none = {
          h0 = true;
          h1 = true;
        };
        declares = {
          reached = {
            h0 = [ ];
            h1 = [
              "ann"
              "bob"
            ];
          };
          refuses = {
            h0 = false;
            h1 = false;
          };
        };
      };
    };
  };
}
