# WHAT AN ASPECT BRINGS IS FOR WHOM IT WAS INCLUDED, read off the relation. The rack `r` holds the host `h`, which holds
# the users `ann` and `bob`, and ann has the dot `mail`; `who` is listed by the host and includes `kit` for some of them. What stands below `kit` is for those alone,
# however `kit` is written. Two users stand in every program, so that each answer says who gets what.
{
  aspects,
  genAlgebra,
  genIdentity,
  genMerge,
  mkSchemaEval,
  prelude,
  ...
}:
let
  inherit (aspects) guard pred;
  src = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
  entities = {
    r = {
      key = "rack";
      parent = null;
    };
    h = {
      key = "host";
      parent = "r";
    };
    ann = {
      key = "user";
      parent = "h";
    };
    bob = {
      key = "user";
      parent = "h";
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
  doorOver = import ../fixtures/closure-door.nix {
    inherit aspects;
    T = genAlgebra.term genIdentity.hashIdentity;
  };
  inherit (genMerge) mkForce;
  mark = n: { nixos.marks = [ n ]; };
  lists = includes: { inherit includes; };
  # `who`: everybody, or the one named, includes `xs`
  everybody = xs: { user, ... }: lists xs;
  only = name: xs: { user, ... }: lists (if user == name then xs else [ ]);
  # the ways in which an aspect that says nothing of users can be written
  ways = xs: {
    plain = lists xs;
    host = { host, ... }: lists xs;
    empty = { }: lists xs;
    guarded = guard (pred.eq [ "host" ] "h") (lists xs);
  };
  relationOf =
    {
      defs,
      members ? [ "who" ],
      at ? "h",
      nodeKinds ? [
        "rack"
        "host"
        "user"
        "dot"
      ],
      # what a user's name is, for those who read it
      name ? (n: n),
    }:
    let
      # each function of each definition goes to the door under a name of its own
      named = prelude.imap0 (i: d: {
        fns = prelude.filterAttrs (_: builtins.isFunction) d;
        site = name: "${toString i}:${name}";
        rest = prelude.filterAttrs (_: x: !(builtins.isFunction x)) d;
      }) defs;
      door = doorOver (
        builtins.foldl' (
          acc: d:
          acc
          // builtins.listToAttrs (
            map (name: {
              name = d.site name;
              value = d.fns.${name};
            }) (builtins.attrNames d.fns)
          )
        ) { } named
      );
      cnf = {
        inherit nodeKinds;
        inherit (door) ref;
        keySemantics = {
          nixos.category = "class";
          without.category = "cut";
        };
      };
      values =
        (mkSchemaEval {
          inherit (cnf) nodeKinds keySemantics ref;
          modules = map (d: {
            config.aspects = d.rest // builtins.mapAttrs (name: _: door.nodes.${d.site name}) d.fns;
          }) named;
        }).config.aspects;
      inherit (aspects.graphFacts cnf values) nodeIdOf;
      sourcesOf =
        n:
        {
          ${entities.${n}.key} = src n;
        }
        // (if entities.${n}.parent == null then { } else sourcesOf entities.${n}.parent);
    in
    aspects.instancesFor cnf values
      {
        suppliers = builtins.listToAttrs (
          map (n: {
            name = src n;
            value.${entities.${n}.key} = name n;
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
        ${at} = {
          members = map (m: nodeIdOf.${m}) members;
          sources = sourcesOf at;
        };
      };
  # Every instance that the scope lists, as `aspect@whom`, each as often as it is an instance of its own.
  listing =
    p:
    let
      r = (relationOf p).byNode.${p.at or "h"};
      below = id: builtins.concatLists (builtins.attrValues (r.nestedAt.${id} or { }));
      all = builtins.genericClosure {
        startSet = map (key: { inherit key; }) (builtins.concatLists (builtins.attrValues r.reaches));
        operator = x: map (key: { inherit key; }) (below x.key);
      };
      whom =
        id:
        builtins.concatStringsSep "+" (map (s: nameOf.${s}) (builtins.attrValues r.vertices.${id}.formals));
      aspect = id: builtins.head r.instantiates.${id};
    in
    builtins.concatStringsSep " " (
      builtins.sort builtins.lessThan (
        map (x: "${aspect x.key}@${whom x.key}") (
          # `who` is the same in every program
          builtins.filter (x: aspect x.key != "who") all
        )
      )
    );
  # the same for each way of writing `kit`
  perWay = f: builtins.mapAttrs (_: f) (ways [ "label" ]);
  label = { user, ... }: mark "label";
  # Whether `a` is left to the reader to refuse: in none of what is listed and what is off, at the instances of `kit`
  # where it has any, else at the scope.
  leftOpen =
    a: p:
    let
      r = (relationOf p).byNode.${p.at or "h"};
      kits = builtins.filter (id: r.instantiates.${id} == [ "kit" ]) (builtins.attrNames r.instantiates);
      isOpen = listed: off: !(listed ? ${a} || builtins.elem a off);
    in
    if kits == [ ] then
      isOpen r.reaches r.declined.reaches
    else
      builtins.any (id: isOpen (r.nestedAt.${id} or { }) (r.declined.nestedAt.${id} or [ ])) kits;
  # for ann it is on; for bob it tests a name that nobody supplies
  unsure = guard (pred.any [
    (pred.eq [ "user" ] "ann")
    (pred.has "ghost")
  ]) (mark "label");
  offForBob = guard (pred.eq [ "user" ] "ann") (mark "label");
in
{
  flake.tests.content-is-for-who-included-it = {
    # RED before: `label@bob` too, where `kit` names the host, nobody, or tests the host.
    test-one-asks = {
      expr = perWay (
        kit:
        listing {
          defs = [
            {
              who = only "ann" [ "kit" ];
              inherit kit label;
            }
          ];
        }
      );
      expected = {
        plain = "label@ann";
        host = "kit@h label@ann";
        empty = "kit@ label@ann";
        guarded = "kit@h label@ann";
      };
    };
    test-everybody-asks-or-the-host-does = {
      expr =
        map
          (
            x:
            listing (
              {
                defs = [
                  {
                    who = x.who or (everybody [ "kit" ]);
                    kit = { host, ... }: lists [ "label" ];
                    inherit label;
                  }
                ];
              }
              // removeAttrs x [ "who" ]
            )
          )
          [
            { }
            {
              who = only "ann" [ "kit" ];
              members = [
                "who"
                "kit"
              ];
            }
            {
              who = only "ann" [ "kit" ];
              members = [
                "kit"
                "who"
              ];
            }
          ];
      expected = [
        "kit@h label@ann label@bob"
        "kit@h label@ann label@bob"
        "kit@h label@ann label@bob"
      ];
    };
    # Two ways to one occurrence are one: by a plain aspect, by a function, and by both.
    test-the-way-is-not-asked = {
      expr =
        map
          (
            xs:
            listing {
              defs = [
                {
                  who = only "ann" xs;
                  near = lists [ "kit" ];
                  far = { host, ... }: lists [ "near" ];
                  kit = { host, ... }: lists [ "label" ];
                  inherit label;
                }
              ];
            }
          )
          [
            [ "near" ]
            [
              "kit"
              "near"
            ]
            [
              "near"
              "kit"
            ]
            [
              "far"
              "kit"
            ]
          ];
      expected = [
        "kit@h label@ann"
        "kit@h label@ann"
        "kit@h label@ann"
        "far@h kit@h label@ann"
      ];
    };
    # A function written in the list is for the same people as one that is named, one and three deep. RED before: for
    # bob too.
    test-a-function-written-in-the-list = {
      expr =
        let
          deep = n: inside: if n == 0 then inside else deep (n - 1) ({ host, ... }: lists [ inside ]);
        in
        map
          (
            kit:
            listing {
              defs = [
                {
                  who = only "ann" [ "kit" ];
                  inherit kit;
                }
              ];
            }
          )
          [
            (deep 1 label)
            (deep 3 label)
            ({ }: lists [ label ])
          ];
      expected = [
        "kit@h kit@h+ann"
        "kit@h kit@h+ann"
        "kit@ kit@ann"
      ];
    };
    # `x` by the host and by the user. RED before: the host's part once for each who asks, through a plain `kit`.
    test-each-definition-once = {
      expr = perWay (
        kit:
        map
          (
            who:
            listing {
              defs = [
                {
                  inherit who kit;
                  label = { user, ... }: mark "u";
                }
                { label = { host, ... }: mark "h"; }
              ];
            }
          )
          [
            (everybody [ "kit" ])
            (only "ann" [ "kit" ])
          ]
      );
      expected =
        let
          with' = kit: [
            (kit + "label@ann label@bob label@h")
            (kit + "label@ann label@h")
          ];
        in
        {
          plain = with' "";
          host = with' "kit@h ";
          empty = with' "kit@ ";
          guarded = with' "kit@h ";
        };
    };
    # `kit` by the host (lists `label`) and by the user (lists `l2`): whose list stands, for whom.
    test-lists-compete-within-one-occurrence = {
      expr =
        let
          at =
            user: who: members:
            listing {
              inherit members;
              defs = [
                {
                  inherit who label;
                  kit = { host, ... }: lists [ "label" ];
                  l2 = { user, ... }: mark "l2";
                }
                { kit = user; }
              ];
            };
          forced = { user, ... }: lists (mkForce [ "l2" ]);
          bobForces = { user, ... }: lists (if user == "bob" then mkForce [ "l2" ] else [ ]);
          empty = { user, ... }: lists (mkForce [ ]);
          equal = { user, ... }: lists [ "l2" ];
          ann = only "ann" [ "kit" ];
          both = everybody [ "kit" ];
        in
        builtins.mapAttrs
          (_: user: {
            ann = at user ann [ "who" ];
            both = at user both [ "who" ];
            host = at user ann [
              "who"
              "kit"
            ];
          })
          {
            inherit
              forced
              bobForces
              empty
              equal
              ;
          };
      expected = {
        forced = {
          ann = "kit@ann kit@h l2@ann";
          both = "kit@ann kit@bob kit@h l2@ann l2@bob";
          host = "kit@ann kit@bob kit@h l2@ann l2@bob label@ann label@bob";
        };
        bobForces = {
          ann = "kit@ann kit@h label@ann";
          both = "kit@ann kit@bob kit@h l2@bob label@ann";
          host = "kit@ann kit@bob kit@h l2@bob label@ann label@bob";
        };
        empty = {
          ann = "kit@ann kit@h";
          both = "kit@ann kit@bob kit@h";
          host = "kit@ann kit@bob kit@h label@ann label@bob";
        };
        equal = {
          ann = "kit@ann kit@h l2@ann label@ann";
          both = "kit@ann kit@bob kit@h l2@ann l2@bob label@ann label@bob";
          host = "kit@ann kit@bob kit@h l2@ann l2@bob label@ann label@bob";
        };
      };
    };
    # Within one occurrence the definitions count as one aspect for cuts as well: what bob's definition of `kit` cuts is
    # cut below the host's part too, for bob. Where the host asks, the definitions stand apart.
    test-what-one-definition-cuts-holds-for-the-others = {
      expr =
        map
          (
            members:
            listing {
              inherit members;
              defs = [
                {
                  who = everybody [ "kit" ];
                  kit = { host, ... }: lists [ "label" ];
                  inherit label;
                }
                { kit = { user, ... }: { without = if user == "bob" then [ "label" ] else [ ]; }; }
              ];
            }
          )
          [
            [ "who" ]
            [
              "who"
              "kit"
            ]
          ];
      expected = [
        "kit@ann kit@bob kit@h label@ann"
        "kit@ann kit@bob kit@h label@ann label@bob"
      ];
    };
    # A definition that takes a user if there is one holds for the host too, where nobody is. Where ann asks beside the
    # host, the host's part is the one that it has anyway, and nothing comes twice.
    test-a-part-that-says-less-is-not-there-twice = {
      expr =
        map
          (
            members:
            listing {
              inherit members;
              defs = [
                {
                  who = only "ann" [ "kit" ];
                  kit = { host, ... }: lists [ "label" ];
                  inherit label;
                }
                {
                  kit =
                    {
                      user ? "none",
                      ...
                    }:
                    mark user;
                }
              ];
            }
          )
          [
            [ "who" ]
            [
              "who"
              "kit"
            ]
          ];
      expected = [
        "kit@ann kit@h label@ann"
        "kit@ann kit@h label@ann label@bob"
      ];
    };
    # The rack asks. An occurrence holds two parts of `a` for ann, one of them with a forced list, and the dot's
    # list loses to it: `e` of the user alone, which only that list leads to, is not there (`e@ann`).
    test-a-list-that-was-forced-away-does-not-act = {
      expr = listing {
        at = "r";
        members = [ "c" ];
        defs = [
          {
            c = lists [ "e" ];
            e = { host, user, ... }: lists [ "b" ];
            b = lists [ "a" ];
            a =
              {
                host,
                user,
                dot,
                ...
              }:
              lists [ "c" ];
          }
          {
            a = { user, ... }: lists (mkForce [ ]);
            e = { user, ... }: mark "e2";
          }
          {
            a = { host, user, ... }: mark "a1";
          }
        ];
      };
      expected = "a@ann a@bob a@h+ann a@h+bob a@mail+h+ann e@h+ann e@h+bob";
    };
    # A cut acts on the way it stands on: bob's way cuts `label`. RED before, through a function: `label@bob` too.
    test-a-cut-is-for-whom-it-stands = {
      expr = perWay (
        kit:
        listing {
          defs = [
            {
              who = { user, ... }: lists [ "kit" ] // { without = if user == "bob" then [ "label" ] else [ ]; };
              inherit kit label;
            }
          ];
        }
      );
      expected = {
        plain = "label@ann";
        host = "kit@h label@ann";
        empty = "kit@ label@ann";
        guarded = "kit@h label@ann";
      };
    };
    # THE RELATION BEFORE ITS UNION BY INSTANCE. `kit` is one instance; for ann it leads to hers and for bob to his. Where
    # nothing below asks for whom it is, one occurrence stands for both. `""` is what the host asked for itself.
    test-the-occurrences-of-a-scope = {
      expr =
        let
          at =
            label:
            let
              r =
                (relationOf {
                  defs = [
                    {
                      who = everybody [ "kit" ];
                      kit = { host, ... }: lists [ "label" ];
                      inherit label;
                    }
                  ];
                }).byNode.h;
              occ = r.occurrences;
              whom =
                key:
                let
                  i = occ.${key}.instance;
                in
                "${builtins.head r.instantiates.${i}}@${
                  builtins.concatStringsSep "+" (map (s: nameOf.${s}) (builtins.attrValues r.vertices.${i}.formals))
                }";
              below = key: builtins.concatLists (builtins.attrValues occ.${key}.leads);
            in
            {
              asked = builtins.sort builtins.lessThan (map whom (below ""));
              # each way from the host, two steps down
              ways = builtins.sort builtins.lessThan (
                builtins.concatMap (
                  who: builtins.concatMap (kit: map (l: "${whom who} ${whom kit} ${whom l}") (below kit)) (below who)
                ) (below "")
              );
              kits = builtins.length (
                builtins.filter (key: key != "" && whom key == "kit@h") (builtins.attrNames occ)
              );
            };
        in
        {
          user = at ({ user, ... }: mark "label");
          host = at ({ host, ... }: mark "label");
        };
      expected = {
        user = {
          asked = [
            "who@ann"
            "who@bob"
          ];
          kits = 2;
          ways = [
            "who@ann kit@h label@ann"
            "who@bob kit@h label@bob"
          ];
        };
        host = {
          asked = [
            "who@ann"
            "who@bob"
          ];
          kits = 1;
          ways = [
            "who@ann kit@h label@h"
            "who@bob kit@h label@h"
          ];
        };
      };
    };
    # What an occurrence follows and what of it lost its list: ann forces the list of `kit`, and bob does not.
    test-an-occurrence-that-lost-its-list-follows-nothing = {
      expr =
        let
          r =
            (relationOf {
              defs = [
                {
                  who = everybody [ "kit" ];
                  kit = { host, ... }: lists [ "plain" ];
                  plain = mark "plain";
                }
                { kit = { user, ... }: lists (if user == "ann" then mkForce [ ] else [ ]); }
              ];
            }).byNode.h;
          occ = r.occurrences;
          kitsOf =
            who:
            map (key: occ.${key}.follows) (
              builtins.filter (key: r.vertices.${occ.${key}.instance}.formals == { host = src "h"; }) (
                occ.${who}.leads.kit
              )
            );
        in
        builtins.listToAttrs (
          map (who: {
            name = nameOf.${r.vertices.${who}.formals.user};
            value = kitsOf who;
          }) occ."".leads.who
        );
      expected = {
        ann = [ { } ];
        bob = [ null ];
      };
    };
    # A function in the list of the plain `base` is asked for by the host, and each occurrence leads to what that gave for
    # whom it stands. `kit`, which both users include, leads to it, so it does not stand for both at once.
    test-an-occurrence-leads-to-its-functions-in-plain-lists = {
      expr =
        let
          r =
            (relationOf {
              members = [
                "who"
                "base"
              ];
              defs = [
                {
                  who = everybody [ "kit" ];
                  kit = { host, ... }: lists [ "base" ];
                  base = lists [ (guard (pred.has "user") (mark "label")) ];
                }
              ];
            }).byNode.h;
          occ = r.occurrences;
          users =
            keys:
            builtins.sort builtins.lessThan (
              map (key: nameOf.${r.vertices.${occ.${key}.instance}.formals.user}) keys
            );
          leads = key: builtins.concatLists (builtins.attrValues occ.${key}.leads);
        in
        builtins.listToAttrs (
          map (who: {
            name = nameOf.${r.vertices.${who}.formals.user};
            value = users (builtins.concatMap leads (leads who));
          }) occ."".leads.who
        );
      expected = {
        ann = [ "ann" ];
        bob = [ "bob" ];
      };
    };
    # For whom an occurrence stands is told by ids: no name of a user is read.
    test-no-value-is-read = {
      expr = listing {
        name = n: throw "the name of ${n} was read";
        defs = [
          {
            who = everybody [ "kit" ];
            kit = { host, ... }: lists [ "label" ];
            inherit label;
          }
        ];
      };
      expected = "kit@h label@ann label@bob";
    };
    # Served before: what nobody can decide for bob was dropped without a word as soon as ann was served.
    test-what-nobody-decides-for-one-is-open-for-all = {
      expr = perWay (
        kit:
        builtins.mapAttrs
          (
            _: who:
            leftOpen "label" {
              nodeKinds = null;
              defs = [
                {
                  inherit who kit;
                  label = unsure;
                }
              ];
            }
          )
          {
            both = everybody [ "kit" ];
            bob = only "bob" [ "kit" ];
            ann = only "ann" [ "kit" ];
          }
      );
      expected = perWay (_: {
        both = true;
        bob = true;
        ann = false;
      });
    };
    # A condition that is false for one changes nothing for the other.
    test-off-for-one-is-no-doubt = {
      expr = leftOpen "label" {
        nodeKinds = null;
        defs = [
          {
            who = everybody [ "kit" ];
            kit = lists [ "label" ];
            label = offForBob;
          }
        ];
      };
      expected = false;
    };
  };
}
