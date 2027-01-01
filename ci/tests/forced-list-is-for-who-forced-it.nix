# WHAT ONE RECEIVER'S DEFINITION TAKES FROM A LIST IS TAKEN FROM THAT RECEIVER ALONE, wherever the content is read. The
# rack `r` holds the hosts `h` and `g`; `h` has the users ann, bob and eve, `g` has dan and a second user called ann.
# `x` lists `k`, which is there for each user, and a definition of ann's forces that list away: at `h` all but ann have
# `k`, as at ann herself. Every answer is read by occurrence, each edge as `who lists > what @ for whom`.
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
  inherit (builtins)
    attrNames
    attrValues
    concatMap
    elem
    ;
  inherit (genMerge)
    mkDefault
    mkForce
    mkOverride
    ;
  src = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
  entity = key: parent: {
    inherit key parent;
  };
  entities = {
    r = entity "rack" null;
    h = entity "host" "r";
    g = entity "host" "r";
    ann = entity "user" "h";
    bob = entity "user" "h";
    eve = entity "user" "h";
    ann2 = entity "user" "g";
    dan = entity "user" "g";
  };
  called = n: if n == "ann2" then "ann" else n;
  nameOf = builtins.listToAttrs (
    map (n: {
      name = src n;
      value = n;
    }) (attrNames entities)
  );
  doorOver = import ../fixtures/closure-door.nix {
    inherit aspects;
    T = genAlgebra.term genIdentity.hashIdentity;
  };
  sourcesOf =
    n:
    {
      ${entities.${n}.key} = src n;
    }
    // (if entities.${n}.parent == null then { } else sourcesOf entities.${n}.parent);
  lists = includes: { inherit includes; };
  mark = n: { nixos.marks = [ n ]; };
  isFunction = f: builtins.isFunction f || f ? writtenAtClassKey;
  relationOf =
    {
      defs,
      members ? [ "x" ],
      at ? [
        "h"
        "ann"
        "bob"
      ],
      nodeKinds ? [
        "rack"
        "host"
        "user"
      ],
      ...
    }:
    let
      # each function of each definition goes to the door under a name of its own
      named = prelude.imap0 (i: d: {
        fns = prelude.filterAttrs (_: isFunction) d;
        site = name: "${toString i}:${name}";
        rest = prelude.filterAttrs (_: f: !(isFunction f)) d;
      }) defs;
      door = doorOver (
        builtins.foldl' (
          acc: d:
          acc
          // builtins.listToAttrs (
            map (name: {
              name = d.site name;
              value = d.fns.${name};
            }) (attrNames d.fns)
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
    in
    aspects.instancesFor cnf values
      {
        suppliers = builtins.listToAttrs (
          map (n: {
            name = src n;
            value.${entities.${n}.key} = called n;
          }) (attrNames entities)
        );
        containment = builtins.mapAttrs (n: e: {
          inherit (e) parent key;
          identity = src n;
          marked = false;
          bindings = { };
        }) entities;
        cuts = { };
      }
      (
        prelude.genAttrs at (n: {
          members = map (m: nodeIdOf.${m}) members;
          sources = sourcesOf n;
        })
      );
  sorted = xs: builtins.sort builtins.lessThan (prelude.unique xs);
  # What the scope `n` has below its members, each edge once.
  edgesOf =
    relation: n:
    let
      row = relation.byNode.${n};
      rows = row.occurrences;
      to =
        key:
        let
          v = row.vertices.${rows.${key}.instance};
          innermost = builtins.filter (k: v.formals ? ${k}) [
            "user"
            "host"
            "rack"
          ];
        in
        builtins.head row.instantiates.${rows.${key}.instance}
        + (if innermost == [ ] then "" else "@${nameOf.${v.formals.${builtins.head innermost}}}");
      next =
        key:
        concatMap (
          o:
          concatMap attrValues [
            o.leads
            o.parts
          ]
        ) [ rows.${key} ];
      reached = builtins.genericClosure {
        startSet = map (key: { inherit key; }) (concatMap (l: l) (next ""));
        operator = x: map (key: { inherit key; }) (concatMap (l: l) (next x.key));
      };
    in
    builtins.concatStringsSep " " (
      sorted (
        concatMap (
          x:
          map (key: "${builtins.head row.instantiates.${rows.${x.key}.instance}}>${to key}") (
            concatMap (l: l) (next x.key)
          )
        ) reached
      )
    );
  read =
    p:
    let
      relation = relationOf p;
    in
    builtins.mapAttrs (n: _: edgesOf relation n) relation.byNode;
  atHost = p: (read (p // { at = [ "h" ]; })).h;
  # who is named says `v`, and the others nothing
  say = names: v: { user, ... }: if elem user names then v else { };
  away = names: say names (lists (mkForce [ ]));
  k = { user, ... }: mark "k";
  x = lists [ "k" ];
  # an aspect of the host's own between `x` and `k`
  mid = { host, ... }: lists [ "k" ];
  xMid = lists [ "mid" ];
in
{
  flake.tests.forced-list-is-for-who-forced-it = {
    # RED before: `x>k@ann` at the host.
    test-one-some-and-all-force = {
      expr =
        map
          (
            names:
            atHost {
              defs = [
                { inherit x k; }
                { x = away names; }
              ];
            }
          )
          [
            [ ]
            [ "ann" ]
            [
              "ann"
              "eve"
            ]
            [
              "ann"
              "bob"
              "eve"
            ]
          ];
      expected = [
        "x>k@ann x>k@bob x>k@eve"
        "x>k@bob x>k@eve"
        "x>k@bob"
        ""
      ];
    };
    test-each-reads-its-own = {
      expr = read {
        defs = [
          { inherit x k; }
          { x = away [ "ann" ]; }
        ];
      };
      expected = {
        h = "x>k@bob x>k@eve";
        ann = "";
        bob = "x>k@bob";
      };
    };
    # A stronger list is what takes it away, whatever it is called; one of the same rank stands beside the host's.
    # RED before in `fifty`, `sixty`, `other` and `default`.
    test-priorities = {
      expr =
        builtins.mapAttrs
          (
            _: d:
            atHost {
              defs = [
                {
                  x = lists (d.host or [ "k" ]);
                  inherit k;
                  l = { host, ... }: mark "l";
                }
                { x = say [ "ann" ] (lists d.ann); }
              ];
            }
          )
          {
            fifty.ann = mkOverride 50 [ ];
            sixty.ann = mkOverride 60 [ ];
            other.ann = mkForce [ "l" ];
            same.ann = mkForce [ "k" ];
            default = {
              host = mkDefault [ "k" ];
              ann = [ "l" ];
            };
            ordinary.ann = [ "l" ];
            weaker.ann = mkDefault [ ];
            both = {
              host = mkForce [ "k" ];
              ann = mkForce [ ];
            };
          };
      expected =
        let
          all = "x>k@ann x>k@bob x>k@eve";
          others = "x>k@bob x>k@eve";
        in
        {
          fifty = others;
          sixty = others;
          other = "${others} x>l@h";
          same = all;
          default = "${others} x>l@h";
          ordinary = "${all} x>l@h";
          weaker = all;
          both = all;
        };
    };
    # THROUGH ANY NUMBER OF ASPECTS. What lies between is the host's own, so the host keeps it, and `k` below it is for
    # all but ann. RED before in each.
    test-what-the-list-brings-is-closed-for-ann = {
      expr =
        builtins.mapAttrs
          (
            _: d:
            atHost {
              defs = [
                ({ inherit k; } // d)
                { x = away [ "ann" ]; }
              ];
            }
          )
          {
            host = {
              x = xMid;
              inherit mid;
            };
            deep = {
              x = lists [ "m1" ];
              m1 = { host, ... }: lists [ "m2" ];
              m2 = { host, ... }: lists [ "mid" ];
              inherit mid;
            };
            cycle = {
              x = xMid;
              mid =
                { host, ... }:
                lists [
                  "x"
                  "k"
                ];
            };
            written = {
              x = xMid;
              mid = { host, ... }: lists [ k ];
            };
            inHand.x = { host, ... }: lists [ k ];
            inHandDeep.x = { host, ... }: lists [ ({ host, ... }: lists [ "k" ]) ];
            child = {
              x = lists [ "c" ];
              c = { user, ... }: lists [ "mid" ];
              inherit mid;
            };
          };
      expected = {
        host = "mid>k@bob mid>k@eve x>mid@h";
        deep = "m1>m2@h m2>mid@h mid>k@bob mid>k@eve x>m1@h";
        cycle = "mid>k@bob mid>k@eve mid>x mid>x@bob mid>x@eve x>mid@h";
        written = "mid>mid@bob mid>mid@eve x>mid@h";
        inHand = "x>x@bob x>x@eve";
        inHandDeep = "x>k@bob x>k@eve";
        child = "c>mid@h mid>k@bob mid>k@eve x>c@bob x>c@eve";
      };
    };
    # `mid` has a part of the host's and one of each user's: neither part of ann's comes, and what the host's brings is
    # for the others. RED before.
    test-an-aspect-of-several-definitions-between = {
      expr = atHost {
        defs = [
          {
            x = xMid;
            mid = lists [ "k" ];
            inherit k;
          }
          {
            x = away [ "ann" ];
            mid = { user, ... }: mark "mid";
          }
        ];
      };
      expected = "mid>k@bob mid>k@eve x>mid x>mid@bob x>mid@eve";
    };
    # ONE READER THAT ARRIVES BY TWO WAYS: for the host by `t`, and for each user by `u`. RED before.
    test-two-ways-to-the-list = {
      expr =
        map
          (
            u:
            atHost {
              members = [
                "t"
                "u"
              ];
              defs = [
                {
                  inherit x k u;
                  t = { host, ... }: lists [ "x" ];
                  s = lists [ "x" ];
                }
                { x = away [ "ann" ]; }
              ];
            }
          )
          [
            ({ user, ... }: lists [ "s" ])
            (say [ "ann" ] (lists [ "s" ]))
            (say [ "bob" ] (lists [ "s" ]))
          ];
      expected = [
        "t>x t>x@ann t>x@bob t>x@eve u>x u>x@ann u>x@bob u>x@eve x>k@bob x>k@eve"
        "t>x t>x@ann t>x@bob t>x@eve u>x u>x@ann x>k@bob x>k@eve"
        "t>x t>x@ann t>x@bob t>x@eve u>x u>x@bob x>k@bob x>k@eve"
      ];
    };
    # Reached through another aspect alone, the list is met one step later. RED before.
    test-the-list-stands-one-step-down = {
      expr = atHost {
        members = [ "t" ];
        defs = [
          {
            inherit x k;
            t = { host, ... }: lists [ "x" ];
          }
          { x = away [ "ann" ]; }
        ];
      };
      expected = "t>x t>x@ann t>x@bob t>x@eve x>k@bob x>k@eve";
    };
    # Two lists bring the same. What one of them lost the other still brings, by its own way; where ann forces both,
    # nothing does. With `mid` between, the two ways to it are two occurrences and the scope has both. RED before in
    # `both` and by the edges of `one`.
    test-two-lists-bring-the-same = {
      expr =
        builtins.mapAttrs
          (
            _: d:
            atHost {
              members = [
                "x"
                "y"
              ];
              defs = [
                {
                  x = lists [ d.by ];
                  y = lists [ d.by ];
                  inherit k mid;
                }
                {
                  x = away [ "ann" ];
                  y = away d.y;
                }
              ];
            }
          )
          {
            one = {
              by = "k";
              y = [ "bob" ];
            };
            both = {
              by = "k";
              y = [ "ann" ];
            };
            oneBetween = {
              by = "mid";
              y = [ "bob" ];
            };
            bothBetween = {
              by = "mid";
              y = [ "ann" ];
            };
          };
      expected = {
        one = "x>k@bob x>k@eve y>k@ann y>k@eve";
        both = "x>k@bob x>k@eve y>k@bob y>k@eve";
        oneBetween = "mid>k@ann mid>k@bob mid>k@eve x>mid@h y>mid@h";
        bothBetween = "mid>k@bob mid>k@eve x>mid@h y>mid@h";
      };
    };
    # `x` is closed for ann and eve and `y` for ann: the two ways to one aspect are walked apart, so eve has `k` by `y`
    # and ann by neither. Between them stand a function of the host, one that a plain aspect leads to, one that holds
    # the user's function in its list, and a function of nothing with the host's in its list. A cut in force beside it
    # changes nothing. RED before in each.
    test-two-ways-closed-for-different-people = {
      expr =
        let
          program = cut: d: {
            # what is written for the host is a part of its own where two hosts read it
            at = [
              "h"
              "g"
            ];
            members = [
              "x"
              "y"
            ];
            defs = [
              (
                {
                  x = lists [ "via" ] // cut;
                  y = lists [ "via" ];
                  s = mark "s";
                  inherit mid k;
                }
                // d
              )
              {
                x = away [
                  "ann"
                  "eve"
                ];
                y = away [ "ann" ];
              }
            ];
          };
        in
        builtins.mapAttrs
          (
            _: d:
            prelude.unique [
              (read (program { } d)).h
              (read (program { without = [ "s" ]; } d)).h
            ]
          )
          {
            named.via = mid;
            behindPlain.via = lists [ "mid" ];
            written.via = { host, ... }: lists [ k ];
            writtenForHost.via = { }: lists [ ({ host, ... }: lists [ "k" ]) ];
          };
      expected = {
        named = [ "via>k@bob via>k@eve x>via@h y>via@h" ];
        behindPlain = [ "mid>k@bob mid>k@eve x>mid@h y>mid@h" ];
        written = [ "via>via@bob via>via@eve x>via@h y>via@h" ];
        writtenForHost = [ "via>k@bob via>k@eve via>via@h x>via y>via" ];
      };
    };
    # Read at the rack, `h` and its user ann come to `m1` by a way of their own, and by `x` it is closed for ann. What
    # was made on one way is not taken for the other.
    test-what-is-shared-is-not-closed = {
      expr =
        (read {
          at = [ "r" ];
          members = [
            "x"
            "u"
          ];
          defs = [
            {
              x = lists [ "m1" ];
              u = { host, ... }: if host == "h" then lists [ "m1" ] else { };
              m1 = { rack, ... }: lists [ "m2" ];
              m2 = { rack, ... }: lists [ "k" ];
              k = { host, user, ... }: mark "k";
            }
            { x = { host, user, ... }: if user == "ann" then lists (mkForce [ ]) else { }; }
          ];
        }).r;
      expected = "m1>m2@r m2>k@ann m2>k@bob m2>k@dan m2>k@eve u>m1@r x>m1@r";
    };
    # What ann lists herself, or the host beside `x`, stays hers. So does what the host's function reads of the host.
    test-what-others-bring-stays = {
      expr =
        map
          (
            d:
            atHost {
              members = [
                "x"
                "z"
              ];
              defs = [
                (
                  {
                    inherit x k;
                  }
                  // d
                )
                { x = away [ "ann" ]; }
              ];
            }
          )
          [
            { z = { user, ... }: lists [ "k" ]; }
            { z = { host, ... }: lists [ "k" ]; }
            {
              z = { };
              k = { host, ... }: mark "k";
            }
          ];
      expected = [
        "x>k@bob x>k@eve z>k@ann z>k@bob z>k@eve"
        "x>k@bob x>k@eve z>k@ann z>k@bob z>k@eve"
        "x>k@h"
      ];
    };
    # READ AT THE RACK. A host forces for itself and its users. `userOfHost` forces for one user by a function that
    # names the host as well; a function of the user alone is not asked there, as it is for nobody at a rack, so it
    # takes nothing away. In `there`, `x` is there for each host already. RED before in the first three and in `there`.
    test-read-two-levels-up = {
      expr =
        builtins.mapAttrs
          (
            _: d:
            (read {
              at = [ "r" ];
              members = d.members or [ "x" ];
              defs = [
                (
                  {
                    inherit x;
                    k = { host, user, ... }: mark "k";
                    m = { rack, ... }: lists [ "k" ];
                  }
                  // d.defs or { }
                )
                { x = d.force; }
              ];
            }).r
          )
          (
            let
              hostForces = { host, ... }: if host == "h" then lists (mkForce [ ]) else { };
              userOfHost = { host, user, ... }: if user == "ann" then lists (mkForce [ ]) else { };
            in
            {
              host.force = hostForces;
              hostBetween = {
                defs.x = lists [ "m" ];
                force = hostForces;
              };
              userOfHost.force = userOfHost;
              there = {
                members = [ "u" ];
                defs.u = { host, ... }: lists [ "x" ];
                force = userOfHost;
              };
              userAlone.force = away [ "ann" ];
            }
          );
      expected = {
        host = "x>k@ann2 x>k@dan";
        hostBetween = "m>k@ann2 m>k@dan x>m@r";
        userOfHost = "x>k@bob x>k@dan x>k@eve";
        there = "u>x u>x@ann u>x@ann2 u>x@bob u>x@dan u>x@eve x>k@bob x>k@dan x>k@eve";
        userAlone = "x>k@ann x>k@ann2 x>k@bob x>k@dan x>k@eve";
      };
    };
    # TWO HOSTS WITH ONE ASPECT. `x` and `mid` are one vertex for both, and who forced is a user of one of them. The user
    # of `g` who is called ann as well is another one. RED before.
    test-two-hosts-have-one-vertex = {
      expr =
        let
          relation = relationOf {
            at = [
              "h"
              "g"
            ];
            defs = [
              {
                x = xMid;
                mid = { }: lists [ "k" ];
                inherit k;
              }
              {
                x = { host, user, ... }: if host == "h" && user == "ann" then lists (mkForce [ ]) else { };
              }
            ];
          };
          mids =
            n:
            builtins.filter (id: relation.instantiates.${id} == [ "mid" ]) (attrNames relation.nestedAt.${n});
          # the walk of both hosts together, which the scopes' own rows are not read from
          together =
            n:
            map (id: nameOf.${relation.vertices.${id}.formals.user}) (
              concatMap (id: relation.nestedAt.${n}.${id}.k) (mids n)
            );
        in
        {
          h = edgesOf relation "h";
          g = edgesOf relation "g";
          shared = mids "h" == mids "g";
          together = map (n: sorted (together n)) [
            "h"
            "g"
          ];
        };
      expected = {
        h = "mid>k@bob mid>k@eve x>mid";
        g = "mid>k@ann2 mid>k@dan x>mid";
        shared = true;
        together = [
          [
            "bob"
            "eve"
          ]
          [
            "ann2"
            "dan"
          ]
        ];
      };
    };
    # A function at a class key is no element of the list: `x`'s own stays for ann, also where bob forces that key. What
    # the forced list holds of them goes, and so does `x`'s own where the list that brought `x` is the forced one.
    # RED before in all.
    test-functions-at-class-keys = {
      expr =
        let
          own = {
            writtenAtClassKey = "nixos";
            fn = { host, user, ... }: { marks = [ "c" ]; };
          };
          both = {
            inherit k;
            x =
              { host, ... }:
              lists [
                own
                "k"
              ];
          };
        in
        builtins.mapAttrs
          (
            _: d:
            atHost {
              members = d.members or [ "x" ];
              inherit (d) defs;
            }
          )
          {
            own.defs = [
              both
              { x = away [ "ann" ]; }
            ];
            keyForced.defs = [
              both
              { x = away [ "ann" ]; }
              { x = say [ "bob" ] { nixos = mkForce { marks = [ "w" ]; }; }; }
            ];
            inList.defs = [
              {
                x = { host, ... }: lists [ (lists [ own ]) ];
              }
              { x = away [ "ann" ]; }
            ];
            above = {
              members = [ "o" ];
              defs = [
                (both // { o = lists [ "x" ]; })
                { o = away [ "ann" ]; }
              ];
            };
          };
      expected = {
        own = "x>k@bob x>k@eve x>x@ann x>x@bob x>x@eve";
        keyForced = "x>k@bob x>k@eve";
        inList = "x>x@bob x>x@eve";
        above = "o>x@h x>k@bob x>k@eve x>x@bob x>x@eve";
      };
    };
    # Cuts beside it: the host's own holds, and ann's is hers.
    test-beside-a-cut = {
      expr = read {
        defs = [
          {
            x =
              lists [
                "k"
                "s"
              ]
              // {
                without = [ "s" ];
              };
            s = { user, ... }: mark "s";
            inherit k;
          }
          { x = away [ "ann" ]; }
        ];
      };
      expected = {
        h = "x>k@bob x>k@eve";
        ann = "";
        bob = "x>k@bob";
      };
    };
    # NO ID CHANGES: what the scope still has is the same vertex as where nobody forces. An occurrence differs only
    # where its way is closed for somebody below it: `u` of bob is on a way that is closed for ann, and has no key for that.
    test-the-vertices-are-the-same = {
      expr =
        let
          program = names: {
            at = [ "h" ];
            defs = [
              {
                x = lists [
                  "mid"
                  "u"
                  "plain"
                ];
                inherit mid k;
                plain = lists [ "below" ];
                below = { host, ... }: lists [ "k" ];
                u = { user, ... }: lists [ "k" ];
              }
              { x = away names; }
            ];
          };
          free = (relationOf (program [ ])).byNode.h;
          forced = (relationOf (program [ "ann" ])).byNode.h;
          isId = key: key == "" || forced.vertices ? ${key};
          keyed = builtins.filter (key: !(isId key)) (attrNames forced.occurrences);
        in
        {
          known = builtins.all (id: free.vertices ? ${id}) (attrNames forced.vertices);
          keyedAspects = sorted (
            map (key: builtins.head forced.instantiates.${forced.occurrences.${key}.instance}) keyed
          );
          # an aspect on a closed way is none that the scope asked for itself
          scope = attrNames forced.occurrences."".leads;
        };
      expected = {
        known = true;
        keyedAspects = [
          "below"
          "mid"
        ];
        scope = [ "x" ];
      };
    };
    # What nothing decides is refused by name behind a closed way as before it.
    test-what-nothing-decides-is-still-said = {
      expr =
        map
          (
            names:
            builtins.length (
              attrNames
                (relationOf {
                  at = [ "h" ];
                  nodeKinds = null;
                  defs = [
                    {
                      x = xMid;
                      mid = { host, ... }: lists [ "s" ];
                      s = lists [ (aspects.guard (aspects.pred.has "nobody") (mark "s")) ];
                    }
                    { x = away names; }
                  ];
                }).byNode.h.undecided.reaches
            )
          )
          [
            [ ]
            [ "ann" ]
          ];
      expected = [
        1
        1
      ];
    };
    # The function of one for whom the list is closed is not run for it. RED before: the host's reading threw.
    test-what-is-closed-is-not-run = {
      expr = atHost {
        defs = [
          {
            inherit x;
            k = { user, ... }: if user == "ann" then throw "run" else mark "k";
          }
          { x = away [ "ann" ]; }
        ];
      };
      expected = "x>k@bob x>k@eve";
    };
  };
}
