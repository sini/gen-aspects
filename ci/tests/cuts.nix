# WHAT A CUT STOPS, READ OFF THE RELATION ITSELF. `without` is a key of category `"cut"`: `x` listed there
# on `a` is not visited below `a` (lib/cuts.nix). A cell reads what `instancesFor` publishes for a scope,
# never only what a delivery makes of it: an empty delivery can come from a cut, from a guard that is off,
# or from a fault, and only the sets tell them apart.
#
# Host `h` holds the users `ann` and `bob`. A place is an aspect's id, or `<aspect>@<user>` here for an
# instance, with `/includes/<i>` for inline content below it.
{
  aspects,
  genAlgebra,
  genIdentity,
  genMerge,
  mkSchemaEval,
  ...
}:
let
  T = genAlgebra.term genIdentity.hashIdentity;
  doorOver = import ../fixtures/closure-door.nix { inherit aspects T; };
  inherit (aspects) guard pred;
  inherit (genMerge) mkDefault mkForce;
  src = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
  open = pred.has "home";
  on = pred.has "host";
  off = pred.all [
    on
    (pred.not on)
  ];
  inc = includes: { inherit includes; };
  cut = without: { inherit without; };
  entity = parent: key: n: {
    inherit parent key;
    identity = src n;
    marked = false;
    bindings = { };
  };
  # `scopes.<name>`: its members, or `{ members; user ? ; host ? ; }` (binding ann too; another scope of `host`)
  run =
    {
      defs,
      scopes,
      fns ? { },
      cuts ? { },
      keyed ? true,
      suppliers ? { },
      nodeKinds ? null,
      # users below the host, beside ann and bob
      more ? [ ],
    }:
    let
      door = doorOver fns;
      cnf = {
        inherit nodeKinds;
        inherit (door) ref;
        keySemantics = {
          classOne.category = "class";
        }
        // (if keyed then { without.category = "cut"; } else { });
      };
      tree =
        (mkSchemaEval (
          cnf
          // {
            modules = map (
              d:
              if builtins.isFunction d then
                ({ config, ... }: { config.aspects = d config.aspects; })
              else
                { config.aspects = d; }
            ) ((if builtins.isList defs then defs else [ defs ]) ++ [ door.nodes ]);
          }
        )).config.aspects;
      relation =
        aspects.instancesFor cnf tree
          {
            suppliers =
              builtins.mapAttrs (_: x: x) (
                builtins.listToAttrs (
                  map (h: {
                    name = src h;
                    value.host = h;
                  }) (builtins.attrNames scopes)
                )
              )
              // {
                ${src "ann"}.user = "ann";
                ${src "bob"}.user = "bob";
              }
              // builtins.listToAttrs (
                map (u: {
                  name = src u;
                  value.user = u;
                }) more
              )
              // suppliers;
            containment = {
              h = entity null "host" "h";
              ann = entity "h" "user" "ann";
              bob = entity "h" "user" "bob";
            }
            // builtins.listToAttrs (
              map (name: {
                inherit name;
                value = entity "h" "user" name;
              }) more
            );
            inherit cuts;
          }
          (
            builtins.mapAttrs (h: s: {
              members = s.members or s;
              sources = {
                host = src (s.host or h);
              }
              // (if s ? user then { user = src "ann"; } else { });
            }) scopes
          );
      readable =
        place:
        let
          m = builtins.match "(aspect-instance:[0-9a-f]{64})(.*)" place;
          v = relation.vertices.${builtins.head m};
          user = v.formals.user or null;
        in
        if m == null then
          place
        else
          "${builtins.head relation.instantiates.${builtins.head m}}${
            if user == src "ann" then
              "@ann"
            else if user == src "bob" then
              "@bob"
            else
              "@"
          }${builtins.elemAt m 1}";
      places =
        s:
        builtins.listToAttrs (
          map (p: {
            name = readable p;
            value = s.${p};
          }) (builtins.attrNames s)
        );
    in
    {
      inherit relation tree cnf;
      # a scope's two sets, each place by a name a reader knows
      cutAt = h: builtins.mapAttrs (_: places) relation.cut.${h};
      stopped = h: places relation.cut.${h}.decided;
      behind = h: places relation.cut.${h}.pending;
      edges = h: builtins.mapAttrs (_: builtins.length) relation.reaches.${h};
    };
  refuses = v: !(builtins.tryEval (builtins.deepSeq v v)).success;
  leaves = {
    x = { };
    y = { };
  };
  at = members: { h = members; };
  nothing = {
    decided = { };
    pending = { };
  };

  twoWays =
    more:
    run {
      scopes = {
        h = {
          members = [
            "a"
            "b"
          ];
          user = true;
        };
        k = {
          members = [ "a" ];
          user = true;
          host = "h";
        };
        # binds the host alone, so the part is an instance of its own
        z = {
          members = [ ];
          host = "h";
        };
      };
      fns = {
        f = { host, ... }: inc [ ({ host, user, ... }: { description = user; } // inc [ "x" ]) ];
        # has to run before its way to f is known
        e = { host, ... }: inc [ "f" ];
      };
      defs = leaves // {
        a = cut [ "x" ] // inc [ "f" ];
        b = inc [ more ];
        s = inc [ "f" ];
      };
    };
  # g is off or undecided; a cuts it above s, b lists it itself
  cutAndAsked =
    condition: h: suppliers:
    run {
      inherit suppliers;
      scopes = {
        inherit h;
        k = [ "b" ];
      };
      defs = {
        a = cut [ "g" ] // inc [ "s" ];
        b = inc [ "g" ];
        s = inc [ "g" ];
        g = guard condition { };
      };
    };
in
{
  flake.tests.cuts = {
    test-nothing-is-said-where-nothing-can-be-cut = {
      expr = {
        no-key =
          (run {
            scopes = at [ "a" ];
            defs = leaves // {
              a = inc [ "x" ];
            };
            keyed = false;
          }).relation.cut;
        a-key-nobody-uses =
          (run {
            scopes = at [ "a" ];
            defs = leaves // {
              a = inc [ "x" ];
            };
          }).relation.cut;
        a-scopes-own-alone =
          (run {
            scopes = {
              h = [ "a" ];
              k = [ "a" ];
            };
            defs = leaves // {
              a = inc [ "x" ];
            };
            keyed = false;
            cuts.h = [ "x" ];
          }).relation.cut;
      };
      expected = {
        no-key = null;
        a-key-nobody-uses.h = nothing;
        a-scopes-own-alone = {
          h = nothing // {
            decided.a = [ "x" ];
          };
          k = nothing;
        };
      };
    };
    test-a-target-is-stopped-at-a-place-when-every-visit-of-it-stops-it = {
      expr =
        let
          shared =
            ca: cb:
            (run {
              scopes = at [
                "a"
                "b"
              ];
              defs = leaves // {
                a = cut ca // inc [ "s" ];
                b = cut cb // inc [ "s" ];
                s = inc [
                  "x"
                  "y"
                ];
              };
            }).stopped
              "h";
        in
        {
          both-cut-x = shared [ "x" "y" ] [ "x" ];
          each-is-free-somewhere = shared [ "x" ] [ "y" ];
        };
      expected = {
        both-cut-x.s = [ "x" ];
        each-is-free-somewhere = { };
      };
    };
    test-places = {
      expr = {
        inline-content =
          (run {
            scopes = at [ "a" ];
            defs = leaves // {
              a = inc [
                "y"
                (
                  cut [ "x" ]
                  // inc [
                    "x"
                    "y"
                  ]
                )
                "x"
              ];
            };
          }).stopped
            "h";
        an-instance-of-one-user =
          (run {
            scopes = at [ "f" ];
            fns.f = { user, ... }: cut (if user == "bob" then [ "x" ] else [ ]) // inc [ "x" ];
            defs = leaves;
          }).stopped
            "h";
        a-member-of-the-scope =
          (run {
            scopes = at [
              "a"
              "x"
            ];
            defs = leaves // {
              a = inc [ "x" ];
            };
            cuts.h = [ "x" ];
          }).stopped
            "h";
      };
      expected = {
        inline-content."a/includes/1" = [ "x" ];
        an-instance-of-one-user."f@bob" = [ "x" ];
        a-member-of-the-scope = {
          "" = [ "x" ];
          a = [ "x" ];
        };
      };
    };
    # The two sets are never one: what is stopped on the decided routes may still come behind the guard.
    test-behind-what-is-undecided = {
      expr = {
        beside-a-cut =
          (run {
            scopes = at [
              "a"
              "g"
            ];
            defs = leaves // {
              a = cut [ "x" ] // inc [ "s" ];
              g = guard open (inc [ "s" ]);
              s = inc [ "x" ];
            };
          }).cutAt
            "h";
        with-the-cut-in-force =
          (run {
            scopes = at [ "a" ];
            defs = leaves // {
              a = cut [ "x" ] // inc [ "g" ];
              g = guard open (inc [
                "x"
                "y"
              ]);
            };
          }).cutAt
            "h";
        a-second-route-without =
          (run {
            scopes = at [
              "a"
              "b"
            ];
            defs = leaves // {
              a = cut [ "x" ] // inc [ "g" ];
              b = inc [ "g" ];
              g = guard open (inc [
                "x"
                "y"
              ]);
            };
          }).cutAt
            "h";
        the-guards-own-list =
          (run {
            scopes = at [ "g" ];
            defs = leaves // {
              g = guard open (cut [ "x" ] // inc [ "x" ]);
            };
          }).cutAt
            "h";
      };
      expected = {
        beside-a-cut = {
          decided.s = [ "x" ];
          pending = { };
        };
        with-the-cut-in-force = {
          decided = { };
          pending.g = [ "x" ];
        };
        a-second-route-without = nothing;
        the-guards-own-list = nothing;
      };
    };
    # A part is minted once and read once, and led on from under the cuts of every way to its holder.
    test-every-way-to-a-holder-is-kept = {
      expr =
        let
          read =
            r:
            let
              f = builtins.head r.relation.reaches.h.f;
            in
            {
              h = r.stopped "h";
              k = r.stopped "k";
              holders = builtins.length r.relation.reaches.h.f;
              parts = builtins.length r.relation.nestedAt.h.${f}.f;
            };
        in
        {
          at-once = read (twoWays "f");
          by-a-further-hop = read (twoWays "s");
          later = read (twoWays "e");
        };
      expected =
        let
          each = {
            h = { };
            k."f@ann" = [ "x" ];
            holders = 1;
            parts = 1;
          };
        in
        {
          at-once = each;
          by-a-further-hop = each;
          later = each;
        };
    };
    # `declined` and the reasons for a refusal are read off what was asked for: a target that is stopped
    # everywhere is in neither, and its condition is not evaluated.
    test-a-stopped-target-is-not-declined = {
      expr =
        let
          at' = r: h: {
            stopped = r.stopped h;
            declined = r.relation.declined.reaches.${h};
            undecided = r.relation.undecided.reaches.${h};
          };
          two = cutAndAsked off [
            "a"
            "b"
          ] { };
          one = cutAndAsked off [ "a" ] { };
        in
        {
          stopped-and-asked = at' two "h";
          stopped-everywhere = at' one "h";
          only-asked = at' one "k";
        };
      expected = {
        stopped-and-asked = {
          stopped.s = [ "g" ];
          declined = [ "g" ];
          undecided = { };
        };
        stopped-everywhere = {
          stopped.s = [ "g" ];
          declined = [ ];
          undecided = { };
        };
        only-asked = {
          stopped = { };
          declined = [ "g" ];
          undecided = { };
        };
      };
    };
    test-a-stopped-guard-is-never-asked = {
      expr =
        let
          # a guard that asks for a name nobody supplies reads every supplier, and this one throws
          loud.${src "loud"} = throw "asked";
          r = cutAndAsked open [ "a" ] loud;
          row = r.relation.byNode.h;
        in
        {
          stopped = r.stopped "h";
          behind = r.behind "h";
          declined = row.declined.reaches;
          undecided = row.undecided.reaches;
          the-control-asks = refuses r.relation.byNode.k.declined.reaches;
        };
      expected = {
        stopped.s = [ "g" ];
        behind = { };
        declined = [ ];
        undecided = { };
        the-control-asks = true;
      };
    };
    test-a-stopped-target-inside-an-instance = {
      expr =
        let
          r = run {
            scopes = at [ "f" ];
            fns.f =
              { host, ... }:
              cut [ "g" ]
              // inc [
                "g"
                "x"
                "e"
              ];
            defs = leaves // {
              g = guard off { };
              e = guard off { };
            };
          };
          f = builtins.head r.relation.reaches.h.f;
        in
        {
          stopped = r.stopped "h";
          declined = r.relation.declined.nestedAt.h.${f};
        };
      expected = {
        stopped."f@" = [ "g" ];
        declined = [ "e" ];
      };
    };
    # The ids and edges of a tree that cuts nothing are those of a tree with no such key.
    test-a-key-nobody-uses-moves-no-edge = {
      expr =
        let
          tree =
            keyed:
            run {
              inherit keyed;
              scopes = {
                h = [
                  "a"
                  "g"
                ];
                k = [ "a" ];
              };
              fns = {
                f =
                  { host, ... }:
                  inc [
                    "e"
                    "s"
                    ({ user, ... }: { description = user; })
                  ];
                e = { user, ... }: { description = user; };
              };
              defs = leaves // {
                a = inc [
                  "f"
                  "s"
                ];
                s = inc [
                  "e"
                  "x"
                ];
                g = guard off { };
              };
            };
          read = r: {
            inherit (r.relation)
              reaches
              nestedAt
              declined
              undecided
              instantiates
              ;
            vertices = builtins.mapAttrs (_: v: v.formals) r.relation.vertices;
            rows = builtins.mapAttrs (_: x: { inherit (x) reaches nestedAt declined; }) r.relation.byNode;
          };
        in
        {
          same = read (tree true) == read (tree false);
          counted = builtins.length (builtins.attrNames (tree false).relation.vertices);
          # five holders reached in one pass, each leading on to one with a part per user: the edges stand in
          # the order they were minted, whichever holder is read first
          in-order =
            let
              users = [
                "ann"
                "bob"
                "cat"
                "dan"
                "eve"
              ];
              crowd =
                keyed:
                let
                  r = run {
                    inherit keyed;
                    more = [
                      "cat"
                      "dan"
                      "eve"
                    ];
                    scopes = at [ "g" ];
                    fns = {
                      g = { user, ... }: { description = user; } // inc [ "f" ];
                      f = { host, ... }: inc [ ({ user, ... }: { description = user; }) ];
                    };
                    defs = leaves;
                  };
                  holder = builtins.head (
                    builtins.filter (
                      id: r.relation.instantiates.${id} == [ "f" ] && r.relation.vertices.${id} ? parts
                    ) (builtins.attrNames r.relation.vertices)
                  );
                in
                map (id: r.relation.vertices.${id}.entry.description) r.relation.nestedAt.h.${holder}.f;
            in
            {
              same = crowd true == crowd false;
              all = builtins.sort builtins.lessThan (crowd true) == users;
            };
        };
      expected = {
        same = true;
        counted = 6;
        in-order = {
          same = true;
          all = true;
        };
      };
    };
    test-one-scope-is-read-alone = {
      expr =
        let
          r = run {
            scopes = {
              h = [ "a" ];
              k = [ "t" ];
              l = [ "b" ];
            };
            fns.t = { host, ... }: throw "applied";
            defs = leaves // {
              a = cut [ "x" ] // inc [ "x" ];
              b = cut (throw "opened");
            };
          };
        in
        {
          h = r.stopped "h";
          k = refuses r.relation.cut.k;
          l = refuses r.relation.cut.l;
          # another scope's own list, and a declaration nobody asks for
          beside-a-peers-own-list =
            (run {
              scopes = {
                h = [ "a" ];
                k = [ "a" ];
              };
              defs = leaves // {
                a = inc [ "x" ];
              };
              cuts = {
                h = [ "x" ];
                k = throw "opened";
              };
            }).stopped
              "h";
          # a function nobody reaches, broken by an edit
          beside-a-broken-guard =
            (run {
              scopes = at [
                "a"
                "g"
              ];
              defs = [
                (
                  leaves
                  // {
                    a = inc [ "x" ];
                    g = guard on (inc [ "x" ]);
                  }
                )
                (tree: {
                  unreached = tree.g // {
                    body = throw "opened";
                  };
                })
              ];
            }).edges
              "h";
          beside-a-broken-declaration =
            (aspects.instancesFor { keySemantics.bad = throw "opened"; }
              {
                x = {
                  name = "x";
                  key = "x";
                  includes = [ ];
                };
              }
              {
                suppliers = { };
                containment = { };
                cuts = { };
              }
              {
                h = {
                  members = [ "x" ];
                  sources = { };
                };
              }
            ).reaches;
        };
      expected = {
        h.a = [ "x" ];
        k = true;
        l = true;
        beside-a-peers-own-list.a = [ "x" ];
        beside-a-broken-guard.g = 1;
        beside-a-broken-declaration.h = { };
      };
    };
    test-a-list-takes-what-an-include-takes = {
      expr =
        let
          r = run {
            scopes = at [ "a" ];
            defs = [
              (
                leaves
                // {
                  z.nested = { };
                  g = guard on { };
                }
              )
              {
                a =
                  inc [
                    "x"
                    "y"
                    "z/nested"
                    "g"
                  ]
                  // cut [
                    "x"
                    (aspects.keyRef { path = [ "y" ]; })
                    "z/nested"
                  ];
              }
            ];
          };
          byValue =
            ref:
            (aspects.instancesFor r.cnf
              ((mkSchemaEval (
                r.cnf
                // {
                  modules = [
                    (
                      { config, ... }:
                      {
                        config.aspects = leaves // {
                          g = guard on { };
                          a =
                            inc [
                              "x"
                              "g"
                            ]
                            // cut [ (ref config.aspects) ];
                        };
                      }
                    )
                  ];
                }
              )).config.aspects
              )
              {
                suppliers.${src "h"}.host = "h";
                containment = { };
                cuts = { };
              }
              {
                h = {
                  members = [ "a" ];
                  sources.host = src "h";
                };
              }
            ).cut.h.decided;
        in
        {
          by-key-and-reference = (r.stopped "h").a;
          by-value = byValue (tree: tree.x);
          a-guard-by-value = byValue (tree: tree.g);
        };
      expected = {
        by-key-and-reference = [
          "x"
          "y"
          "z/nested"
        ];
        by-value.a = [ "x" ];
        a-guard-by-value.a = [ "g" ];
      };
    };
    # Definitions that are functions of different things stand in instances of their own: no place ranks them.
    test-lists-no-place-can-rank-are-refused = {
      expr =
        let
          with' =
            mine:
            refuses
              (run {
                scopes = at [ "a" ];
                defs = [
                  (leaves // { a = guard (pred.has "host") (cut [ "x" ] // inc [ "x" ]); })
                  { a = guard (pred.has "user") (cut mine // inc [ "y" ]); }
                ];
              }).relation.cut.h.decided;
        in
        {
          forced = with' (mkForce [ ]);
          a-default = with' (mkDefault [ "y" ]);
          one-priority = with' [ "y" ];
        };
      expected = {
        forced = true;
        a-default = true;
        one-priority = false;
      };
    };
    test-the-category = {
      expr = {
        read = aspects.keyCategory { keySemantics.without.category = "cut"; } "without";
        with-an-option = refuses (
          aspects.keyCategory {
            keySemantics.without = {
              category = "cut";
              option = { };
            };
          } "without"
        );
        with-a-module = refuses (
          aspects.keyCategory {
            keySemantics.without = {
              category = "cut";
              module = { };
            };
          } "without"
        );
        unwritten =
          (run {
            scopes = at [ "x" ];
            defs = leaves;
          }).tree.x.without;
      };
      expected = {
        read = "cut";
        with-an-option = true;
        with-a-module = true;
        unwritten = [ ];
      };
    };
  };
}
