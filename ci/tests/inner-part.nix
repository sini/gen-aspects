# An inner function that reads a coordinate its instance does not take is an instance of its own
# (den-hoag-m4ows, den-hoag-54cn9), read by the rule every part is read by: its entities from below, its
# arguments at the entity it was asked for (den-hoag-8g2rn). The door is `ci/fixtures/closure-door.nix`.
#
# cluster `c` ⊃ host `h` ⊃ users `ann`, `bob`; a guest `g` beside them. A cell lists the aspect `part` at
# some of them and reads, per asking node, what a delivery reads: the text of every instance reached and
# of the inline content it holds. A part the relation neither serves nor declares absent at a node reads
# "undecided", which a delivery refuses by name.
{
  aspects,
  genAlgebra,
  genIdentity,
  mkSchemaEval,
  ...
}:
let
  T = genAlgebra.term genIdentity.hashIdentity;
  doorOver = import ../fixtures/closure-door.nix { inherit aspects T; };
  src = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
  valueSrc = v: genIdentity.hashIdentity "argument" [ "name" ] (_: v);
  keyOf = {
    c = "cluster";
    h = "host";
    ann = "user";
    bob = "user";
    g = "guest";
  };
  parentOf = {
    c = null;
    h = "c";
    ann = "h";
    bob = "h";
    g = null;
  };
  chainOf = n: if n == null then [ ] else chainOf parentOf.${n} ++ [ n ];
  text = description: { inherit description; };
  with' = o: includes: o // { inherit includes; };

  relationOf =
    {
      # the functions, by aspect name
      fns,
      # the asking nodes, and what each lists
      at,
      members ? [ "part" ],
      env ? { },
      lookup ? { },
      # no declared coordinate set: whether a coordinate is absent is then undecided
      open ? false,
    }:
    let
      door = doorOver fns;
      cnf = {
        keySemantics.classOne.category = "class";
        inherit (door) ref;
      }
      // (
        if open then
          { }
        else
          {
            nodeKinds = {
              cluster = true;
              host = true;
              user = true;
              guest = true;
              env = false;
            };
          }
      );
      tree = (mkSchemaEval (cnf // { modules = [ { config.aspects = door.nodes; } ]; })).config.aspects;
      bindingsOf = n: if env ? ${n} then { env = valueSrc env.${n}; } else { };
      relation =
        aspects.instancesFor cnf tree
          {
            containment = builtins.mapAttrs (n: key: {
              inherit key;
              parent = parentOf.${n};
              identity = src n;
              marked = false;
              bindings = bindingsOf n;
            }) keyOf;
            suppliers = builtins.listToAttrs (
              map (n: {
                name = src n;
                value.${keyOf.${n}} = n;
              }) (builtins.attrNames keyOf)
              ++ map (v: {
                name = valueSrc v;
                value.env = v;
              }) (builtins.attrValues env)
            );
          }
          (
            builtins.listToAttrs (
              map (n: {
                name = n;
                value = {
                  inherit members;
                  sources = builtins.foldl' (acc: x: acc // { ${keyOf.${x}} = src x; } // bindingsOf x) { } (
                    chainOf n
                  );
                }
                // (if lookup ? ${n} then { lookup = builtins.mapAttrs (_: src) lookup.${n}; } else { });
              }) at
            )
          );
    in
    {
      inherit relation;
      sites = aspects.includeSitesOfInstance cnf tree relation;
    };
  received =
    program:
    let
      r = (relationOf program).relation;
      readAt =
        n:
        let
          instance =
            id:
            let
              edges = r.nestedAt.${n}.${id};
              own = builtins.head r.instantiates.${id};
              decided = edges ? ${own} || builtins.elem own r.declined.nestedAt.${n}.${id};
              content =
                e:
                if builtins.isString e then
                  [ ]
                else if (e.__guard or false) == true then
                  if e ? __part && decided then [ ] else [ "undecided" ]
                else
                  (if e.description or "" == "" then [ ] else [ e.description ])
                  ++ builtins.concatMap content (e.includes or [ ]);
            in
            content r.vertices.${id}.entry;
          reached = builtins.genericClosure {
            startSet = map (key: { inherit key; }) (builtins.concatLists (builtins.attrValues r.reaches.${n}));
            operator =
              x:
              map (key: { inherit key; }) (builtins.concatLists (builtins.attrValues r.nestedAt.${n}.${x.key}));
          };
        in
        builtins.sort builtins.lessThan (builtins.concatMap (x: instance x.key) reached);
    in
    builtins.listToAttrs (
      map (n: {
        name = n;
        value = readAt n;
      }) program.at
    );

  # what each node receives, or `refusal` where reading it throws
  servedOr =
    refusal: program:
    builtins.mapAttrs (
      _: v:
      let
        r = builtins.tryEval (builtins.deepSeq v v);
      in
      if r.success then r.value else refusal
    ) (received program);
  # a function written at a class key, as the door hands it on
  atClass = fn: {
    writtenAtClassKey = "classOne";
    inherit fn;
  };

  forUser = { user, ... }: text "for-${user}";
  userEnv = { user, env, ... }: text "${user}-${env}";
  userGuest = { user, guest, ... }: text "${user}-${guest}";
  onHost = includes: { part = { host, ... }: with' (text "on-${host}") includes; };
  onUser = includes: { part = { user, ... }: with' (text "on-${user}") includes; };
  both = {
    h = "H";
    ann = "A";
  };
in
{
  flake.tests.inner-part = {
    # RED (the part fired in place in the entry both users share): bob reads "for-ann".
    test-each-user-receives-its-own-part = {
      expr = received {
        fns = onHost [ forUser ];
        at = [
          "ann"
          "bob"
        ];
      };
      expected = {
        ann = [
          "for-ann"
          "on-h"
        ];
        bob = [
          "for-bob"
          "on-h"
        ];
      };
    };
    # The part inside plain inline content of the holder. RED: as above.
    test-a-part-in-inline-content-is-the-same-part = {
      expr = received {
        fns = onHost [ (with' (text "inline") [ forUser ]) ];
        at = [
          "ann"
          "bob"
        ];
      };
      expected = {
        ann = [
          "for-ann"
          "inline"
          "on-h"
        ];
        bob = [
          "for-bob"
          "inline"
          "on-h"
        ];
      };
    };
    # A host lists it for its users (den-hoag-54cn9). RED: `h` reads ann's part only.
    test-a-host-and-its-user-both-ask = {
      expr = received {
        fns = onHost [ forUser ];
        at = [
          "h"
          "ann"
        ];
      };
      expected = {
        h = [
          "for-ann"
          "for-bob"
          "on-h"
        ];
        ann = [
          "for-ann"
          "on-h"
        ];
      };
    };
    # A part that says nothing is served, and adds nothing. RED: `alone` reads "undecided"; with no
    # crossing to the entities below, `h` beside ann does too.
    test-an-empty-part-adds-nothing =
      let
        fns = onHost [ ({ user, ... }: { }) ];
      in
      {
        expr = {
          alone = received {
            inherit fns;
            at = [ "h" ];
          };
          beside = received {
            inherit fns;
            at = [
              "h"
              "ann"
            ];
          };
        };
        expected = {
          alone.h = [ "on-h" ];
          beside = {
            h = [ "on-h" ];
            ann = [ "on-h" ];
          };
        };
      };
    # A part crosses to the entities its own pattern names, as its named spelling does: a level its holder
    # took is not taken by it. RED: "undecided" in both; crossing by what the holder took, `apart` serves
    # both users.
    test-a-part-crosses-by-the-names-it-writes = {
      expr = {
        apart = received {
          fns = onHost [ forUser ];
          at = [ "c" ];
        };
        taken = received {
          fns = onHost [ ({ host, user, ... }: text "${host}-${user}") ];
          at = [ "c" ];
        };
      };
      expected = {
        apart.c = [ "on-h" ];
        taken.c = [
          "h-ann"
          "h-bob"
          "on-h"
        ];
      };
    };
    # Under a declared coordinate set a part nobody can supply gives nothing, and holds up no other.
    # RED: "undecided" at both nodes.
    test-a-part-nobody-supplies-gives-nothing = {
      expr = received {
        fns = onHost [
          ({ env, ... }: text "env-${env}")
          forUser
        ];
        at = [
          "h"
          "ann"
        ];
      };
      expected = {
        h = [
          "for-ann"
          "for-bob"
          "on-h"
        ];
        ann = [
          "for-ann"
          "on-h"
        ];
      };
    };
    # A function written at a class key is content of that class, so where nobody supplies its argument it is
    # refused, at that node alone; the same function written in `includes` gives nothing there
    # (den-hoag-m4ows). The door tells the two apart by its mark, and nothing else does. RED (the mark not
    # read): every "refused" of `module` is what `written` holds. RED (every part refused): the reverse.
    test-a-class-module-nobody-supplies-is-refused =
      let
        envText = { env, ... }: text "env-${env}";
        table =
          element:
          builtins.mapAttrs
            (
              _: holder:
              builtins.mapAttrs
                (
                  _: env:
                  servedOr "refused" {
                    fns = holder [ element ];
                    inherit env;
                    at = [
                      "h"
                      "ann"
                      "bob"
                    ];
                  }
                )
                {
                  nobody = { };
                  oneUser.ann = "A";
                  host.h = "H";
                }
            )
            {
              inherit onHost onUser;
            };
        served = {
          onHost = {
            h = [
              "env-H"
              "on-h"
            ];
            ann = [
              "env-H"
              "on-h"
            ];
            bob = [
              "env-H"
              "on-h"
            ];
          };
          onUser = {
            h = [
              "env-H"
              "env-H"
              "on-ann"
              "on-bob"
            ];
            ann = [
              "env-H"
              "on-ann"
            ];
            bob = [
              "env-H"
              "on-bob"
            ];
          };
        };
        onlyAnn = on: [
          "env-A"
          on
        ];
      in
      {
        expr = {
          module = table (atClass envText);
          written = table envText;
          # A reader may list the edges of all nodes to read one, so no edge throws. RED (the refusal in
          # `nestedAt`): "throws", and ann, who has her own, is refused with the others.
          edges =
            let
              edges =
                (relationOf {
                  fns = onHost [ (atClass envText) ];
                  env.ann = "A";
                  at = [
                    "h"
                    "ann"
                  ];
                }).relation.nestedAt;
            in
            if (builtins.tryEval (builtins.deepSeq edges null)).success then "read" else "throws";
        };
        expected = {
          edges = "read";
          module =
            let
              refused = {
                h = "refused";
                ann = "refused";
                bob = "refused";
              };
            in
            {
              onHost = {
                nobody = refused;
                oneUser = refused // {
                  ann = onlyAnn "on-h";
                };
                host = served.onHost;
              };
              onUser = {
                nobody = refused;
                oneUser = refused // {
                  ann = onlyAnn "on-ann";
                };
                host = served.onUser;
              };
            };
          written = {
            onHost = {
              nobody = {
                h = [ "on-h" ];
                ann = [ "on-h" ];
                bob = [ "on-h" ];
              };
              oneUser = {
                h = [ "on-h" ];
                ann = onlyAnn "on-h";
                bob = [ "on-h" ];
              };
              host = served.onHost;
            };
            onUser = {
              nobody = {
                h = [
                  "on-ann"
                  "on-bob"
                ];
                ann = [ "on-ann" ];
                bob = [ "on-bob" ];
              };
              oneUser = {
                h = [
                  "on-ann"
                  "on-bob"
                ];
                ann = onlyAnn "on-ann";
                bob = [ "on-bob" ];
              };
              host = served.onUser;
            };
          };
        };
      };
    # The same function with a default for the argument, inside inline content, in a part of a part, beside a
    # part that is served, and over an entity: an argument its users supply is supplied. RED (a default read
    # as a demand): `defaulted` is refused. RED (the mark read at the top of the list only): `inline` or
    # `deeper` reads "on-h". RED (the argument looked for at the asking node alone): `entity` is refused.
    test-a-class-module-by-place-and-pattern =
      let
        envText = { env, ... }: text "env-${env}";
        atHost =
          includes:
          (servedOr "refused" {
            fns = onHost includes;
            at = [ "h" ];
          }).h;
      in
      {
        expr = {
          defaulted = atHost [
            (atClass (
              {
                env ? "none",
                ...
              }:
              text "env-${env}"
            ))
          ];
          inline = atHost [ (with' (text "inline") [ (atClass envText) ]) ];
          deeper = atHost [ ({ user, ... }: with' (text "for-${user}") [ (atClass envText) ]) ];
          beside = atHost [
            (atClass envText)
            forUser
          ];
          entity = atHost [ (atClass forUser) ];
          # `c` reaches the holder by itself, where no user crosses, and by way of each user, where one is
          # held. RED (refused where any one way has no user): "refused".
          twoWays =
            (servedOr "refused" {
              fns = onHost [ (atClass forUser) ] // {
                route = { host, user, ... }: with' { } [ "part" ];
              };
              members = [
                "part"
                "route"
              ];
              at = [ "c" ];
            }).c;
          noEntity = atHost [ (atClass ({ guest, ... }: text "for-${guest}")) ];
        };
        expected = {
          defaulted = [
            "env-none"
            "on-h"
          ];
          inline = "refused";
          deeper = "refused";
          beside = "refused";
          entity = [
            "for-ann"
            "for-bob"
            "on-h"
          ];
          twoWays = [
            "for-ann"
            "for-bob"
            "on-h"
          ];
          noEntity = "refused";
        };
      };
    # The arguments are the asked entity's. RED (the part read at the tuple its holder was fired in, without
    # the rule of den-hoag-8g2rn): `inherited` reads "ann-A", and each of the others serves ann's A.
    test-a-part-reads-the-arguments-of-the-asked-entity = {
      expr = {
        inherited = received {
          fns = onHost [ userEnv ];
          env = both;
          at = [ "h" ];
        };
        onlyBelow = received {
          fns = onHost [ userEnv ];
          env.ann = "A";
          at = [ "h" ];
        };
        argument = received {
          fns = onUser [ ({ env, ... }: text "env-${env}") ];
          env.ann = "A";
          at = [ "h" ];
        };
        retaken = received {
          fns = onUser [ userEnv ];
          env.ann = "A";
          at = [ "h" ];
        };
        below = received {
          fns = onUser [ userEnv ];
          env = both;
          at = [ "ann" ];
        };
      };
      expected = {
        inherited.h = [
          "ann-H"
          "bob-H"
          "on-h"
        ];
        onlyBelow.h = [ "on-h" ];
        argument.h = [
          "on-ann"
          "on-bob"
        ];
        retaken.h = [
          "on-ann"
          "on-bob"
        ];
        below.ann = [
          "ann-A"
          "on-ann"
        ];
      };
    };
    # One user reached by two routes is one occurrence, read at the asked entity whichever comes first. RED
    # (an argument is read at the tuple of the first route): "env-A".
    test-one-user-by-two-routes-is-one-part = {
      expr = received {
        fns = {
          route = { user, ... }: with' { } [ "part" ];
          part = { user, ... }: with' { } [ ({ env, ... }: text "${user}-${env}") ];
        };
        env = both;
        members = [
          "route"
          "part"
        ];
        at = [ "h" ];
      };
      expected.h = [
        "ann-H"
        "bob-H"
      ];
    };
    # Below a part, what it includes by name is its own entities' only, and reads the asked entity's
    # arguments. RED (a part hands on nothing it took): `h` reads "low-bob" too.
    test-below-a-part-only-its-own-entities = {
      expr = received {
        fns =
          onHost [
            (
              { user, ... }:
              with' (text "for-${user}") (if user == "ann" then [ "low" ] else [ ])
            )
          ]
          // {
            low = { user, env, ... }: text "low-${user}-${env}";
          };
        env = both;
        at = [ "h" ];
      };
      expected.h = [
        "for-ann"
        "for-bob"
        "low-ann-H"
        "on-h"
      ];
    };
    # A coordinate every reader of the instance binds to one source is no difference between them: the part is
    # content of the shared entry, and no instance of its own. `apart` is the same part where the readers
    # differ: ann re-declares it, so her instance has two; bob's has one reader. RED (no such reading):
    # `alike.parts` is 2. RED (the nodes below the instance's entity not counted, or a node that lacks the
    # coordinate): `below` or `missing` serves the host ann's value.
    test-a-coordinate-all-readers-share-is-content =
      let
        envPart = { env, ... }: text "env-${env}";
        partsOf =
          program:
          builtins.length (
            builtins.filter (v: v.formals ? env) (builtins.attrValues (relationOf program).relation.vertices)
          );
        alike = {
          fns = onUser [ envPart ];
          env.h = "H";
          at = [
            "h"
            "ann"
          ];
        };
        apart = alike // {
          env = both;
        };
        below = apart // {
          fns = onHost [ envPart ];
        };
        # the host binds nothing: only ann's reading exists, and the host has none
        missing = below // {
          env.ann = "A";
        };
      in
      {
        expr = {
          alike = received alike // {
            parts = partsOf alike;
          };
          apart = received apart // {
            parts = partsOf apart;
          };
          below = received below;
          missing = received missing;
        };
        expected = {
          alike = {
            h = [
              "env-H"
              "env-H"
              "on-ann"
              "on-bob"
            ];
            ann = [
              "env-H"
              "on-ann"
            ];
            parts = 0;
          };
          apart = {
            h = [
              "env-H"
              "env-H"
              "on-ann"
              "on-bob"
            ];
            ann = [
              "env-A"
              "on-ann"
            ];
            parts = 2;
          };
          below = {
            h = [
              "env-H"
              "on-h"
            ];
            ann = [
              "env-A"
              "on-h"
            ];
          };
          missing = {
            h = [ "on-h" ];
            ann = [
              "env-A"
              "on-h"
            ];
          };
        };
      };
    # So an entry is a function of its id within one relation only (README, `instancesFor`): the host has H in
    # one relation and K in the other, over the same aspects, and one id holds each relation's own text.
    # RED (`same` false): the id holds what the entry was read with, and the README's sentence is out of date.
    test-one-id-in-two-relations-holds-two-contents =
      let
        read =
          h:
          let
            inherit
              (relationOf {
                fns = onUser [ ({ env, ... }: text "env-${env}") ];
                env = { inherit h; };
                at = [ "ann" ];
              })
              relation
              ;
            id = builtins.head relation.reaches.ann.part;
          in
          {
            inherit id;
            content = map (e: e.description) relation.vertices.${id}.entry.includes;
          };
        one = read "H";
        two = read "K";
      in
      {
        expr = {
          same = one.id == two.id;
          one = one.content;
          two = two.content;
        };
        expected = {
          same = true;
          one = [ "env-H" ];
          two = [ "env-K" ];
        };
      };
    # The same for an entity: one user asks alone, so its part is content, and what the part includes by name
    # still finds the user. With bob asking too it is an instance for each. RED (no such reading): `alone.parts`
    # is 1.
    test-one-reader-needs-no-instance-of-its-own =
      let
        read =
          at:
          let
            program = {
              fns = onHost [ ({ user, ... }: with' (text "for-${user}") [ "low" ]) ] // {
                low = { user, ... }: text "low-${user}";
              };
              inherit at;
            };
            inherit (relationOf program) relation;
          in
          received program
          // {
            parts = builtins.length (
              builtins.filter (
                id: relation.instantiates.${id} == [ "part" ] && relation.vertices.${id}.formals ? user
              ) (builtins.attrNames relation.vertices)
            );
          };
      in
      {
        expr = {
          alone = read [ "ann" ];
          both = read [
            "ann"
            "bob"
          ];
        };
        expected = {
          alone = {
            ann = [
              "for-ann"
              "low-ann"
              "on-h"
            ];
            parts = 0;
          };
          both = {
            ann = [
              "for-ann"
              "low-ann"
              "on-h"
            ];
            bob = [
              "for-bob"
              "low-bob"
              "on-h"
            ];
            parts = 2;
          };
        };
      };
    # With no declared coordinate set, "has `env`" is not decided where nobody binds it. One user that has it
    # does not decide it for the other. RED (a part with some mint is taken as decided): "ann-A".
    test-an-undecided-part-is-not-served-in-part = {
      expr = received {
        fns = onHost [ userEnv ];
        env.ann = "A";
        at = [ "h" ];
        open = true;
      };
      expected.h = [
        "on-h"
        "undecided"
      ];
    };
    # Undecided at one node says nothing of another. RED (the undecided holders read over all nodes): `ann`
    # reads "undecided".
    test-undecided-at-the-host-and-decided-at-the-user = {
      expr = received {
        fns = onHost [ ({ env, ... }: text "env-${env}") ];
        env.ann = "A";
        at = [
          "h"
          "ann"
          "bob"
        ];
        open = true;
      };
      expected = {
        h = [
          "on-h"
          "undecided"
        ];
        ann = [
          "env-A"
          "on-h"
        ];
        bob = [
          "on-h"
          "undecided"
        ];
      };
    };
    # What a node looks up is no level it was reached through: a part still crosses to every user beside
    # it, and reads it where it asks for it. RED: "undecided" in the first two.
    test-a-part-beside-a-looked-up-entity = {
      expr =
        let
          at' =
            fns:
            received {
              inherit fns;
              lookup.h.guest = "g";
              at = [ "h" ];
            };
        in
        {
          taken = at' (onHost [ userGuest ]);
          around = at' { part = { guest, ... }: with' (text "on-${guest}") [ forUser ]; };
          alone = at' (onHost [ ({ guest, ... }: text "is-${guest}") ]);
        };
      expected = {
        taken.h = [
          "ann-g"
          "bob-g"
          "on-h"
        ];
        around.h = [
          "for-ann"
          "for-bob"
          "on-g"
        ];
        alone.h = [
          "is-g"
          "on-h"
        ];
      };
    };
    # A node that looks an entity up reads its instance too, so it counts among the readers of it: `h` looks
    # up the guest and has a value of its own. RED (a looked-up entity not counted): the two are taken to
    # read alike, and one of them is served the other's value.
    test-a-node-that-looks-an-entity-up-is-a-reader-of-it = {
      expr = received {
        fns.part = { guest, ... }: with' (text "on-${guest}") [ ({ env, ... }: text "env-${env}") ];
        env = {
          h = "H";
          g = "G";
        };
        lookup.h.guest = "g";
        at = [
          "h"
          "g"
        ];
      };
      expected = {
        h = [
          "env-H"
          "on-g"
        ];
        g = [
          "env-G"
          "on-g"
        ];
      };
    };
    # One edge lists all the parts of an instance, wherever they are written, so its other places carry none
    # and the content beside them keeps its own. RED (an edge for each part, or for each list): `edges` is 4
    # or 3, and a delivery reads every part as often.
    test-the-parts-of-an-instance-share-one-edge = {
      expr =
        let
          r = relationOf {
            fns = onHost [
              (with' (text "inline") [
                forUser
                ({ user, ... }: text "two-${user}")
              ])
              (text "beside")
              ({ user, ... }: text "three-${user}")
              (with' { } [ ({ user, ... }: text "four-${user}") ])
            ];
            at = [
              "ann"
              "bob"
            ];
          };
          id = builtins.head r.relation.reaches.ann.part;
          every = builtins.concatMap (s: [ s ] ++ every' s) (r.sites id);
          every' = s: builtins.concatMap (x: [ x ] ++ every' x) (s.sites or [ ]);
        in
        {
          places = builtins.length every;
          edges = builtins.length (builtins.filter (s: s.kind == "local") every);
          empty = builtins.length (builtins.filter (s: s.kind == "content" && !(s ? target)) every);
          parts = builtins.length (r.relation.nestedAt.ann.${id}.part or [ ]);
        };
      expected = {
        places = 7;
        edges = 1;
        empty = 3;
        parts = 4;
      };
    };
  };
}
