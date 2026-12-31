# A function written at a class key, inside an instance, that names an argument nothing supplies
# (den-hoag-m4ows). It is content of its class, so it is delivered, and the argument is a refusal by name:
# a module that does not read it is served, one that does is refused where it reads it. The same function
# written in `includes` is a part that gives nothing there (`inner-part.nix`). The refusal's text is pinned in
# `ci/tests-error.nix`; the programs run over `ci/fixtures/class-content.nix`.
{
  aspects,
  genAlgebra,
  genIdentity,
  genMerge,
  mkSchemaEval,
  ...
}:
let
  inherit
    (import ../fixtures/class-content.nix {
      inherit
        aspects
        genAlgebra
        genIdentity
        genMerge
        mkSchemaEval
        ;
    })
    atClass
    run
    ;
  attempt =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "refused";
  marksOf =
    program:
    builtins.mapAttrs (_: c: attempt (builtins.sort builtins.lessThan c.marks)) (run program).content;
  mark = s: { classOne.marks = [ s ]; };
  onHost = includes: { part = { host, ... }: mark "s" // { inherit includes; }; };
  onUser = includes: { part = { user, ... }: mark "s" // { inherit includes; }; };
  unread = atClass ({ env, config, ... }: { marks = [ "k" ]; });
  read = atClass ({ env, config, ... }: { marks = [ "env-${env}" ]; });
  defaulted = atClass (
    {
      env ? "none",
      config,
      ...
    }:
    {
      marks = [ "env-${env}" ];
    }
  );
  written = { env, ... }: mark "env-${env}";
  settings = {
    nobody = { };
    oneUser.ann = "A";
    host.h = "H";
  };
  everywhere = v: {
    h = v;
    ann = v;
    bob = v;
  };
in
{
  flake.tests.class-module-argument = {
    test-placed-class-with-an-unsupplied-argument-keeps-its-copies =
      let
        readAt =
          inline: fn:
          let
            r =
              (run {
                fns.x = atClass fn;
                at = [ "h" ];
                members = [ "a" ];
                definitions = nodes: [
                  (
                    {
                      a.includes = [ (if inline then { includes = [ nodes.x ]; } else "via") ];
                    }
                    // (if inline then { } else { via.includes = [ nodes.x ]; })
                  )
                ];
              }).relation;
            row = r.byNode.h;
          in
          [
            (builtins.length (builtins.attrNames row.vertices))
            (row.reaches == r.reaches.h && row.instantiates == r.instantiates)
          ];
        one = { env, ... }: { marks = [ env ]; };
      in
      {
        expr = [
          (readAt false one)
          (readAt true one)
          (readAt true (
            { user, env, ... }: {
              marks = [
                user
                env
              ];
            }
          ))
        ];
        expected = [
          [
            1
            true
          ]
          [
            1
            true
          ]
          [
            2
            true
          ]
        ];
      };
    # RED (refused where it is named): `unread` is "refused" at `h` and `bob`. RED (left out): `unread` holds
    # "s" alone and `read` serves it. RED (ann's value read at the host): `read.oneUser` holds "env-A" at `h`.
    test-an-absent-argument-is-refused-where-it-is-read =
      let
        table =
          element:
          builtins.mapAttrs (
            _: env:
            marksOf {
              fns = onHost [ element ];
              inherit env;
            }
          ) settings;
      in
      {
        expr = builtins.mapAttrs (_: table) {
          inherit
            unread
            read
            defaulted
            written
            ;
        };
        expected =
          let
            served = everywhere [
              "env-H"
              "s"
            ];
            ann = [
              "env-A"
              "s"
            ];
          in
          {
            unread = builtins.mapAttrs (
              _: _:
              everywhere [
                "k"
                "s"
              ]
            ) settings;
            read = {
              nobody = everywhere "refused";
              oneUser = everywhere "refused" // {
                inherit ann;
              };
              host = served;
            };
            defaulted = rec {
              nobody = everywhere [
                "env-none"
                "s"
              ];
              oneUser = nobody // {
                inherit ann;
              };
              host = served;
            };
            written = rec {
              nobody = everywhere [ "s" ];
              oneUser = nobody // {
                inherit ann;
              };
              host = served;
            };
          };
      };
    # Two ways lead to one holder: the scope's own, where the module lacks both its arguments, and one through
    # a function of the rack and the user, where it lacks one. The way that lacks the fewest serves it alone;
    # RED (every way serves it): two copies, one of which refuses a user that is there.
    test-the-way-that-lacks-the-fewest-arguments-serves-a-module =
      let
        T = genAlgebra.term genIdentity.hashIdentity;
        door = import ../fixtures/closure-door.nix { inherit aspects T; } {
          holder =
            { host, ... }:
            {
              includes = [
                {
                  writtenAtClassKey = "classOne";
                  fn = { user, nobody, ... }: { marks = [ user ]; };
                }
              ];
            };
          inner = { rack, user, ... }: { includes = [ "holder" ]; };
        };
        cnf = {
          inherit (door) ref;
          keySemantics.classOne.category = "class";
          nodeKinds = {
            host = true;
            rack = true;
            user = false;
            nobody = false;
          };
        };
        src = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
        entity = parent: key: n: {
          inherit parent key;
          identity = src n;
          marked = false;
          bindings = { };
        };
        copiesAt =
          members:
          let
            r =
              aspects.instancesFor cnf
                (mkSchemaEval (cnf // { modules = [ { config.aspects = door.nodes; } ]; })).config.aspects
                {
                  suppliers = {
                    ${src "h"}.host = "h";
                    ${src "r"}.rack = "r";
                    ${src "ann"}.user = "ann";
                  };
                  containment = {
                    h = entity null "host" "h";
                    r = entity "h" "rack" "r";
                    ann = entity "r" "user" "ann";
                  };
                  cuts = { };
                }
                {
                  h = {
                    inherit members;
                    sources.host = src "h";
                  };
                };
            holders = builtins.filter (id: r.instantiates.${id} == [ "holder" ]) (
              builtins.attrNames r.nestedAt.h
            );
            parts = builtins.concatMap (id: r.nestedAt.h.${id}.holder or [ ]) holders;
          in
          map (id: builtins.attrNames r.vertices.${id}.formals) parts;
        short = map (builtins.filter (k: k == "user"));
      in
      {
        expr = {
          both-ways = copiesAt [
            "holder"
            "inner"
          ];
          the-scopes-own = builtins.length (copiesAt [ "holder" ]);
          known = short (copiesAt [ "inner" ]);
        };
        expected = {
          both-ways = [
            [
              "host"
              "nobody"
              "user"
            ]
          ];
          the-scopes-own = 1;
          known = [ [ "user" ] ];
        };
      };
    # One option reads the argument and the other does not: only the first is refused.
    test-only-the-option-that-reads-it-is-refused = {
      expr =
        let
          c =
            (run {
              fns = onHost [
                (atClass (
                  { env, config, ... }:
                  {
                    marks = [ "k" ];
                    other = [ env ];
                  }
                ))
              ];
              at = [ "h" ];
            }).content.h;
        in
        {
          marks = attempt (builtins.sort builtins.lessThan c.marks);
          other = attempt c.other;
        };
      expected = {
        marks = [
          "k"
          "s"
        ];
        other = "refused";
      };
    };
    # What the class's own module system supplies wins over the refusal, and what a node supplies wins over
    # both. RED (the refusal bound whatever the module system has): the first three are "refused".
    test-an-argument-of-the-module-system-wins-over-the-refusal =
      let
        at =
          x:
          (marksOf (
            {
              fns = onHost [ read ];
              at = [ "h" ];
            }
            // x
          )).h;
        specialArgs.env = "special";
        modules = [ { config._module.args.env = "module"; } ];
      in
      {
        expr = {
          special = at { inherit specialArgs; };
          module = at { inherit modules; };
          both = at { inherit specialArgs modules; };
          node = at {
            inherit specialArgs modules;
            env.h = "H";
          };
        };
        expected = {
          special = [
            "env-special"
            "s"
          ];
          module = [
            "env-module"
            "s"
          ];
          both = [
            "env-special"
            "s"
          ];
          node = [
            "env-H"
            "s"
          ];
        };
      };
    # In inline content, in a part of a part, beside a part that is served, over an entity below, and over one
    # that nothing holds: one copy for each instance that would hold it were the argument supplied. RED (the
    # other parts of the instance refused with it): `beside` lacks the users.
    test-a-class-module-by-place =
      let
        atHost =
          fns:
          (marksOf {
            inherit fns;
            at = [ "h" ];
          }).h;
      in
      {
        expr = {
          inline = atHost (onHost [ (mark "inline" // { includes = [ unread ]; }) ]);
          deeper = atHost (onHost [ ({ user, ... }: mark "for-${user}" // { includes = [ unread ]; }) ]);
          perUser = atHost (onUser [ unread ]);
          beside = atHost (onHost [
            unread
            ({ user, ... }: mark "for-${user}")
          ]);
          entity = atHost (onHost [ (atClass ({ user, config, ... }: { marks = [ "for-${user}" ]; })) ]);
          entityAndArgument = atHost (onHost [
            (atClass (
              {
                user,
                env,
                config,
                ...
              }:
              {
                marks = [ "for-${user}" ];
              }
            ))
          ]);
          noEntity = atHost (onHost [ (atClass ({ guest, config, ... }: { marks = [ "k" ]; })) ]);
        };
        expected = {
          inline = [
            "inline"
            "k"
            "s"
          ];
          deeper = [
            "for-ann"
            "for-bob"
            "k"
            "k"
            "s"
          ];
          perUser = [
            "k"
            "k"
            "s"
            "s"
          ];
          beside = [
            "for-ann"
            "for-bob"
            "k"
            "s"
          ];
          entity = [
            "for-ann"
            "for-bob"
            "s"
          ];
          entityAndArgument = [
            "for-ann"
            "for-bob"
            "s"
          ];
          noEntity = [ "s" ];
        };
      };
    # Two ways to one instance. In the first two each node reaches the holder by itself and by way of the users
    # below it, or of the user it is. In the last two `c` reaches it by itself, where no user crosses, and by
    # way of each host and user. The way that serves the module leaves nothing for the other, and of two that
    # do not, the one lacking the fewer arguments is taken. RED (each way asked alone): `served` is "refused".
    # RED (every way taken): `lackingLess` is.
    test-one-way-to-an-instance-is-enough =
      let
        program = element: {
          fns = onHost [ element ] // {
            route = { host, user, ... }: { includes = [ "part" ]; };
          };
          members = [
            "part"
            "route"
          ];
        };
        users = [
          "for-ann"
          "for-bob"
          "s"
        ];
      in
      {
        expr = {
          unread = marksOf (program unread);
          read = marksOf (program read // { env.ann = "A"; });
          served = marksOf (
            program (atClass ({ user, config, ... }: { marks = [ "for-${user}" ]; })) // { at = [ "c" ]; }
          );
          lackingLess = marksOf (
            program (
              atClass (
                {
                  user,
                  env,
                  config,
                  ...
                }:
                {
                  marks = [ "for-${user}" ];
                }
              )
            )
            // {
              at = [ "c" ];
            }
          );
        };
        expected = {
          unread = everywhere [
            "k"
            "s"
          ];
          read = everywhere "refused" // {
            ann = [
              "env-A"
              "s"
            ];
          };
          served.c = users;
          lackingLess.c = users;
        };
      };
    # A module that takes the user too runs for each user, as asked at the host: ann's value is not the host's.
    # RED (a value set below the asker is seen): `h` is "env-A" for her.
    test-a-value-below-the-asker-stays-there = {
      expr =
        builtins.mapAttrs
          (_: c: {
            marks = attempt (builtins.sort builtins.lessThan c.marks);
            other = attempt c.other;
          })
          (run {
            fns = onHost [
              (atClass (
                {
                  user,
                  env,
                  config,
                  ...
                }:
                {
                  marks = [ "for-${user}" ];
                  other = [ "env-${env}" ];
                }
              ))
            ];
            env.ann = "A";
          }).content;
      expected = {
        h = {
          marks = [
            "for-ann"
            "for-bob"
            "s"
          ];
          other = "refused";
        };
        ann = {
          marks = [
            "for-ann"
            "s"
          ];
          other = [ "env-A" ];
        };
        bob = {
          marks = [
            "for-bob"
            "s"
          ];
          other = "refused";
        };
      };
    };
    # Two instances that differ share no id: the argument absent against supplied, absent at the host against
    # at a user, two absent arguments, and one absent argument of two functions. RED (one identity for every
    # absent argument): `nodes` is 1. RED (minted over the node alone): `names` is 1.
    test-an-absent-argument-has-an-identity-of-its-own =
      let
        count =
          xs:
          builtins.length (
            builtins.attrNames (
              builtins.listToAttrs (
                map (name: {
                  inherit name;
                  value = null;
                }) xs
              )
            )
          );
        both = {
          fns = onHost [
            (atClass (
              {
                env,
                guest,
                config,
                ...
              }:
              {
                marks = [ "k" ];
              }
            ))
          ];
          nodeKinds = {
            cluster = true;
            host = true;
            user = true;
            guest = false;
            env = false;
          };
          at = [ "h" ];
        };
        idsOf = program: builtins.concatLists (builtins.attrValues ((run program).taking "env"));
        two = {
          fns = onHost [
            read
            read
          ];
          at = [ "h" ];
        };
      in
      {
        expr = {
          supplied = count (idsOf {
            fns = onHost [ read ];
            env.ann = "A";
            at = [
              "ann"
              "bob"
            ];
          });
          nodes = count (idsOf {
            fns = onHost [ read ];
          });
          names =
            let
              r = run both;
              sources =
                id:
                let
                  v = r.relation.vertices.${id};
                in
                [
                  v.formals.env
                  v.formals.guest
                ];
            in
            count (builtins.concatMap sources (r.taking "env").h);
          positions = {
            ids = count (idsOf two);
            sources = count (map (id: (run two).relation.vertices.${id}.formals.env) (idsOf two));
          };
        };
        expected = {
          supplied = 2;
          nodes = 3;
          names = 2;
          positions = {
            ids = 2;
            sources = 2;
          };
        };
      };
  };
}
