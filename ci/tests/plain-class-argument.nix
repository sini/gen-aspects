# The class key in a plain aspect is lifted to a marked guard in its static includes.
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
    run
    atClass
    ;
  emits =
    {
      user,
      env,
      config,
      ...
    }:
    {
      marks = [ user ];
    };
  consumes =
    {
      user,
      env,
      config,
      ...
    }:
    {
      marks = [ "${user}-${env}" ];
    };
  settings = {
    nobody = { };
    one.ann = "A";
    both = {
      ann = "A";
      bob = "B";
    };
    host.h = "H";
  };
  program = fn: env: {
    fns.module = atClass fn;
    fns.sibling = { host, ... }: { classOne.marks = [ "s" ]; };
    definitions = nodes: [
      {
        part.includes = [
          nodes.module
          nodes.sibling
        ];
      }
    ];
    inherit env;
  };
  marks =
    options:
    builtins.mapAttrs (
      _: c:
      let
        ms = builtins.sort builtins.lessThan c.marks;
        r = builtins.tryEval (builtins.deepSeq ms ms);
      in
      if r.success then r.value else "refused"
    ) (run options).content;
  table = fn: builtins.mapAttrs (_: env: marks (program fn env)) settings;
  all = {
    h = [
      "ann"
      "bob"
      "s"
    ];
    ann = [
      "ann"
      "s"
    ];
    bob = [
      "bob"
      "s"
    ];
  };
  double = fn: {
    fns = {
      a = atClass fn;
      b = atClass (
        {
          user,
          env,
          config,
          ...
        }:
        {
          marks = [ "second-${user}" ];
        }
      );
    };
    definitions = nodes: [
      { part = nodes.a; }
      { part = nodes.b; }
    ];
    env = settings.one;
  };
in
{
  flake.tests.plain-class-argument = {
    test-empty-kind-fan =
      let
        runAt =
          nodeKinds: wrap: fn:
          marks {
            fns = {
              module = wrap (atClass fn);
              sibling = { host, ... }: { classOne.marks = [ "s" ]; };
            };
            inherit nodeKinds;
            extraNodes.empty = {
              key = "host";
              parent = "c";
            };
            members = [ "part" ];
            at = [
              "h"
              "empty"
            ];
            definitions = nodes: [
              {
                module = nodes.module;
                part.includes = [
                  "module"
                  nodes.sibling
                ];
              }
            ];
          };
        read = { user, config, ... }: { marks = [ user ]; };
        unread = { user, config, ... }: { marks = [ "k" ]; };
        list = [
          "cluster"
          "host"
          "user"
          "vm"
        ];
        attrs = builtins.listToAttrs (
          map (name: {
            inherit name;
            value = true;
          }) list
        );
        plain = x: x;
        nested = x: { host, ... }: { includes = [ x ]; };
        expected = h: {
          inherit h;
          empty = [ "s" ];
        };
      in
      {
        expr = [
          (runAt list plain read)
          (runAt attrs plain unread)
          (runAt attrs nested read)
          (runAt list nested unread)
        ];
        expected = [
          (expected [
            "ann"
            "bob"
            "s"
          ])
          (expected [
            "k"
            "k"
            "s"
          ])
          (expected [
            "ann"
            "bob"
            "s"
          ])
          (expected [
            "k"
            "k"
            "s"
          ])
        ];
      };
    test-open-world-class-arguments =
      let
        ask =
          env: wrap: fn:
          (marks {
            inherit env;
            fns.part = wrap (atClass fn);
            at = [ "empty" ];
            extraNodes.empty = {
              key = "host";
              parent = "c";
            };
            nodeKinds = null;
          }).empty;
        plain = x: x;
        nested = x: { host, ... }: { includes = [ x ]; };
        read = { env, config, ... }: { marks = [ env ]; };
        unread = { env, config, ... }: { marks = [ "k" ]; };
      in
      {
        expr = [
          (ask { } plain read)
          (ask { } nested unread)
          (ask { ann = "A"; } plain unread)
          (ask { ann = "A"; } nested read)
          (ask { empty = "E"; } nested read)
        ];
        expected = [
          "refused"
          [ "k" ]
          [ ]
          [ ]
          [ "E" ]
        ];
      };
    # One decision, read by both spellings under the three declarations (`forms`): each row is the answer of the
    # plain and of the function spelling, which `ask` holds equal. Under a list every name is a kind; `marked`
    # has `env` and `pet` as arguments; `open` declares nothing. Below `h` are users `ann` and `bob`, a `dot`
    # under `ann` and a `vm`, unless the row moves them; `cyd` is a user of another host, `none` a host with
    # nobody, `home` an entity of its own with nothing above it.
    test-one-decision-for-both-spellings =
      let
        forms = rec {
          list = [
            "cluster"
            "host"
            "user"
            "dot"
            "vm"
            "guest"
            "home"
            "env"
            "pet"
          ];
          marked = builtins.listToAttrs (
            map (name: {
              inherit name;
              value = name != "env" && name != "pet";
            }) list
          );
          open = null;
        };
        under = key: parent: { inherit key parent; };
        ask =
          {
            fn,
            at,
            env ? { },
            vm ? "h",
            dot ? "ann",
            extra ? { },
          }:
          builtins.mapAttrs (
            _: nodeKinds:
            let
              alone = at == "home";
              answer =
                wrap:
                (marks {
                  fns = {
                    module = wrap (atClass fn);
                    sibling =
                      if alone then
                        { home, ... }: { classOne.marks = [ "s" ]; }
                      else
                        { cluster, ... }: { classOne.marks = [ "s" ]; };
                  };
                  definitions = nodes: [
                    {
                      part.includes = [
                        nodes.module
                        nodes.sibling
                      ];
                    }
                  ];
                  inherit env nodeKinds;
                  at = [ at ];
                  extraNodes = {
                    dot = under "dot" dot;
                    vm = under "vm" vm;
                    none = under "host" "c";
                    other = under "host" "c";
                    cyd = under "user" "other";
                    home = under "home" null;
                  }
                  // extra;
                }).${at};
              plain = answer (x: x);
              function = answer (
                x: if alone then { home, ... }: { includes = [ x ]; } else { cluster, ... }: { includes = [ x ]; }
              );
            in
            if plain == function then plain else { inherit plain function; }
          ) forms;
        same = answer: {
          list = answer;
          marked = answer;
          open = answer;
        };
        refused = "refused";
        s = [ "s" ];
        ks = [
          "k"
          "s"
        ];
        kks = [
          "k"
          "k"
          "s"
        ];
        k = {
          marks = [ "k" ];
        };
      in
      {
        expr = {
          # an argument only one user declares: nothing under a list, a hole for both users else
          below = ask {
            fn =
              {
                user,
                env,
                config,
                ...
              }:
              k;
            at = "h";
            env.ann = "A";
          };
          below-read = ask {
            fn =
              {
                user,
                env,
                config,
                ...
              }:
              {
                marks = [ env ];
              };
            at = "h";
            env.ann = "A";
          };
          # an entity below a user beside it: for the `dot` alone
          depth = ask {
            fn =
              {
                user,
                dot,
                env,
                config,
                ...
              }:
              k;
            at = "h";
            env.ann = "A";
          };
          depth-read = ask {
            fn =
              {
                user,
                dot,
                env,
                config,
                ...
              }:
              {
                marks = [ env ];
              };
            at = "h";
            env.ann = "A";
          };
          # a kind nobody has there, beside an argument nobody supplies
          kind-and-argument = ask {
            fn =
              {
                user,
                env,
                config,
                ...
              }:
              k;
            at = "none";
          };
          kind-and-argument-read = ask {
            fn =
              {
                user,
                env,
                config,
                ...
              }:
              {
                marks = [ env ];
              };
            at = "none";
          };
          # `env` on a user the module does not fan out to, beside a name nobody supplies
          two-arguments = ask {
            fn =
              {
                env,
                pet,
                config,
                ...
              }:
              k;
            at = "h";
            env.ann = "A";
          };
          argument = ask {
            fn = { env, config, ... }: k;
            at = "none";
          };
          argument-read = ask {
            fn = { env, config, ... }: { marks = [ env ]; };
            at = "none";
          };
          argument-supplied = ask {
            fn = { env, config, ... }: { marks = [ env ]; };
            at = "none";
            env.none = "E";
          };
          siblings = ask {
            fn =
              {
                user,
                vm,
                config,
                ...
              }:
              k;
            at = "h";
          };
          # one name, an entity's key and a user's binding: the key makes it a kind, a mark overrides
          key-and-binding = ask {
            fn =
              {
                user,
                env,
                config,
                ...
              }:
              k;
            at = "h";
            env.ann = "A";
            extra.e1 = under "env" "h";
          };
          # products with no member
          siblings-on-two-hosts = ask {
            fn =
              {
                host,
                user,
                vm,
                config,
                ...
              }:
              k;
            at = "c";
            vm = "none";
          };
          siblings-and-a-kind-elsewhere = ask {
            fn =
              {
                user,
                vm,
                guest,
                config,
                ...
              }:
              k;
            at = "h";
            extra.g1 = under "guest" "none";
          };
          depths-with-the-dot-elsewhere = ask {
            fn =
              {
                user,
                dot,
                vm,
                config,
                ...
              }:
              k;
            at = "h";
            dot = "cyd";
          };
          kinds-of-two-users = ask {
            fn =
              {
                user,
                dot,
                pet,
                config,
                ...
              }:
              k;
            at = "h";
            extra.p1 = under "pet" "bob";
          };
          # and with one
          siblings-from-above = ask {
            fn =
              {
                host,
                user,
                vm,
                config,
                ...
              }:
              k;
            at = "c";
          };
          depths = ask {
            fn =
              {
                user,
                dot,
                vm,
                config,
                ...
              }:
              k;
            at = "h";
          };
          # a fan crosses only the levels a module names
          kind-past-a-level = ask {
            fn =
              {
                dot,
                vm,
                config,
                ...
              }:
              k;
            at = "h";
          };
          # a default is no demand: the reader's own tuple is taken, as where the argument is supplied
          default-kind = ask {
            fn =
              {
                user ? "nobody",
                env,
                config,
                ...
              }:
              {
                marks = [ user ];
              };
            at = "h";
            env.ann = "A";
          };
          # an entity with nothing above it
          alone = ask {
            fn =
              {
                home,
                env,
                config,
                ...
              }:
              k;
            at = "home";
          };
          alone-without-a-host = ask {
            fn =
              {
                host,
                env,
                config,
                ...
              }:
              k;
            at = "home";
          };
        };
        expected = {
          below = same kks // {
            list = s;
          };
          below-read = same refused // {
            list = s;
          };
          depth = same ks // {
            list = s;
          };
          depth-read = same refused // {
            list = s;
          };
          kind-and-argument = same s;
          kind-and-argument-read = same s;
          two-arguments = same s // {
            marked = ks;
          };
          argument = same ks // {
            list = s;
          };
          argument-read = same refused // {
            list = s;
          };
          argument-supplied = same [
            "E"
            "s"
          ];
          siblings = same refused;
          key-and-binding = same refused // {
            marked = kks;
          };
          siblings-on-two-hosts = same s;
          siblings-and-a-kind-elsewhere = same s;
          depths-with-the-dot-elsewhere = same s;
          kinds-of-two-users = same s // {
            marked = ks;
          };
          siblings-from-above = same refused;
          depths = same refused;
          kind-past-a-level = same s;
          default-kind =
            same [
              "nobody"
              "s"
            ]
            // {
              list = s;
            };
          alone = same ks // {
            list = s;
          };
          alone-without-a-host = same s;
        };
      };
    # A refusal waits for the class: the relation of a program whose class is refused, and whose body throws,
    # answers its edges and the names of an entry.
    test-an-unread-class-stays-cold = {
      expr =
        let
          r =
            (run {
              fns.part = atClass (
                {
                  user,
                  vm,
                  config,
                  ...
                }:
                throw "the body"
              );
              at = [ "h" ];
              extraNodes.vm = {
                key = "vm";
                parent = "h";
              };
              nodeKinds = null;
            }).relation;
        in
        map (id: r.vertices.${id}.entry ? classOne) r.reaches.h.part;
      expected = [ true ];
    };
    # A class module that is for nobody is DECLINED under the open world too, where its condition alone is
    # undecided (`env` is a name nobody supplies): a reader of a reach in neither list refuses it. One that is
    # delivered is an edge. `twice`: the aspect defined twice, each definition judged for itself.
    test-for-nobody-is-declined-in-the-open-world =
      let
        lists =
          fn: twice:
          let
            r =
              (run {
                fns = {
                  part = atClass fn;
                  again = atClass fn;
                };
                definitions =
                  nodes: [ { inherit (nodes) part; } ] ++ (if twice then [ { part = nodes.again; } ] else [ ]);
                at = [ "ann" ];
                env.bob = "B";
                nodeKinds = null;
              }).relation;
          in
          {
            declined = r.declined.reaches.ann;
            edges = builtins.attrNames r.reaches.ann;
          };
        forNobody =
          {
            env,
            pet,
            config,
            ...
          }:
          {
            marks = [ "k" ];
          };
        delivered =
          {
            user,
            pet,
            config,
            ...
          }:
          {
            marks = [ "k" ];
          };
        declined = {
          declined = [ "part" ];
          edges = [ ];
        };
        edge = {
          declined = [ ];
          edges = [ "part" ];
        };
      in
      {
        expr = [
          (lists forNobody false)
          (lists forNobody true)
          (lists delivered false)
          (lists delivered true)
        ];
        expected = [
          declined
          declined
          edge
          edge
        ];
      };
    test-unread = {
      expr = table emits;
      expected = {
        nobody = all;
        one = all;
        both = all;
        host = all;
      };
    };
    test-read = {
      expr = table consumes;
      expected = {
        nobody = {
          h = "refused";
          ann = "refused";
          bob = "refused";
        };
        one = {
          h = "refused";
          ann = [
            "ann-A"
            "s"
          ];
          bob = "refused";
        };
        both = {
          h = "refused";
          ann = [
            "ann-A"
            "s"
          ];
          bob = [
            "bob-B"
            "s"
          ];
        };
        host = {
          h = [
            "ann-H"
            "bob-H"
            "s"
          ];
          ann = [
            "ann-H"
            "s"
          ];
          bob = [
            "bob-H"
            "s"
          ];
        };
      };
    };
    test-only-the-option-that-reads-the-argument-refuses = {
      expr =
        let
          c =
            (run {
              fns.part = atClass (
                { env, config, ... }: {
                  marks = [ "ok" ];
                  other = [ env ];
                }
              );
            }).content.h;
        in
        {
          inherit (c) marks;
          reads = (builtins.tryEval (builtins.deepSeq c.other true)).success;
        };
      expected = {
        marks = [ "ok" ];
        reads = false;
      };
    };
    test-default = {
      expr =
        (marks (
          program (
            {
              env ? "default",
              config,
              ...
            }:
            {
              marks = [ env ];
            }
          ) settings.nobody
        )).h;
      expected = [
        "default"
        "s"
      ];
    };
    test-two-definitions-nobody = {
      expr = marks ((double consumes) // { env = settings.nobody; });
      expected = {
        h = "refused";
        ann = "refused";
        bob = "refused";
      };
    };
    test-module-arguments = {
      expr = map (more: (marks ((program consumes settings.one) // more)).h) [
        { modules = [ { _module.args.env = "M"; } ]; }
        {
          modules = [ { _module.args.env = "M"; } ];
          specialArgs.env = "S";
        }
      ];
      expected = [
        [
          "ann-M"
          "bob-M"
          "s"
        ]
        [
          "ann-S"
          "bob-S"
          "s"
        ]
      ];
    };
    test-two-definitions = {
      expr = marks (double emits);
      expected = {
        h = [
          "ann"
          "bob"
          "second-ann"
          "second-bob"
        ];
        ann = [
          "ann"
          "second-ann"
        ];
        bob = [
          "bob"
          "second-bob"
        ];
      };
    };
    test-two-definitions-read = {
      expr = (marks (double consumes)).h;
      expected = "refused";
    };
    test-two-roads = {
      expr = marks (
        (program emits settings.one)
        // {
          definitions = nodes: [
            {
              part.includes = [
                nodes.module
                nodes.sibling
              ];
              left.includes = [ "part" ];
              right.includes = [ "part" ];
            }
          ];
          members = [
            "left"
            "right"
          ];
        }
      );
      expected = all;
    };
  };
}
