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
