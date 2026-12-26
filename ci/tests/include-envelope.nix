{ aspects, genMerge, ... }:
let
  vocabulary = {
    activate = { };
    conditional = { };
  };
  cnf.elementSemantics = vocabulary;
  make = aspects.includeElement vocabulary;
  policy = make "activate" (throw "payload forced");
  conditional = make "conditional" {
    request = { };
    guard = { };
  };
  tree =
    (genMerge.evalModuleTree { } [
      { options.aspects = (aspects.mkAspectSchema cnf).mkAspectOption { }; }
      { config.aspects.a.includes = [ policy ]; }
    ]).config.aspects;
  facts = aspects.projectionFacts cnf tree;
  id = facts.nodeIdOf.${aspects.pathKey [ "a" ]};
  applied =
    config: includes:
    aspects.includeSitesOfInstance config tree {
      vertices = {
        active.entry = { inherit includes; };
        unrelated.entry = throw "unrelated receiver";
      };
    } "active";
  read = config: e: (builtins.head (applied config [ e ])).kind;
  refuses = e: !(builtins.tryEval e).success;
  site = {
    kind = "element";
    tag = "activate";
    pos = [ 0 ];
  };
in
{
  flake.tests.include-envelope = {
    test-typed-site-has-no-edge = {
      expr = [
        facts.includeSitesOf.${id}
        facts.includesOf.${id}
      ];
      expected = [
        [ site ]
        [ ]
      ];
    };
    test-applied-positions = {
      expr =
        builtins.elemAt
          (builtins.head (
            applied cnf [
              {
                includes = [
                  { }
                  policy
                ];
              }
              (throw "sibling")
            ]
          )).sites
          1;
      expected = site // {
        pos = [
          0
          1
        ];
      };
    };
    test-unmarked-content = {
      expr = map (read cnf) [
        {
          request = { };
          guard = { };
        }
        {
          fn = _: null;
          name = "ordinary";
        }
        { __includeElementX = true; }
        { __isPolicy = true; }
      ];
      expected = builtins.genList (_: "content") 4;
    };
    test-unsupported-or-malformed = {
      expr = map refuses [
        (make "typo" { })
        (read { } conditional)
        (read { elementSemantics.activate = throw "bad lookup"; } policy)
        (read cnf { __includeElement = throw "bad envelope"; })
        (read cnf { __includeElement = 1; })
        (read cnf { __includeElement = { }; })
        (read cnf { __includeElement.unknown = { }; })
        (read cnf { __includeElement = vocabulary; })
        (read cnf (policy // { __guard = true; }))
        (read cnf (policy // { __keyRef = true; }))
        (read cnf (policy // { id = "reserved"; }))
      ];
      expected = builtins.genList (_: true) 11;
    };
  };
}
