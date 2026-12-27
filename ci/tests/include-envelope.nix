{ aspects, genMerge, ... }:
let
  vocabulary = {
    activate = { };
    conditional = { };
  };
  cnf.elementSemantics = vocabulary;
  make = aspects.mkIncludeElement cnf;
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
  twin =
    name: carried:
    let
      config = {
        keySemantics.nixos.category = "class";
        elementSemantics.nixos = { };
      };
      value.${name}.nixos.data = [ "R" ];
      registry =
        (genMerge.evalModuleTree { } [
          { options.schema = (aspects.mkAspectSchema config).schemaOption; }
          ((aspects.mkAspectSchema config).mkAspectModule { })
          { aspects.p = value; }
          ({ config, ... }: { aspects.q.includes = [ (if carried then config.aspects.p else value) ]; })
        ]).config.aspects;
      f = aspects.graphFacts config registry;
    in
    [
      (builtins.head f.includeSitesOf.q).kind
      (
        (builtins.head registry.q.includes).${name}.key
        == (builtins.head registry.q.includes).key + "/" + name
      )
    ];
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
        facts.unresolvedIncludesOf.${id}
      ];
      expected = [
        [ site ]
        [ ]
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
    test-marker-child = {
      expr =
        map
          (name: [
            (twin name false)
            (twin name true)
          ])
          [
            "normal"
            "__includeElement"
          ];
      expected = builtins.genList (_: [
        [
          "content"
          true
        ]
        [
          "local"
          true
        ]
      ]) 2;
    };
    test-selected-only = {
      expr =
        (aspects.mkIncludeElement {
          elementSemantics = vocabulary // {
            poison = throw "unread tag";
          };
        } "activate" (throw "payload")).tag;
      expected = "activate";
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
        { __includeElement = false; }
        { __includeElement = 1; }
        { __includeElement = { }; }
        { __includeElement = "yes"; }
        { __includeElement = null; }
        { __includeElement.nixos = throw "ordinary branch"; }
      ];
      expected = builtins.genList (_: "content") 10;
    };
    test-unsupported-or-malformed = {
      expr = map refuses [
        (make "typo" { })
        (read { } conditional)
        (read { elementSemantics.activate = throw "bad lookup"; } policy)
        (read cnf { __includeElement = true; })
        (read cnf {
          __includeElement = true;
          tag = "activate";
        })
        (read cnf (policy // { tag = throw "bad tag"; }))
        (read cnf (policy // { tag = "missing"; }))
        (make 1 null)
        (aspects.mkIncludeElement { notAnOption = true; } "activate" null)
        (read cnf (policy // { __guard = true; }))
        (read cnf (policy // { __keyRef = true; }))
        (read cnf (policy // { id = "reserved"; }))
      ];
      expected = builtins.genList (_: true) 12;
    };
  };
}
