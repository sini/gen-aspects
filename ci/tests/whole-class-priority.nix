# A PRIORITY ON A WHOLE CLASS ENDS AT ITS ASPECT, also where a function or a guard wrote it. What says no priority is
# left to the terminal as it is written.
#
# The host is read on both terminals, gen-merge `evalModuleTree` and nixpkgs `evalModules`. A `mkMerge` left as it is
# written is read on gen-merge alone: nixpkgs takes no property for a module.
{
  lib,
  aspects,
  genMerge,
  genIdentity,
  mkSchemaEval,
  ...
}:
let
  M = genMerge;
  on = body: aspects.guard (aspects.pred.has "host") body;
  cnf.keySemantics = {
    classOne.category = "class";
    classTwo.category = "class";
  };
  valueOf =
    body:
    (aspects.instanceOf cnf { }
      {
        aspect = aspects.aspectId [ "probe" ] { name = "x"; };
        context.host = "h1";
        sources.host = genIdentity.hashIdentity "entity" [ "name" ] (_: "h1");
      }
      (mkSchemaEval { modules = [ { config.aspects.x = on { classOne = body; }; } ]; }).config.aspects.x
    ).entry.classOne;
  options = E: T: {
    l = E {
      type = T.listOf T.str;
      default = [ ];
    };
    v = E {
      type = T.str;
      default = "-";
    };
    on = E {
      type = T.bool;
      default = false;
    };
  };
  relationHosts = {
    gm = ms: (M.evalModuleTree { } ([ { options = options M.mkOption M.types; } ] ++ ms)).config;
    np =
      ms: (lib.evalModules { modules = [ { options = options lib.mkOption lib.types; } ] ++ ms; }).config;
  };
  # A host with the class value of one aspect and another aspect's mark. `body` may ask what the host came to.
  hosts = {
    gm =
      body:
      let
        r =
          (M.evalModuleTree { } [
            { options = options M.mkOption M.types; }
            { l = [ "y" ]; }
            (valueOf (body r))
          ]).config;
      in
      r;
    np =
      body:
      let
        r =
          (lib.evalModules {
            modules = [
              { options = options lib.mkOption lib.types; }
              { l = [ "y" ]; }
              (valueOf (body r))
            ];
          }).config;
      in
      r;
  };
  readOn =
    term: read: body:
    let
      v = read (hosts.${term} body);
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "REFUSED";
  both = read: body: lib.mapAttrs (term: _: readOn term read body) hosts;
  same = v: {
    gm = v;
    np = v;
  };
  list = c: builtins.sort builtins.lessThan c.l;
  # One function of the user that forces the class, and an ordinary one, at a host with two users.
  src = k: n: genIdentity.hashIdentity "entity" [ "name" ] (_: "${k}-${n}");
  entity = parent: key: n: {
    inherit parent key;
    identity = src key n;
    marked = false;
    bindings = { };
  };
  users = [
    "ann"
    "bob"
  ];
  fanned =
    aspects.instancesFor cnf
      (mkSchemaEval {
        modules = [
          {
            config.aspects = lib.genAttrs [ "x" "y" ] (
              n:
              aspects.guard (aspects.pred.has "user") {
                classOne = (if n == "x" then M.mkForce else (v: v)) { l = [ n ]; };
              }
            );
          }
        ];
      }).config.aspects
      {
        suppliers = {
          ${src "host" "h1"}.host = "h1";
        }
        // lib.listToAttrs (map (u: lib.nameValuePair (src "user" u) { user = u; }) users);
        containment = {
          h1 = entity null "host" "h1";
        }
        // lib.genAttrs users (entity "h1" "user");
        cuts = { };
      }
      {
        h1 = {
          members = [
            "x"
            "y"
          ];
          sources.host = src "host" "h1";
        };
      };
  # an aspect's two instances there, in its users' order
  idsOf = n: fanned.reaches.h1.${n};
  entryOf = id: fanned.vertices.${id}.entry;
  contentOf = id: (aspects.classContentsOf false { classOne = null; } (entryOf id)).classOne;
in
{
  # A `mkMerge` in which nothing ranks has its conditions read by the host, which may ask them of itself.
  # RED the merge folded at the mint: infinite recursion.
  flake.tests.whole-class-priority.test-a-merge-without-a-priority-may-ask-the-host = {
    expr = readOn "gm" (c: { inherit (c) v on; }) (
      c:
      M.mkMerge [
        { on = true; }
        (M.mkIf c.on { v = "seen"; })
      ]
    );
    expected = {
      v = "seen";
      on = true;
    };
  };

  # A condition that refuses stops the option it stands on and no other.
  # RED the merge folded at the mint: REFUSED.
  flake.tests.whole-class-priority.test-a-condition-nobody-asked-for-stays-unread = {
    expr = readOn "gm" list (
      _:
      M.mkMerge [
        { l = [ "x" ]; }
        (M.mkIf (throw "condition") { v = "z"; })
      ]
    );
    expected = [
      "x"
      "y"
    ];
  };

  # Where a piece ranks, at any depth of the merge, the pieces are ranked here and the other aspect keeps its mark.
  # RED the merge left to the host: the forced rows lose `y`. RED the pieces folded as they are written: `below`
  # and `belowOrder` lose it.
  flake.tests.whole-class-priority.test-a-merge-with-a-priority-ranks-its-pieces-and-ends = {
    expr = lib.mapAttrs (_: body: both list (_: body)) {
      forced = M.mkMerge [
        (M.mkForce { l = [ "a" ]; })
        { l = [ "b" ]; }
      ];
      underACondition = M.mkMerge [
        (M.mkIf true (M.mkForce { l = [ "a" ]; }))
        { l = [ "b" ]; }
      ];
      nested = M.mkMerge [
        (M.mkMerge [ (M.mkDefault { l = [ "a" ]; }) ])
        { l = [ "b" ]; }
      ];
      switchedOff = M.mkMerge [
        (M.mkIf false (M.mkForce { l = [ "a" ]; }))
        { l = [ "b" ]; }
      ];
      # a priority below a piece's own ranks nothing here and goes no further
      below = M.mkMerge [
        (M.mkForce (
          M.mkMerge [
            (M.mkForce { l = [ "a" ]; })
            { l = [ "b" ]; }
          ]
        ))
        { l = [ "c" ]; }
      ];
      belowOrder = M.mkMerge [
        (M.mkBefore (M.mkForce { l = [ "a" ]; }))
        { l = [ "c" ]; }
      ];
      offBelow = M.mkMerge [
        (M.mkForce (M.mkIf false { l = [ "a" ]; }))
        { l = [ "c" ]; }
      ];
      forcedMerge = M.mkForce (
        M.mkMerge [
          { l = [ "a" ]; }
          { l = [ "b" ]; }
        ]
      );
    };
    expected = {
      forced = same [
        "a"
        "y"
      ];
      underACondition = same [
        "a"
        "y"
      ];
      nested = same [
        "b"
        "y"
      ];
      switchedOff = same [
        "b"
        "y"
      ];
      below = same [
        "a"
        "y"
      ];
      belowOrder = same [
        "a"
        "c"
        "y"
      ];
      offBelow = same [ "y" ];
      forcedMerge = same [
        "a"
        "b"
        "y"
      ];
    };
  };

  # The relation leaves the priority on the value, as a host without a deliverer reads it, and says beside it what a
  # deliverer needs: the module without it, and which instances are of the same definition.
  # RED the relation's entries settled as `instanceOf`'s are: `alone`, `record`.
  flake.tests.whole-class-priority.test-the-relation-keeps-the-priority-and-says-what-it-was =
    let
      x = contentOf (builtins.head (idsOf "x"));
      isOf = id: x.madeBy id fanned.vertices.${id}.formals;
    in
    {
      expr = {
        alone = lib.mapAttrs (
          _: host:
          list (
            host (
              map (n: (entryOf (builtins.head (idsOf n))).classOne) [
                "x"
                "y"
              ]
            )
          )
        ) relationHosts;
        record = {
          inherit (x) priority;
          inherit (x.module) l;
        };
        plain = contentOf (builtins.head (idsOf "y"));
        sameDefinition = map isOf (idsOf "x");
        anotherAspect = map isOf (idsOf "y");
      };
      expected = {
        alone = same [ "x" ];
        record = {
          priority = 50;
          l = [ "x" ];
        };
        plain = true;
        sameDefinition = [
          true
          true
        ];
        anotherAspect = [
          false
          false
        ];
      };
    };

  # Content that the mint leaves as it is written says its priority to the same reader, and a condition of it stays
  # unread over a plain body. RED `asWritten` without its priority arm: `forced`, `merged`. RED the condition kept over
  # every body: `decided`, `off`.
  flake.tests.whole-class-priority.test-written-content-says-its-priority =
    let
      of = v: (aspects.classContentsOf true { classOne = null; } { classOne = v; }).classOne;
    in
    {
      expr = {
        forced = (of (M.mkForce { l = [ "a" ]; })).module;
        merged =
          builtins.length
            (of (
              M.mkMerge [
                (M.mkForce { l = [ "a" ]; })
                { l = [ "b" ]; }
              ]
            )).module.imports;
        condition = (of (M.mkIf (throw "condition") (M.mkForce { l = [ "a" ]; }))).module.content;
        # over what cannot stand under a condition, the condition is decided
        decided = builtins.mapAttrs (_: v: builtins.attrNames (of v).module) {
          merge = M.mkIf true (
            M.mkMerge [
              (M.mkForce { l = [ "a" ]; })
              { l = [ "b" ]; }
            ]
          );
          forcedMerge = M.mkIf true (M.mkForce (M.mkMerge [ (M.mkDefault { l = [ "a" ]; }) ]));
          imports = M.mkIf true (M.mkForce { imports = [ { l = [ "a" ]; } ]; });
        };
        off = (of (M.mkIf false (M.mkMerge [ (M.mkForce { l = [ "a" ]; }) ]))).module;
        unranked = of (M.mkMerge [ (M.mkIf (throw "condition") { l = [ "a" ]; }) ]);
        plain = of { l = [ "a" ]; };
        none = of null;
      };
      expected = {
        forced.l = [ "a" ];
        merged = 1;
        condition.l = [ "a" ];
        decided = {
          merge = [ "imports" ];
          forcedMerge = [ "imports" ];
          imports = [ "imports" ];
        };
        off = null;
        unranked = true;
        plain = true;
        none = false;
      };
    };
}
