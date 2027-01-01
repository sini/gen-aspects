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
  # RED the merge left to the host: the forced rows lose `y`.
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
      forcedMerge = same [
        "a"
        "b"
        "y"
      ];
    };
  };
}
