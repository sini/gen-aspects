# A NESTED ASPECT NAMED LIKE A RECORD'S TAG, BESIDE A GUARD (den-hoag-04woi). An aspect's nested names are open, so a key
# `__guard`, `__keyRef` or `__bodyTerm` holds an aspect; a guard's tag is the literal `true`. Where a guard stands beside
# it, the guard's content law reads the definitions as they were written, before the aspect type sees them, so every
# reader there tells the tag from the name too. Each name is compared with the twin `normal`, whose values are pinned.
#
# RED: one of those readers testing the tag's presence or truth, not `== true`. The process ends then ("expected a Boolean
# but found a set"), past `tryEval`.
{
  lib,
  aspects,
  genMerge,
  ...
}:
let
  inherit (genMerge)
    evalModuleTree
    mkForce
    mkIf
    mkMerge
    ;
  inherit (aspects) guard pred;
  cnf = {
    nodeKinds = [ "host" ];
    keySemantics.nixos.category = "class";
  };
  schema = aspects.mkAspectSchema cnf;
  vocab = aspects.mkGuardVocab cnf;
  G = guard (pred.has "host");
  L = n: { nixos.marks = [ n ]; };
  fire =
    v:
    if builtins.isAttrs v && (v.__guard or false) == true then
      vocab.applyGuard { host.name = "igloo"; } v
    else
      v;
  marks =
    v:
    let
      m = v.nixos or null;
    in
    if m == null then
      [ ]
    else
      (lib.evalModules {
        modules = [
          { options.marks = lib.mkOption { type = lib.types.listOf lib.types.str; }; }
          { marks = [ ]; }
          m
        ];
      }).config.marks;
  ed =
    modules:
    fire
      (evalModuleTree { } (
        [
          { options.schema = schema.schemaOption; }
          (schema.mkAspectModule { })
        ]
        ++ modules
      )).config.aspects.ed;
  defs = map (d: {
    aspects.ed = d;
  });
  show = n: a: {
    here = marks a;
    below = marks (fire (a.${n} or { }));
  };
  programs = n: {
    beside = show n (
      ed (defs [
        (G (L "g"))
        { ${n} = L "s"; }
        { ${n} = L "m"; }
      ])
    );
    stacked = show n (
      ed (defs [
        (G (L "g"))
        { ${n} = mkForce (mkMerge [ (mkIf true (L "s")) ]); }
        { ${n} = L "m"; }
      ])
    );
    guardBelow = show n (
      ed (defs [
        (G (L "g"))
        { ${n} = G (L "s"); }
      ])
    );
    function = show n (
      ed (defs [
        (G (L "g"))
        ({ config, ... }: { ${n} = L "s"; })
      ])
    );
    # a finished guard that holds the name, taken by value
    taken = show n (ed [
      { aspects.other = G (L "g"); }
      { aspects.other.${n} = L "s"; }
      ({ config, ... }: { aspects.ed = config.aspects.other; })
      { aspects.ed = L "e"; }
    ]);
    # an element that holds the name, in a list beside the guard
    element =
      map (e: show n e)
        (ed (defs [
          (G (L "g"))
          { includes = [ (L "h" // { ${n} = L "s"; }) ]; }
        ])).includes;
  };
  row = here: below: { inherit here below; };
in
{
  flake.tests.tag-names-beside-a-guard = {
    test-the-twin = {
      expr = programs "normal";
      expected = {
        beside =
          row
            [ "g" ]
            [
              "s"
              "m"
            ];
        stacked = row [ "g" ] [ "s" ];
        guardBelow = row [ "g" ] [ "s" ];
        function = row [ "g" ] [ "s" ];
        taken =
          row
            [
              "g"
              "e"
            ]
            [ "s" ];
        element = [ (row [ "h" ] [ "s" ]) ];
      };
    };
    test-each-tag-name-reads-as-the-twin = {
      expr = map (n: programs n == programs "normal") [
        "__guard"
        "__keyRef"
        "__bodyTerm"
      ];
      expected = [
        true
        true
        true
      ];
    };
  };
}
