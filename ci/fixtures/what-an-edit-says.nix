# WHAT AN EDIT OF A HANDED-OUT VALUE SAYS, `config.aspects.a // { … }`, by every place the edited value is then put. Desk d uses
# the aspect `b` that is made of it, and desk o uses nothing of it. A guard has no field of an aspect (lib/edited-copy.nix), so
# there every edit is lost if it is not refused. Used by ci/tests/edited-guards.nix, ci/tests/edited-copies-in-lists.nix and
# ci/tests-error-edits.nix.
{
  aspects,
  genAlgebra,
  genIdentity,
  genMerge,
  mkSchemaEval,
  ...
}:
let
  inherit (aspects) guard pred;
  inherit (genMerge) mkForce mkIf mkMerge;
  inherit (builtins)
    attrNames
    concatMap
    deepSeq
    isList
    mapAttrs
    tryEval
    ;
  m = x: { T.marks = [ x ]; };
  on = guard (pred.has "desk");
  doorOver = import ./closure-door.nix {
    inherit aspects;
    T = genAlgebra.term genIdentity.hashIdentity;
  };
  listing = es: { includes = es; };
  src = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
  # the guards that are edited, each the definitions of `a`
  sources = {
    lone = [ (on (m "G")) ];
    off = [ (guard (pred.eq [ "desk" ] "nobody") (m "G")) ];
    beside-a-set = [
      (on (m "G"))
      (m "p")
    ];
    two = [
      (on (m "G"))
      (on (m "H"))
    ];
  };
  # Each takes the edit as a function, and the tree, and makes the definitions of `b`. `also`: what else the aspect says.
  places = {
    second-name = edit: a: [ (edit a.a) ];
    name-of-a-name = edit: a: [ a.c ];
    forced = edit: a: [ (mkForce (edit a.a)) ];
    under-a-condition = edit: a: [ (mkIf true (edit a.a)) ];
    beside-a-set = edit: a: [
      (edit a.a)
      (m "q")
    ];
    beside-a-class-alone = edit: a: [
      { U.marks = [ "q" ]; }
      (edit a.a)
    ];
    beside-a-guard = edit: a: [
      (on (m "q"))
      (edit a.a)
    ];
    name-beside-a-set = edit: a: [
      a.c
      (m "q")
    ];
  };
  # only for a guard by itself: several are refused here with no edit too
  lonePlaces = {
    # below a copy of its parent, which no type placed again
    below-a-copy = edit: a: [ (a.box // { kid = edit a.box.kid; }) ];
    body-of-a-guard = edit: a: [ (on (edit a.a)) ];
    body-of-a-guard-beside-a-set = edit: a: [
      (on (edit a.a))
      (m "q")
    ];
    # a guard that nobody declared before
    written-there = edit: _: [ (edit (on (m "G"))) ];
    written-beside-a-set = edit: _: [
      (edit (on (m "G")))
      (m "q")
    ];
    in-a-list = edit: _: [ (listing [ (edit (on (m "G"))) ]) ];
    named-in-a-list = edit: a: [ (listing [ (edit a.a) ]) ];
  };
  edits = {
    class = a: a // m "E";
    other-class = a: a // { U.marks = [ "E" ]; };
    forced-class = a: a // { T = mkForce { marks = [ "E" ]; }; };
    misspelt-class = a: a // { X.marks = [ "E" ]; };
    misspelt-below = a: a // { foo.X.marks = [ "E" ]; };
    nested = a: a // { foo = m "E"; };
    number = a: a // { foo = 3; };
    list = a: a // listing [ "y" ];
    description = a: a // { description = "E"; };
    own-word = a: a // { __note = "E"; };
    name = a: a // { name = "E"; };
    meta =
      a:
      a
      // {
        meta = a.meta or { } // {
          note = "E";
        };
      };
    throws = a: a // { X = throw "a value under a misspelt class"; };
    two = a: a // m "E" // { X.marks = [ "E" ]; };
  };
  # an edit that says nothing is none
  quiet = {
    none = a: a;
    nothing = a: a // { };
    empty-list = a: a // listing (a.includes or [ ]);
    empty-class = a: a // { T = { }; };
  };
  caught =
    v:
    let
      r = tryEval (deepSeq v v);
    in
    if r.success then r.value else "refused";
  marksOf =
    v:
    (genMerge.evalModuleTree { } [
      {
        options.marks = genMerge.mkOption {
          type = genMerge.types.listOf genMerge.types.str;
          default = [ ];
        };
      }
      (if v == null then { } else v)
    ]).config.marks;
  gates = {
    open = { };
    closed.closedKeys = true;
    recursive = {
      closedKeys = true;
      recursiveClosed = true;
    };
  };
  # `a`: the definitions of the aspect that is copied; `b`: those of its copy, made of the tree; `c`: the copy under a name between
  tree =
    {
      gate ? "open",
      a,
      b ? null,
      c ? (_: { }),
      # what a context function gives, which is then all that `b` says
      returned ? null,
      # the aspect that desk d uses
      member ? "b",
    }:
    let
      door = doorOver { f = { desk, ... }: returned values.a; };
      cnf = {
        nodeKinds = [ "desk" ];
        # of `box`, below
        freeformKeys = [ "kid" ];
        keySemantics = {
          T.category = "class";
          U.category = "class";
        };
      }
      // gates.${gate}
      // (if returned == null then { } else { inherit (door) ref; });
      values =
        (mkSchemaEval (
          cnf
          // {
            modules = map (x: { config.aspects.a = x; }) a ++ [
              {
                config.aspects = {
                  y = m "y";
                  box.kid = on (m "G");
                };
              }
              (
                { config, ... }:
                {
                  config.aspects = {
                    b = if returned == null then mkMerge (b config.aspects) else door.nodes.f;
                    c = c config.aspects;
                  };
                }
              )
            ];
          }
        )).config.aspects;
      facts = aspects.projectionFacts cnf values;
      relation =
        aspects.instancesFor cnf values
          {
            suppliers = {
              ${src "d"}.desk = "d";
              ${src "o"}.desk = "o";
            };
            containment = { };
            cuts = { };
          }
          {
            d = {
              members = [ member ];
              sources.desk = src "d";
            };
            o = {
              members = [ "y" ];
              sources.desk = src "o";
            };
          };
      # who visits an element asks its key, and that of each element of its list
      visited =
        e:
        if !(builtins.isAttrs e) || e.__guard or false then
          null
        else
          [
            (e.key or null)
            (if isList (e.includes or null) then map visited e.includes else null)
          ];
      instances = builtins.attrValues relation.byNode.d.vertices;
    in
    {
      inherit values instances;
      # what desk d has of `b`: its instances, and the guards in a list of it
      said = builtins.sort builtins.lessThan (
        concatMap (k: concatMap (v: marksOf (v.entry.${k} or null)) instances) [
          "T"
          "U"
        ]
        ++ (if values.b.__guard or false then [ ] else marksOf values.b.T)
      );
      visits = visited values.b;
      # what the list of `b` leads to
      sites = facts.includeSitesOf.b;
      other = caught (attrNames relation.byNode.o.vertices);
      graph = caught (attrNames facts.nodeIdOf);
      fleet = caught (
        map (k: attrNames relation.${k}) [
          "instantiates"
          "nestedAt"
          "outranked"
          "reaches"
          "vertices"
        ]
      );
    };
in
{
  inherit
    sources
    places
    lonePlaces
    edits
    quiet
    tree
    caught
    gates
    m
    on
    listing
    ;
}
