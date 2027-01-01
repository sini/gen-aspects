# WHAT AN ASPECT BRINGS IS FOR WHOM IT WAS INCLUDED, read off the relation. The host `h` holds the users `ann` and
# `bob`; `who` is listed by the host and includes `kit` for some of them. What stands below `kit` is for those alone,
# however `kit` is written. Two users stand in every program, so that each answer says who gets what.
{
  aspects,
  genAlgebra,
  genIdentity,
  mkSchemaEval,
  ...
}:
let
  inherit (aspects) guard pred;
  src = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
  entities = {
    h = {
      key = "host";
      parent = null;
    };
    ann = {
      key = "user";
      parent = "h";
    };
    bob = {
      key = "user";
      parent = "h";
    };
  };
  nameOf = builtins.listToAttrs (
    map (n: {
      name = src n;
      value = n;
    }) (builtins.attrNames entities)
  );
  has = ks: guard (pred.all (map pred.has ks));
  mark = n: { nixos.marks = [ n ]; };
  lists = includes: { inherit includes; };
  # `who`: everybody, or the one named, includes `xs`
  everybody = xs: has [ "user" ] (lists xs);
  only = user: xs: guard (pred.eq [ "user" ] user) (lists xs);
  # the ways in which an aspect that says nothing of users can be written
  ways = xs: {
    plain = lists xs;
    host = has [ "host" ] (lists xs);
    empty = guard (pred.all [ ]) (lists xs);
    guarded = guard (pred.eq [ "host" ] "h") (lists xs);
  };
  relationOf =
    {
      defs,
      members ? [ "who" ],
      at ? "h",
      nodeKinds ? [
        "host"
        "user"
      ],
    }:
    let
      cnf = {
        inherit nodeKinds;
        keySemantics.nixos.category = "class";
      };
      values =
        (mkSchemaEval {
          inherit (cnf) nodeKinds keySemantics;
          modules = map (d: { config.aspects = d; }) defs;
        }).config.aspects;
      inherit (aspects.graphFacts cnf values) nodeIdOf;
      sourcesOf =
        n:
        {
          ${entities.${n}.key} = src n;
        }
        // (if entities.${n}.parent == null then { } else sourcesOf entities.${n}.parent);
    in
    aspects.instancesFor cnf values
      {
        suppliers = builtins.listToAttrs (
          map (n: {
            name = src n;
            value.${entities.${n}.key} = n;
          }) (builtins.attrNames entities)
        );
        containment = builtins.mapAttrs (n: e: {
          inherit (e) parent key;
          identity = src n;
          marked = false;
          bindings = { };
        }) entities;
        cuts = { };
      }
      {
        ${at} = {
          members = map (m: nodeIdOf.${m}) members;
          sources = sourcesOf at;
        };
      };
  # Whether the scope leaves `a` to its reader to refuse: in none of what it reaches and what is off there.
  leftOpen =
    a: p:
    let
      r = (relationOf p).byNode.${p.at or "h"};
    in
    !(r.reaches ? ${a} || builtins.elem a r.declined.reaches);
  # for ann it is on; for bob it tests a name that nobody supplies
  unsure = guard (pred.any [
    (pred.eq [ "user" ] "ann")
    (pred.has "ghost")
  ]) (mark "label");
  offForBob = guard (pred.eq [ "user" ] "ann") (mark "label");
in
{
  flake.tests.content-is-for-who-included-it = {
    # Served before: what nobody can decide for bob was dropped without a word as soon as ann was served.
    test-what-nobody-decides-for-one-is-open-for-all = {
      expr =
        builtins.mapAttrs
          (
            _: who:
            leftOpen "label" {
              nodeKinds = null;
              defs = [
                {
                  inherit who;
                  kit = lists [ "label" ];
                  label = unsure;
                }
              ];
            }
          )
          {
            both = everybody [ "kit" ];
            bob = only "bob" [ "kit" ];
            ann = only "ann" [ "kit" ];
          };
      expected = {
        both = true;
        bob = true;
        ann = false;
      };
    };
    # A condition that is false for one changes nothing for the other.
    test-off-for-one-is-no-doubt = {
      expr = leftOpen "label" {
        nodeKinds = null;
        defs = [
          {
            who = everybody [ "kit" ];
            kit = lists [ "label" ];
            label = offForBob;
          }
        ];
      };
      expected = false;
    };
  };
}
