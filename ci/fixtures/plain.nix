{ aspects, mkSchemaEval }:
{
  width ? 2,
  depth ? 1,
  distinct ? false,
  delayed ? false,
  root ? false,
  reverse ? false,
  flavor ? false,
  tie ? false,
  drop ? null,
}:
let
  inherit (aspects) guard pred;
  src = n: "entity:" + builtins.hashString "sha256" n;
  users = builtins.genList (i: "u${toString i}") (if width < 2 then 2 else width);
  ids = builtins.genList (i: if reverse then width - i - 1 else i) width;
  active = builtins.filter (i: i != drop) ids;
  holder = i: "holder${toString i}";
  user = i: if distinct then builtins.elemAt users i else "u0";
  arg =
    u:
    if tie then
      (if u == "u0" then "fc" else "fd")
    else if u == "u0" then
      "fa"
    else
      "fb";
  attrs =
    xs: name: value:
    builtins.listToAttrs (
      map (x: {
        name = name x;
        value = value x;
      }) xs
    );
  entity = parent: key: name: bindings: {
    inherit parent key bindings;
    marked = false;
    identity = src name;
  };
  containment = {
    h = entity null "host" "h" { };
  }
  // attrs users (u: u) (
    u:
    entity "h" "user" u (
      if flavor then
        { flavor = src (arg u); } // (if tie && u == "u0" then { color = src "fd"; } else { })
      else
        { }
    )
  );
  suppliers = {
    ${src "h"}.host = "h";
  }
  // attrs users src (u: {
    user = u;
  })
  // attrs [ "fa" "fb" "fc" "fd" ] src (_: {
    flavor = "same";
    color = "same";
  });
  cnf.nodeKinds = {
    host = true;
    user = true;
    flavor = false;
    color = false;
  };
  hop = i: if i == depth then "target" else "plain${toString i}";
  condition =
    i:
    pred.all ([ (pred.eq [ "user" ] (user i)) ] ++ (if flavor then [ (pred.has "flavor") ] else [ ]));
  defs = {
    target = guard (pred.all (
      (if tie then [ ] else [ (pred.has "host") ]) ++ [ (pred.has (if flavor then "flavor" else "user")) ]
    )) { description = "target"; };
  }
  // attrs (builtins.genList (i: i) depth) hop (i: {
    includes = [ (hop (i + 1)) ];
  })
  // attrs ids holder (
    i: guard (condition i) { includes = [ (if delayed && i == 1 then "delay" else hop 0) ]; }
  )
  // (if delayed then { delay = guard (condition 1) { includes = [ (hop 0) ]; }; } else { });
  tree = (mkSchemaEval (cnf // { modules = [ { config.aspects = defs; } ]; })).config.aspects;
  # A value a user declares is read where that user asks, so with `flavor` each user is a node of its own.
  r = aspects.instancesFor cnf tree { inherit containment suppliers; } (
    if flavor then
      attrs (map user active) (u: u) (u: {
        members = map holder active;
        sources = {
          host = src "h";
          user = src u;
        }
        // containment.${u}.bindings;
      })
    else
      {
        n = {
          members = if root then [ (hop 0) ] else map holder active;
          sources.host = src "h";
        };
      }
  );
  nodes = builtins.attrNames r.nestedAt;
  onNodes = f: builtins.concatMap f nodes;
  targets = builtins.filter (id: r.instantiates.${id} == [ "target" ]) (
    builtins.attrNames r.vertices
  );
  incoming = onNodes (
    n:
    builtins.concatMap (
      id:
      map (kid: {
        site = builtins.head r.instantiates.${id};
        source = r.vertices.${kid}.formals.${if flavor then "flavor" else "user"};
      }) (r.nestedAt.${n}.${id}.target or [ ])
    ) (builtins.attrNames r.nestedAt.${n})
  );
in
builtins.deepSeq [ r.reaches r.nestedAt r.declined ] {
  inherit incoming;
  bound = map (id: r.vertices.${id}.formals) targets;
  outgoing = onNodes (
    n: map (id: r.nestedAt.${n}.${id}) (builtins.filter (id: r.nestedAt.${n} ? ${id}) targets)
  );
  reached = onNodes (n: map (id: r.vertices.${id}.formals) (r.reaches.${n}.target or [ ]));
}
