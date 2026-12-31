{
  aspects,
  genIdentity,
  genAlgebra,
  mkSchemaEval,
  genMerge,
  ...
}:
let
  b = builtins;
  T = genAlgebra.term genIdentity.hashIdentity;
  id = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
  doorFor = import ./closure-door.nix {
    inherit aspects T;
    nestedKeys = [
      "sub"
      "deep"
    ];
  };
  keys = {
    h = "host";
    j = "host";
    ann = "user";
    bob = "user";
    cyd = "user";
  };
  parent =
    n:
    if keys.${n} == "host" then
      null
    else if n == "cyd" then
      "j"
    else
      "h";
  user = { user, ... }: { description = user.tag; };
  trap = { user, ... }: throw "body entered before agreement";
  same = { host, ... }: { description = host; };
  text = description: { inherit description; };
  pair = {
    ann = [ "g" ];
    bob = [ "g" ];
  };
  run =
    {
      body ? {
        sub = user;
      },
      roots ? pair,
      supplies ? { },
      extra ? { },
      open ? false,
      second ? null,
    }:
    let
      door = doorFor (
        {
          g =
            { host, ... }:
            {
              description = "outer";
              classOne.marks = [ "outer" ];
            }
            // body;
          via = { user, ... }: { includes = [ "g" ]; };
          route = { host, ... }: { includes = [ ({ user, ... }: { includes = [ "g" ]; }) ]; };
          vacant = { home, ... }: { includes = [ "g" ]; };
        }
        // (if second == null then { } else { alt = { host, ... }: second; })
        // extra
      );
      cnf = {
        inherit (door) ref;
        keySemantics.classOne.category = "class";
        nodeKinds =
          if open then
            null
          else
            {
              host = true;
              user = true;
              home = true;
              env = false;
            };
      };
      tree =
        (mkSchemaEval (
          cnf
          // {
            modules = [
              {
                config.aspects = (removeAttrs door.nodes [ "alt" ]) // {
                  static.includes = [ "g" ];
                  spare.description = "spare";
                };
              }
            ]
            ++ (if second == null then [ ] else [ { config.aspects.g = door.nodes.alt; } ]);
          }
        )).config.aspects;
      bindings = n: if supplies ? ${n} then { env = id ("env-" + supplies.${n}); } else { };
      sources =
        n: (if parent n == null then { } else sources (parent n)) // { ${keys.${n}} = id n; } // bindings n;
      rel =
        aspects.instancesFor cnf tree
          {
            suppliers = b.listToAttrs (
              map (n: {
                name = id n;
                value.${keys.${n}} =
                  if keys.${n} == "host" then
                    n
                  else
                    {
                      name = "same";
                      tag = n;
                    };
              }) (b.attrNames keys)
              ++ map (name: {
                name = id ("env-" + name);
                value.env = {
                  inherit name;
                  poison = throw "unused supplier payload";
                };
              }) (b.attrValues supplies)
            );
            containment = b.mapAttrs (n: key: {
              inherit key;
              parent = parent n;
              identity = id n;
              marked = false;
              bindings = bindings n;
            }) keys;
            cuts = { };
          }
          (
            b.mapAttrs (n: members: {
              inherit members;
              sources = sources n;
            }) roots
          );
      at = n: b.head rel.reaches.${n}.g;
      vertex = n: rel.vertices.${at n};
      first = b.head (b.filter (k: rel.instantiates.${k} == [ "g" ]) (b.attrNames rel.vertices));
    in
    {
      inherit rel at vertex;
      v = rel.vertices.${first};
      e = rel.vertices.${first}.entry;
    };
  opt =
    {
      env ? {
        name = "default";
      },
      ...
    }:
    text env.name;
  ambiguous = run { };
  absent = run { roots.h = [ "g" ]; };
  inline = run { body.includes = [ { sub = user; } ]; };
  deep = run {
    body.sub = { host, ... }: {
      description = host;
      deep = user;
    };
  };
  list = run {
    body.sub.includes = [
      user
      (text "kept")
    ];
    second = { };
  };
  priority =
    wrap:
    run {
      body.sub = wrap trap;
      second.sub = genMerge.mkForce (text "winner");
    };
  guarded = run { body.sub = trap; };
  select = r: r.e.sub.description;
  optional =
    supplies:
    select (run {
      inherit supplies;
      body.sub = opt;
    });
in
{
  inherit
    run
    user
    same
    text
    pair
    opt
    ambiguous
    absent
    inline
    deep
    list
    priority
    guarded
    select
    optional
    ;
}
