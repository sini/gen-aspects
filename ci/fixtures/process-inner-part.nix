# The width cells of the per-process plane (`ci/tests-process.nix`): one aspect at a host, `n` inner
# functions of the user, in one list (`inner-parts-list`) or each in an inline content of its own
# (`inner-parts-inline`), two users asking. The value is
# `[ <parts reached> <parts read> ]`: a reader takes an instance's edge at each of its `local` sites, so the
# second is what every place of the list hands it.
{
  arm,
  n,
  label,
  libSrc,
  genMergeSrc,
  genSchemaSrc,
  genPreludeSrc,
  genIdentitySrc,
  genGraphSrc,
  genTypesSrc,
  genMemoSrc,
  genScopeSrc,
  genAlgebraSrc,
  genAspectsAlgebraSrc,
}:
let
  prelude = import "${genPreludeSrc}/lib";
  identity = import "${genIdentitySrc}/lib";
  graph = import "${genGraphSrc}/lib" { inherit prelude; };
  algebra = import "${genAlgebraSrc}/lib";
  merge = import "${genMergeSrc}/lib" {
    inherit prelude;
    types = import "${genTypesSrc}/lib" { inherit algebra identity prelude; };
    memo = import "${genMemoSrc}/lib" { inherit graph prelude; };
    scope = import "${genScopeSrc}/lib" {
      inherit
        algebra
        graph
        identity
        prelude
        ;
    };
  };
  schema = import "${genSchemaSrc}/lib" {
    inherit
      prelude
      algebra
      identity
      graph
      merge
      ;
  };
  ownAlgebra = import "${genAspectsAlgebraSrc}/lib";
  aspects = import libSrc {
    inherit
      prelude
      merge
      schema
      identity
      ;
    algebra = ownAlgebra;
  };
  place =
    {
      inner-parts-list = f: f;
      inner-parts-inline = f: { includes = [ f ]; };
    }
    .${arm};
  src = x: identity.hashIdentity "entity" [ "name" ] (_: x);
  users = [
    "ann"
    "bob"
  ];
  door =
    import ./closure-door.nix
      {
        inherit aspects;
        T = ownAlgebra.term identity.hashIdentity;
      }
      {
        part =
          { host, ... }:
          {
            description = "on-${host}";
            includes = builtins.genList (
              i:
              place (
                { user, ... }:
                {
                  description = "${toString i}-${user}";
                }
              )
            ) (builtins.fromJSON n);
          };
      };
  cnf = {
    nodeKinds = {
      host = true;
      user = true;
    };
    inherit (door) ref;
  };
  tree =
    let
      s = aspects.mkAspectSchema cnf;
    in
    (merge.evalModuleTree { } [
      { options.schema = s.schemaOption; }
      (s.mkAspectModule { })
      { config.aspects = door.nodes; }
    ]).config.aspects;
  entity = key: parent: x: {
    name = x;
    value = {
      inherit key parent;
      identity = src x;
      marked = false;
      bindings = { };
    };
  };
  relation =
    aspects.instancesFor cnf tree
      {
        containment = builtins.listToAttrs ([ (entity "host" null "h") ] ++ map (entity "user" "h") users);
        cuts = { };
        suppliers = {
          ${src "h"}.host = "h";
        }
        // builtins.listToAttrs (
          map (u: {
            name = src u;
            value.user = u;
          }) users
        );
      }
      (
        builtins.listToAttrs (
          map (u: {
            name = u;
            value = {
              members = [ "part" ];
              sources = {
                host = src "h";
                user = src u;
              };
            };
          }) users
        )
      );
  sitesOf = aspects.includeSitesOfInstance cnf tree relation;
  read =
    u:
    let
      id = builtins.head relation.reaches.${u}.part;
      at =
        s:
        if s.kind == "local" then
          relation.nestedAt.${u}.${id}.${s.target}
        else
          builtins.concatMap at (s.sites or [ ]);
    in
    builtins.concatMap at (sitesOf id);
  parts = builtins.concatMap read users;
  reached = builtins.attrNames (
    builtins.listToAttrs (
      map (name: {
        inherit name;
        value = null;
      }) parts
    )
  );
in
builtins.deepSeq (map (id: relation.vertices.${id}.entry.description) parts) [
  (builtins.length reached)
  (builtins.length parts)
]
