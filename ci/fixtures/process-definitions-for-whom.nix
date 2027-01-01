# What an aspect of several definitions costs where each of `n` users includes it (lib/instance.nix `partsAt`): `<d>:<n>`
# is `d` such aspects, each with a definition of the host and one of the user, all included by every user of one host.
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
  aspects = import libSrc {
    inherit prelude merge schema;
    algebra = import "${genAspectsAlgebraSrc}/lib";

    inherit identity;
  };
  inherit (aspects) guard pred;
  sizes = builtins.match "([0-9]+):([0-9]+)" n;
  count = i: builtins.genList (j: j) (builtins.fromJSON (builtins.elemAt sizes i));
  names = map (i: "x${toString i}") (count 0);
  users = map (i: "u${toString i}") (count 1);
  cnf = {
    nodeKinds = [
      "host"
      "user"
    ];
    keySemantics.nixos.category = "class";
  };
  id = name: identity.hashIdentity "entity" [ "name" ] (_: name);
  entity = parent: key: name: {
    inherit parent key;
    identity = id name;
    marked = false;
    bindings = { };
  };
  tree =
    (merge.evalModuleTree { } (
      [ { options.aspects = (aspects.mkAspectSchema cnf).mkAspectOption { }; } ]
      ++
        map
          (kind: {
            aspects = builtins.listToAttrs (
              map (name: {
                inherit name;
                value = guard (pred.has kind) { nixos.m = [ "${name}-${kind}" ]; };
              }) names
            );
          })
          [
            "host"
            "user"
          ]
      ++ [ { aspects.who = guard (pred.has "user") { includes = names; }; } ]
    )).config.aspects;
  row =
    (aspects.instancesFor cnf tree
      {
        suppliers = builtins.listToAttrs (
          [
            {
              name = id "h";
              value.host = "h";
            }
          ]
          ++ map (u: {
            name = id u;
            value.user = u;
          }) users
        );
        containment = builtins.listToAttrs (
          [
            {
              name = "h";
              value = entity null "host" "h";
            }
          ]
          ++ map (u: {
            name = u;
            value = entity "h" "user" u;
          }) users
        );
        cuts = { };
      }
      {
        h = {
          members = [ "who" ];
          sources.host = id "h";
        };
      }
    ).byNode.h;
in
assert arm == "definitions-for-whom";
builtins.length (builtins.attrNames row.vertices)
