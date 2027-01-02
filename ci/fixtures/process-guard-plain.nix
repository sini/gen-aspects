# What the judgement of a plain definition beside a guard costs (lib/types.nix `judgePlain`): `n` aspects of one
# shape, walked by `graphFacts` and fired through `instancesFor`. A file of its own, since each attribute of
# a cell file is a thunk of every cell in it.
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
  g = aspects.guard (aspects.pred.has "host") { nixos.m = [ "g" ]; };
  two = aspects.guard (aspects.pred.has "host") { nixos.m = [ "h" ]; };
  plain.nixos.m = [ "p" ];
  nested = plain // {
    ns.nixos.m = [ "n" ];
  };
  # an aspect with `n` aspects one below the other, taken by its value beside a guard
  depth = builtins.fromJSON n;
  deep = builtins.foldl' (below: _: plain // { ns = below; }) plain (builtins.genList (i: i) depth);
  taken = arm == "taken-deep";
  definitions =
    {
      taken-deep = [ ];
      no-guard = [ nested ];
      one-guard = [ g ];
      two-guards = [
        g
        two
      ];
      beside = [
        plain
        g
      ];
      beside-nested = [
        nested
        g
      ];
    }
    .${arm};
  names = if taken then [ "b" ] else builtins.genList (i: "a${toString i}") (builtins.fromJSON n);
  cnf = {
    nodeKinds = [ "host" ];
    keySemantics.nixos.category = "class";
  };
  source = identity.hashIdentity "entity" [ "name" ] (_: "h");
  tree =
    (merge.evalModuleTree { } (
      [ { options.aspects = (aspects.mkAspectSchema cnf).mkAspectOption { }; } ]
      ++ map (d: {
        aspects = builtins.listToAttrs (
          map (name: {
            inherit name;
            value = d;
          }) names
        );
      }) definitions
      ++ (
        if taken then
          [
            { aspects.a = deep; }
            (
              { config, ... }:
              {
                aspects.b = merge.mkMerge [
                  g
                  config.aspects.a
                ];
              }
            )
          ]
        else
          [ ]
      )
    )).config.aspects;
  vertices =
    (aspects.instancesFor cnf tree
      {
        suppliers.${source}.host = "h";
        containment = { };
        cuts = { };
      }
      {
        h = {
          members = names;
          sources.host = source;
        };
      }
    ).vertices;
in
builtins.deepSeq [
  (aspects.graphFacts cnf tree).nodes
  (map (v: v.entry.nixos) (builtins.attrValues vertices))
] true
