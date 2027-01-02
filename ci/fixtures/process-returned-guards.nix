# Module functions that return guards (lib/returned-guards.nix), one aspect read at one host: what one more such function costs, and bodies
# that read the aspect, where a wrong answer is an evaluation without end. A file of its own, since each attribute
# of a cell file is a thunk of every cell in it.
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
  has = aspects.guard (aspects.pred.has "host");
  marks = m: { nixos.m = [ m ]; };
  D.description = "D";
  byDescription = config: if config.description == "D" then [ "y" ] else [ "z" ];
  definitions =
    {
      # as many module functions, each of which returns a guard
      functions = builtins.genList (i: { lib, ... }: has (marks "g${toString i}")) (builtins.fromJSON n);
      # the list of the body reads the aspect, whose keys it is one of
      list = [
        ({ config, ... }: has { includes = byDescription config; })
        D
      ];
      list-beside = [
        ({ config, ... }: has { includes = byDescription config; })
        (has D)
      ];
      list-if = [
        ({ config, ... }: has { includes = merge.mkIf (config.description == "D") [ "y" ]; })
        D
      ];
      # the keys themselves read it: nothing can answer that, and it is refused
      keys = [
        ({ config, ... }: has (if config.description == "D" then marks "g" else { }))
        D
      ];
    }
    .${arm};
  cnf = {
    nodeKinds = [ "host" ];
    keySemantics.nixos.category = "class";
  };
  source = identity.hashIdentity "entity" [ "name" ] (_: "h");
  tree =
    (merge.evalModuleTree { } (
      [
        { options.aspects = (aspects.mkAspectSchema cnf).mkAspectOption { }; }
        {
          aspects.y = { };
          aspects.z = { };
        }
      ]
      ++ map (d: { aspects.x = d; }) definitions
    )).config.aspects;
  relation =
    aspects.instancesFor cnf tree
      {
        suppliers.${source}.host = "h";
        containment = { };
        cuts = { };
      }
      {
        h = {
          members = [ "x" ];
          sources.host = source;
        };
      };
  inherit (relation.vertices.${builtins.head relation.reaches.h.x}) entry;
  read = builtins.tryEval (
    if arm == "functions" then
      builtins.length
        (merge.evalModuleTree { } [
          {
            options.m = merge.mkOption { type = merge.types.listOf merge.types.str; };
          }
          entry.nixos
        ]).config.m
    else
      builtins.deepSeq entry.includes entry.includes
  );
in
if read.success then read.value else "refused"
