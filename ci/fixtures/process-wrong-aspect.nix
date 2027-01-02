# THE INSTANCE RELATION BESIDE AN ASPECT WITH A MISSING ATTRIBUTE, each question in a process of its own: no `tryEval` catches
# one. `arm`: `<way>:<mistake>:<question>` of ci/fixtures/relation-beside-a-wrong-aspect.nix.
{
  arm,
  n ? "0",
  label ? "",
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
  mkSchemaEval =
    args:
    let
      s = aspects.mkAspectSchema (removeAttrs args [ "modules" ]);
    in
    merge.evalModuleTree { } (
      [
        { options.schema = s.schemaOption; }
        (s.mkAspectModule { })
      ]
      ++ args.modules
    );
  f = import ./relation-beside-a-wrong-aspect.nix {
    inherit aspects mkSchemaEval;
    genIdentity = identity;
    genMerge = merge;
  };
  asked = builtins.filter builtins.isString (builtins.split ":" arm);
  tree = f.tree { } (builtins.elemAt asked 0) (builtins.elemAt asked 1);
in
{
  # the names of the five fields, and what they say of the other desk
  fields = f.fields tree == f.fields (f.tree { } (builtins.elemAt asked 0) "none");
  other = f.content-of "o" tree;
  entry = (f.readers tree).an-entry-s-names;
}
.${builtins.elemAt asked 2}
