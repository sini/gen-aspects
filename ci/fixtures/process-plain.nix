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
    identity = identity // {
      hashIdentity =
        kind: fields: read:
        let
          id = identity.hashIdentity kind fields read;
        in
        if kind == "aspect-instance" then builtins.trace label id else id;
    };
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
  size = builtins.fromJSON n;
  opts =
    {
      width-equal = {
        width = size;
      };
      width-distinct = {
        width = size;
        distinct = true;
      };
      depth-one = {
        width = 1;
        depth = size;
      };
      depth-many = {
        width = 30;
        depth = size;
        distinct = true;
      };
      depth-diamond = {
        width = 2;
        depth = size;
      };
    }
    .${arm};
  face = import ./plain.nix { inherit aspects mkSchemaEval; } opts;
  wanted = builtins.genList (i: "entity:" + builtins.hashString "sha256" "u${toString i}") (
    if opts.distinct or false then opts.width else 1
  );
  matches =
    xs: builtins.sort builtins.lessThan (map (x: x.user) xs) == builtins.sort builtins.lessThan wanted;
  authorized = builtins.all (
    i:
    let
      user = builtins.elemAt wanted (if opts.distinct or false then i else 0);
    in
    builtins.elem {
      site = "holder${toString i}";
      source = user;
    } face.incoming
  ) (builtins.genList (i: i) opts.width);
in
builtins.deepSeq face [
  (builtins.length face.incoming)
  (builtins.length face.bound)
  (builtins.length face.outgoing)
  (builtins.length face.reached)
  (authorized && matches face.bound && matches face.reached)
  (builtins.hashString "sha256" (builtins.toJSON face))
]
