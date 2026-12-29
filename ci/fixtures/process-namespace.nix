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
  cases = import ./namespace.nix {
    inherit aspects;
    genMerge = merge;
  };
  test =
    if cases.metadata ? ${arm} then
      cases.metadata.${arm}
    else if cases.evidence ? ${arm} then
      cases.evidence.${arm}
    else
      cases.demand.${arm};
  shape =
    if n == "one" then
      "one"
    else if n == "none" then
      "none"
    else
      "three";
  read = arm;
  warnings =
    let
      mk = arm: {
        inherit g;
        S = g.aspects.mkAspectSchema g.cnf;
      };
      o = mk "gen";
      n = mk "new";
      M = o.g.M;
      T = M.types;
      raw = x: { nixos.data = [ x ]; };
      run =
        x: ms:
        (x.g.M.evalModuleTree { } (
          [
            { options.schema = x.S.schemaOption; }
            (x.S.mkAspectModule { })
          ]
          ++ ms
        )).config;
      old =
        p:
        (run o (
          [
            ({ config, ... }: {
              options.tools = M.mkOption {
                type = o.S.mkNamespaceType config;
                default = { };
              };
            })
            {
              tools = b.listToAttrs (
                b.genList (i: {
                  name = "${p}${toString i}";
                  value = raw p;
                }) 16
              );
            }
          ]
          ++ (
            if shape == "none" then
              [ ]
            else
              [
                {
                  config.schema.aspect.options.${"opt-" + p} = M.mkOption {
                    type = T.raw;
                    default = { };
                  };
                }
              ]
          )
        )).tools;
      ps = [
        "a"
        "b"
        "c"
      ];
      home =
        if shape == "one" then
          run n [
            (n.S.mkNamespace {
              name = "all";
              from = map old ps;
            })
          ]
        else
          run n (
            map (
              p:
              n.S.mkNamespace {
                name = "from-${p}";
                from = [ (old p) ];
              }
            ) ps
          );
      flat = k: b.length (b.attrNames (n.g.aspects.flatten home.namespace.${k}.aspects));
    in
    {
      # read one aspect's class content only: nothing is said about anything
      one-aspect =
        if read == "one" then
          b.isAttrs (home.${if shape == "one" then "all" else "from-a"}.a0.nixos)
        else
          null;
      # read the first namespace whole, twice; the others not at all
      first =
        if read == "first" then
          [
            (flat (if shape == "one" then "all" else "from-a"))
            (flat (if shape == "one" then "all" else "from-a"))
          ]
        else
          null;
      whole =
        if read == "all" then
          map flat (if shape == "one" then [ "all" ] else map (p: "from-${p}") ps)
        else
          null;
    };
  schemaForTools = aspects.mkAspectSchema { keySemantics.nixos.category = "class"; };
  publish =
    from: modules:
    (merge.evalModuleTree { } (
      [
        { options.schema = schemaForTools.schemaOption; }
        (schemaForTools.mkAspectModule { })
        (schemaForTools.mkNamespace {
          name = "tools";
          inherit from;
        })
      ]
      ++ modules
    )).config;
  raw = x: { nixos.data = [ x ]; };
  base =
    (publish
      [ ]
      [
        {
          tools = b.listToAttrs (
            b.genList (i: {
              name = "a${toString i}";
              value = raw "D" // {
                sub = raw "S";
              };
            }) 48
          );
        }
      ]
    ).tools;
  chain = i: if i == 0 then base else (publish [ (chain (i - 1)) ] [ ]).tools;
  b = builtins;
  g = {
    inherit aspects;
    M = merge;
    cnf.keySemantics.nixos.category = "class";
  };
in
if arm == "chain" then
  b.length (
    b.attrNames (aspects.flatten (publish [ (chain (b.fromJSON n)) ] [ ]).namespace.tools.aspects)
  ) == 96
else if arm == "one" then
  warnings.one-aspect
else if arm == "first" then
  warnings.first == [
    16
    16
  ]
else if arm == "all" then
  warnings.whole == (
    if shape == "one" then
      [ 48 ]
    else
      [
        16
        16
        16
      ]
  )
else
  test.expr == test.expected
