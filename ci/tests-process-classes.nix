# THE PER-PROCESS CELLS OF WHAT THE CLASSES OF NAMED VALUES THE MINT REFUSES COST, in a file of their own
# (every attribute of a cell file is a thunk of that file's evaluation). Read by `tests-process.nix`, which
# runs each arm at five sizes and bounds what one more value costs.
#
# One host, one function of the host, `n` named values in what it returns, each holding a function, so none
# has a digest. The value is the number of distinct classes among the include sites' targets, every one of
# them forced. In the `beside-` arms the function returns two values and `n` is the number of aspects nobody
# lists, each writing one more value of their name.
{
  arm,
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
  n ? "0",
  ...
}:
let
  prelude = import "${genPreludeSrc}/lib";
  identity = import "${genIdentitySrc}/lib";
  graph = import "${genGraphSrc}/lib" { inherit prelude; };
  algebra = import "${genAlgebraSrc}/lib";
  aspectsAlgebra = import "${genAspectsAlgebraSrc}/lib";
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
  ga = import libSrc {
    inherit prelude identity merge;
    algebra = aspectsAlgebra;
    schema = import "${genSchemaSrc}/lib" {
      inherit
        prelude
        algebra
        identity
        graph
        merge
        ;
    };
  };
  doorOver = import ./fixtures/closure-door.nix {
    aspects = ga;
    T = aspectsAlgebra.term identity.hashIdentity;
  };

  ix = builtins.genList toString (builtins.fromJSON n);
  fn = x: x;
  sealed = name: i: {
    inherit name;
    classOne = {
      imports = [ ];
      held = [
        fn
        i
      ];
    };
  };
  one = sealed "p" "0";

  unnamed.classOne.imports = [ ];

  shapes = {
    # two copies of one refused value, beside `n` unlisted aspects
    beside-refused = [
      one
      one
    ];
    # CONTROL: two unnamed values, which no class reads, beside the same aspects
    beside-unnamed = [
      unnamed
      unnamed
    ];
    # one value written `n` times
    same = map (_: one) ix;
    # `n` values, each under a name of its own, each written twice
    twice = map (i: sealed "p${i}" i) ix ++ map (i: sealed "p${i}" i) ix;
    # `n` different values under one name
    differ = map (sealed "p") ix;
  };

  door = doorOver { f = { host, ... }: { includes = shapes.${arm}; }; };
  cnf = {
    nodeKinds = null;
    inherit (door) ref;
    keySemantics.classOne.category = "class";
  };
  tree =
    (merge.evalModuleTree { } [
      { options.aspects = (ga.mkAspectSchema cnf).mkAspectOption { }; }
      {
        aspects =
          door.nodes
          // {
            top.includes = [ "f" ];
          }
          // (
            if builtins.substring 0 7 arm == "beside-" then
              builtins.listToAttrs (
                map (i: {
                  name = "u${i}";
                  value.includes = [ (sealed "p" i) ];
                }) ix
              )
            else
              { }
          );
      }
    ]).config.aspects;
  src = x: identity.hashIdentity "entity" [ "name" ] (_: x);
  relation =
    ga.instancesFor cnf tree
      {
        suppliers.${src "h"}.host = "h";
        containment = { };
        cuts = { };
      }
      {
        h = {
          members = [ "top" ];
          sources.host = src "h";
        };
      };
  sites = ga.includeSitesOfInstance cnf tree relation (builtins.head relation.reaches.h.f);
in
builtins.length (
  builtins.attrNames (
    builtins.listToAttrs (
      map (s: {
        name = s.target;
        value = null;
      }) sites
    )
  )
)
