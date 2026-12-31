# THE PER-PROCESS CELLS OF WHAT A CUT KEY COSTS A FUNCTION THAT RETURNS MANY INLINE VALUES, in a file of
# their own (every attribute of a cell file is a thunk of that file's evaluation). Read by
# `tests-process.nix`, which runs each arm at five sizes and bounds what one more value costs.
#
# One host, one function of the host, `n` values in what it returns; in the `sets` shapes, `n` static aspects
# too that include the function, each cutting an aspect of its own, so it is kept with `n` sets. The value is the number of edges and of
# stopped targets the relation publishes, with every one of them forced.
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
  inc = includes: { inherit includes; };
  cut = without: { inherit without; };
  named = i: {
    name = "p${i}";
    classOne.imports = [ ];
  };
  targets = builtins.listToAttrs (
    map (i: {
      name = "z${i}";
      value = { };
    }) ix
  );

  # What the function returns, per shape.
  shapes = {
    # `n` named values, side by side
    flat = map named ix;
    # `n` anonymous values
    anonymous = map (_: { classOne.imports = [ ]; }) ix;
    # `n` named values, all inside one value
    inside = [ (inc (map named ix)) ];
    # `n` named values, each with one inside it
    paired = map (i: named i // inc [ (named "q${i}") ]) ix;
    # `n` named values, each cutting an aspect of its own
    cutting = map (i: named i // cut [ "z${i}" ]) ix;
    # `n` functions written inline, each a part
    parts = map (_: { user, ... }: { }) ix;
    # `n` named values in a static aspect the function includes
    static = [ "w" ];
    # `n` named values and one part, reached under `n` sets
    sets = map named ix ++ [ ({ user, ... }: { }) ];
    # the same with no part
    setsbare = map named ix;
    # `n` class values no way to their holder serves
    unserved = map (_: {
      writtenAtClassKey = "classOne";
      fn = { absent, ... }: { };
    }) ix;
  };

  # `<shape>-<mode>`: `keyless` declares no cut key, `unused` declares one that nothing writes, `used` has
  # an aspect above the function cut something.
  parsed = builtins.match "([a-z]+)-([a-z]+)" arm;
  shape = builtins.elemAt parsed 0;
  mode = builtins.elemAt parsed 1;
  # The host's members: `top`, or in the `sets` shapes one aspect per set.
  many = shape == "sets" || shape == "setsbare";
  tops = builtins.listToAttrs (
    map (i: {
      name = "t${i}";
      value = inc [ "f" ] // cut [ "z${i}" ];
    }) ix
  );

  door = doorOver { f = { host, ... }: inc shapes.${shape}; };
  cnf = {
    nodeKinds = null;
    inherit (door) ref;
    keySemantics = {
      classOne.category = "class";
    }
    // (if mode == "keyless" then { } else { without.category = "cut"; });
  };
  tree =
    (merge.evalModuleTree { } [
      { options.aspects = (ga.mkAspectSchema cnf).mkAspectOption { }; }
      {
        aspects =
          targets
          // door.nodes
          // (if many then tops else { })
          // {
            z = { };
            w = if shape == "static" then inc (map named ix) else { };
            top = inc [ "f" ] // (if mode == "used" then cut [ "z" ] else { });
          };
      }
    ]).config.aspects;
  src = x: identity.hashIdentity "entity" [ "name" ] (_: x);
  entity = parent: key: x: {
    inherit parent key;
    identity = src x;
    marked = false;
    bindings = { };
  };
  relation =
    ga.instancesFor cnf tree
      {
        suppliers = {
          ${src "h"}.host = "h";
          ${src "ann"}.user = "ann";
        };
        containment = {
          h = entity null "host" "h";
          ann = entity "h" "user" "ann";
        };
        cuts = { };
      }
      {
        h = {
          members = if many then map (i: "t${i}") ix else [ "top" ];
          sources.host = src "h";
        };
      };
  edges = attrs: builtins.foldl' (a: k: a + builtins.length attrs.${k}) 0 (builtins.attrNames attrs);
  nested = builtins.foldl' (a: k: a + edges relation.nestedAt.h.${k}) 0 (
    builtins.attrNames relation.nestedAt.h
  );
in
edges relation.reaches.h
+ nested
+ (if relation.cut == null then 0 else edges relation.cut.h.decided + edges relation.cut.h.pending)
