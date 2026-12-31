# THE PER-PROCESS CELLS OF WHAT A CUT KEY COSTS A FUNCTION THAT RETURNS MANY INLINE VALUES, in a file of
# their own (every attribute of a cell file is a thunk of that file's evaluation). Read by
# `tests-process.nix`, which runs each arm at five sizes and bounds what one more value costs.
#
# One host, one function of the host, `n` values in what it returns; in the `sets` shapes, `n` static aspects
# too that include the function, each cutting an aspect of its own, so it is kept with `n` sets. The value is the number of edges and of
# stopped targets the relation publishes, with every one of them forced.
#
# The shapes of `placed` cut at places inside an aspect: `written` has the cuts in the tree, `place` has the
# scope say the same ones (`cuts.<scope>.<place>`), and what the second costs over the first is read.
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
  label ? "",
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

  # WHAT A SCOPE CUTS AT PLACES. `w` is what a static aspect lists, `f` what the function returns, `fns` further
  # functions, `aspects` further aspects, `first` the one the host's own aspect lists; `tops`: how many aspects with a cut of their own lead there;
  # `hosts`: how many scopes ask; `cuts`: the scope's map, given the id of the function's instance.
  # `z` cut where this is written, in the arm that writes it.
  here = x: x // (if mode == "written" then cut [ "z" ] else { });
  piece = i: here (named i // inc [ "z" ]);
  each =
    place:
    builtins.listToAttrs (
      map (i: {
        name = "${place}/includes/${i}";
        value = [ "z" ];
      }) ix
    );
  last = toString (builtins.length ix - 1);
  placed = {
    # `n` places in one static aspect, reached under 16 sets
    visits = {
      w = map piece ix;
      tops = 16;
      cuts = _: each "w";
    };
    # `n` places in one function's result
    values = {
      f = map piece ix;
      cuts = each;
    };
    # the same with a part in every value, reached under 8 sets
    owned = {
      f = map (
        i:
        piece i
        // inc [
          "z"
          ({ user, ... }: inc [ "z" ])
        ]
      ) ix;
      tops = 8;
      cuts = each;
    };
    # `n` places in one function's result with a part in it, reached 16 times, each a pass later and under a set
    # of its own
    again = {
      f = map piece ix ++ [ ({ user, ... }: inc [ "z" ]) ];
      first = "g0";
      fns = builtins.listToAttrs (
        builtins.genList (i: {
          name = "g${toString i}";
          value =
            { host, ... }: inc ([ "k${toString i}" ] ++ (if i == 15 then [ ] else [ "g${toString (i + 1)}" ]));
        }) 16
      );
      aspects = builtins.listToAttrs (
        builtins.concatLists (
          builtins.genList (i: [
            {
              name = "k${toString i}";
              value = cut [ "s${toString i}" ] // inc [ "f" ];
            }
            {
              name = "s${toString i}";
              value = { };
            }
          ]) 16
        )
      );
      cuts = each;
    };
    # `n` places one inside the other, each cutting an aspect of its own
    depth = {
      w = builtins.foldl' (inner: i: [
        (named i // inc (inner ++ [ "z${i}" ]) // (if mode == "written" then cut [ "z${i}" ] else { }))
      ]) [ ] ix;
      cuts =
        _:
        builtins.listToAttrs (
          builtins.genList (j: {
            name = "w${builtins.concatStringsSep "" (builtins.genList (_: "/includes/0") (j + 1))}";
            value = [ "z${toString (builtins.length ix - 1 - j)}" ];
          }) (builtins.length ix)
        );
    };
    # `n` aspects, a place in each
    many = {
      w = map (i: "m${i}") ix;
      aspects = builtins.listToAttrs (
        map (i: {
          name = "m${i}";
          value = here (inc [ "z" ]);
        }) ix
      );
      cuts =
        _:
        builtins.listToAttrs (
          map (i: {
            name = "m${i}";
            value = [ "z" ];
          }) ix
        );
    };
    # one place, behind `n` functions that each run a pass later
    passes = {
      f = [ "g0" ];
      fns = builtins.listToAttrs (
        map (i: {
          name = "g${i}";
          value =
            { host, ... }: inc [ (if i == last then "w" else "g${toString (1 + builtins.fromJSON i)}") ];
        }) ix
      );
      w = [ "z" ];
      whole = true;
      cuts = _: { w = [ "z" ]; };
    };
    # one place, for each of `n` hosts
    hosts = {
      f = [ "w" ];
      w = [ "z" ];
      whole = true;
      hosts = builtins.length ix;
      cuts = _: { w = [ "z" ]; };
    };
    # one place, for the first of two scopes of one host, below a function that says when it is applied
    twice = {
      first = "f";
      fns.f = { host, ... }: builtins.trace label (inc [ "w" ]);
      w = [ "z" ];
      whole = true;
      peer = true;
      cuts = _: { w = [ "z" ]; };
    };
  };
  # `n` functions of a user that lead to one function in a plain aspect's list, with a chain of plain aspects below
  # it. The host's own way to that function cuts what every link includes, so what the others would bring is
  # followed down the chain. `unlike`: each of them cuts an aspect of its own as well.
  ways =
    { chain, unlike }:
    let
      links = builtins.genList toString chain;
    in
    {
      first = "all";
      fns = builtins.listToAttrs (
        map (i: {
          name = "u${i}";
          value = { host, user, ... }: inc [ "rel" ] // (if unlike then cut [ "z${i}" ] else { });
        }) ix
      );
      aspects = {
        all = inc ([ "own" ] ++ map (i: "u${i}") ix ++ [ "x" ]);
        own = cut [ "x" ] // inc [ "rel" ];
        rel = inc [ (ga.guard (ga.pred.has "host") (inc [ "c0" ])) ];
        x = { };
      }
      // builtins.listToAttrs (
        map (i: {
          name = "c${i}";
          value = inc (
            [ "x" ] ++ (if i == toString (chain - 1) then [ ] else [ "c${toString (1 + builtins.fromJSON i)}" ])
          );
        }) links
      );
    };
  byPlace =
    placed.${shape} or {
      alikeshort = ways {
        chain = 8;
        unlike = false;
      };
      alikelong = ways {
        chain = 32;
        unlike = false;
      };
      unlikeshort = ways {
        chain = 8;
        unlike = true;
      };
      unlikelong = ways {
        chain = 32;
        unlike = true;
      };
    }
    .${shape} or { };

  # `<shape>-<mode>`: `keyless` declares no cut key, `unused` declares one that nothing writes, `used` has
  # an aspect above the function cut something.
  parsed = builtins.match "([a-z]+)-([a-z]+)" arm;
  shape = builtins.elemAt parsed 0;
  mode = builtins.elemAt parsed 1;
  # The host's members: `top`, or in the `sets` shapes one aspect per set.
  many = shape == "sets" || shape == "setsbare" || byPlace ? tops;
  sets = if byPlace ? tops then builtins.genList toString byPlace.tops else ix;
  tops = builtins.listToAttrs (
    map (i: {
      name = "t${i}";
      value =
        inc [ (if byPlace ? w then "w" else "f") ]
        // cut [ (if byPlace ? tops then "t${i}z" else "z${i}") ];
    }) sets
  );

  door = doorOver (
    { f = { host, ... }: inc (shapes.${shape} or (byPlace.f or [ ])); } // byPlace.fns or { }
  );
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
          // (
            if byPlace ? tops then
              builtins.listToAttrs (
                map (i: {
                  name = "t${i}z";
                  value = { };
                }) sets
              )
            else
              { }
          )
          // byPlace.aspects or { }
          // {
            z = { };
            w =
              if shape == "static" then
                inc (map named ix)
              else if byPlace.whole or false then
                here (inc byPlace.w)
              else
                inc (byPlace.w or [ ]);
            top =
              inc [ (byPlace.first or (if byPlace ? w && !(byPlace ? f) then "w" else "f")) ]
              // (if mode == "used" then cut [ "z" ] else { });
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
  hosts = builtins.genList (i: "h${toString i}") (byPlace.hosts or 1);
  relationWith =
    cuts:
    ga.instancesFor cnf tree
      {
        suppliers =
          builtins.listToAttrs (
            map (h: {
              name = src h;
              value.host = h;
            }) hosts
          )
          // {
            ${src "ann"}.user = "ann";
          };
        containment =
          builtins.listToAttrs (
            map (name: {
              inherit name;
              value = entity null "host" name;
            }) hosts
          )
          // {
            ann = entity "h0" "user" "ann";
          };
        inherit cuts;
      }
      (
        builtins.listToAttrs (
          map (name: {
            inherit name;
            value = {
              members = if many then map (i: "t${i}") sets else [ "top" ];
              sources.host = src name;
            };
          }) hosts
        )
        // (
          if byPlace.peer or false then
            {
              peer = {
                members = [ "top" ];
                sources.host = src "h0";
              };
            }
          else
            { }
        )
      );
  # An instance's id is known from a relation, and content is no part of it: it is read from one in which the
  # function returns nothing. Both arms ask for it, so both pay the same for it.
  instance =
    let
      empty = doorOver { f = { host, ... }: { }; };
      cnf' = cnf // {
        inherit (empty) ref;
      };
    in
    if byPlace ? f && !(byPlace ? w) then
      builtins.head
        (ga.instancesFor cnf'
          (merge.evalModuleTree { } [
            { options.aspects = (ga.mkAspectSchema cnf').mkAspectOption { }; }
            { aspects = empty.nodes; }
          ]).config.aspects
          {
            suppliers.${src "h0"}.host = "h0";
            containment.h0 = entity null "host" "h0";
            cuts = { };
          }
          {
            h0 = {
              members = [ "f" ];
              sources.host = src "h0";
            };
          }
        ).reaches.h0.f
    else
      null;
  relation = relationWith (
    if mode == "place" then
      prelude.genAttrs hosts (_: byPlace.cuts instance)
    else
      builtins.seq instance { }
  );
  edges = attrs: builtins.foldl' (a: k: a + builtins.length attrs.${k}) 0 (builtins.attrNames attrs);
  published =
    h:
    edges relation.reaches.${h}
    + builtins.foldl' (a: k: a + edges relation.nestedAt.${h}.${k}) 0 (
      builtins.attrNames relation.nestedAt.${h}
    )
    + (
      if relation.cut == null then
        0
      else
        edges relation.cut.${h}.decided + edges relation.cut.${h}.pending
    );
in
builtins.foldl' (a: h: a + published h) 0 (
  hosts ++ (if byPlace.peer or false then [ "peer" ] else [ ])
)
