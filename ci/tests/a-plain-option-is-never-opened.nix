# AN OPTION WHOSE DECLARED TYPE HOLDS NO ASPECT IS NO POSITION OF ONE: a `description`, a `name`, a text, a number or a
# list that an aspect module declares. The type is known by its constructor. The graph is found without opening one, so a text that ends the evaluation is for who reads
# it. An aborting value stands in each row: if the walk opened it, nothing would catch it.
{
  aspects,
  genMerge,
  mkSchemaEval,
  lib,
  ...
}:
let
  fixture = import ../fixtures/unopened-keys.nix { inherit aspects genMerge mkSchemaEval; };
  inherit (fixture)
    fleet
    guard
    m
    pred
    ;
  X = abort "a text that nobody reads";
  f = body: { lib, ... }: body;
  option = type: {
    options.tier = genMerge.mkOption {
      inherit type;
      default = null;
    };
  };
  text = genMerge.types.nullOr genMerge.types.str;
  # h1 lists `us`, which `defs` make; h2 lists `other`
  tree =
    over: defs:
    fleet {
      inherit over;
      defs = map (us: { inherit us; }) ([ (m "us") ] ++ defs);
    };
  nodesOf =
    over: defs:
    (
      let
        t = tree over defs;
      in
      aspects.graphFacts t.cnf t.values
    ).nodes;
  read = over: defs: {
    inherit ((tree over defs).answers) h1 h2;
    nodes = builtins.filter (i: builtins.substring 0 2 i == "us") (nodesOf over defs);
  };
  declares = type: { aspectModules = [ (option type) ]; };
  rows = {
    aborts-in-a-function = read { } [ (f { description = X; }) ];
    aborts-in-a-set = read { } [ { description = X; } ];
    misses-an-attribute = read { } [ (f { description = { }.nope; }) ];
    each-built-from-the-other = read { } [
      ({ config, ... }: { description = "x ${config.name}"; })
      ({ config, ... }: { name = "y ${config.description}"; })
    ];
    beside-a-guard = read { } [
      (guard (pred.has "host") (m "g"))
      (f { description = X; })
    ];
    a-name = read { } [ { name = X; } ];
    a-text-of-a-module = read (declares text) [ (f { tier = X; }) ];
  };
  ofBoth =
    f:
    lib.concatMapAttrs (by: types: lib.mapAttrs' (k: lib.nameValuePair "${by}-${k}") (f types)) {
      gen = genMerge.types;
      nixpkgs = lib.types;
    };
  plain =
    ofBoth (t: {
      inherit (t)
        bool
        float
        int
        number
        path
        str
        ;
      nullOr = t.nullOr t.str;
      either = t.either t.str t.int;
      oneOf = t.oneOf [
        t.str
        t.int
        t.bool
      ];
      listOf = t.listOf t.str;
      listOfListOf = t.listOf (t.listOf t.int);
    })
    // {
      gen-enum = genMerge.types.enum "tier" [ "a" ];
      gen-null = genMerge.types.null;
      inherit (lib.types)
        boolByOr
        lines
        nonEmptyStr
        port
        singleLineStr
        ;
      inherit (lib.types.ints) positive unsigned;
      between = lib.types.ints.between 0 9;
      coercedTo = lib.types.coercedTo lib.types.int toString lib.types.str;
      enum = lib.types.enum [
        "a"
        1
        null
      ];
      inherit (lib.types) package;
      nullOrEnum = lib.types.nullOr (lib.types.enum [ "a" ]);
      strMatching = lib.types.strMatching "a*";
      uniq = lib.types.uniq lib.types.str;
    };
  checked =
    builtins.mapAttrs
      (_: type: {
        inherit type;
        good = "a";
      })
      {
        gen = genMerge.types.str // {
          check = v: builtins.stringLength v < 9;
        };
        nixpkgs = lib.types.str // {
          check = v: builtins.match "[a-z]+" v != null;
        };
        nullOr = lib.types.nullOr (lib.types.str // { check = lib.hasPrefix "a"; });
        own = lib.mkOptionType {
          name = "str";
          check = v: builtins.stringLength v < 9;
          merge = lib.mergeEqualOption;
        };
      }
    // {
      number = {
        type = lib.types.int // {
          check = v: v > 3;
        };
        good = 4;
      };
    };
  positions =
    ofBoth (t: {
      inherit (t) anything raw;
      attrsOf = t.attrsOf t.str;
      either = t.either t.str t.raw;
      nullOr = t.nullOr t.raw;
      listOf = t.listOf t.raw;
      listOfAnything = t.listOf t.anything;
    })
    // {
      coercedTo = lib.types.coercedTo lib.types.int toString lib.types.raw;
      enumOfSets = lib.types.enum [
        "a"
        { name = "x"; }
      ];
      submodule = genMerge.types.submodule { };
      aspect = aspects.aspectType { };
      listOfAspects = genMerge.types.listOf (aspects.aspectType { });
      # a name that is not its constructor's
      borrowedName = genMerge.types.raw // {
        name = "str";
      };
      uniq = lib.types.uniq lib.types.raw;
      # records of an author's own, which say less than a type does
      noConstructor = removeAttrs genMerge.types.str [ "functor" ];
      noElement = genMerge.types.str // {
        functor.name = "nullOr";
      };
      noElements = genMerge.types.str // {
        functor = {
          name = "either";
          payload = null;
        };
      };
    };
  served = {
    h1 = [ "us" ];
    h2 = [ "other" ];
    nodes = [ "us" ];
  };
  # h1 takes `us`, a finished aspect with an edit
  edited =
    over: edit:
    let
      t = fleet {
        inherit over;
        beside = a: {
          us = a.ed // edit a;
          byValue.includes = [ (edit a).${builtins.head (builtins.attrNames (edit a))} ];
          byName.includes = [ "us/${builtins.head (builtins.attrNames (edit a))}" ];
        };
        at.byValue = [ "byValue" ];
        at.byName = [ "byName" ];
      };
    in
    {
      inherit (t.answers) byName byValue h2;
      nodes =
        builtins.filter (i: builtins.substring 0 3 i == "us/")
          (aspects.graphFacts t.cnf t.values).nodes;
    };
  holds =
    type:
    edited (declares type) (a: {
      tier = a.other;
    });
in
{
  flake.tests.a-plain-option-is-never-opened = {
    test-who-does-not-read-it-is-served = {
      expr = rows;
      expected = builtins.mapAttrs (_: _: served) rows;
    };
    test-below-an-aspect-and-in-a-list = {
      expr = {
        nested = read { } [
          (f {
            sub = m "s" // {
              description = X;
            };
          })
        ];
        element = {
          inherit ((tree { } [ { includes = [ (m "e" // { description = X; }) ]; } ]).answers) h1 h2;
        };
      };
      expected = {
        nested = served // {
          nodes = [
            "us"
            "us/sub"
          ];
        };
        element = {
          h1 = [
            "us"
            "content"
          ];
          h2 = [ "other" ];
        };
      };
    };
    # the text is its reader's, with its own error
    test-who-reads-it-is-told = {
      expr =
        (builtins.tryEval (tree { } [ { description = throw "mine"; } ]).values.us.description).success;
      expected = false;
    };
    # Only an edit of a finished aspect can put an aspect at such an option, as the type takes none. It is no node there, and
    # so its name there is refused (`../tests-error.nix` has the text); its value is the aspect it was taken from.
    test-an-aspect-put-there-by-an-edit-is-included-by-value = {
      expr = {
        description = edited { } (a: {
          description = a.other;
        });
        name = edited { } (a: {
          name = a.other;
        });
        tier = holds text;
      };
      expected =
        let
          v = {
            nodes = [ "us/good" ];
            byValue = [
              "byValue"
              "other"
            ];
            byName = "refused";
            h2 = [ "other" ];
          };
        in
        {
          description = v;
          name = v;
          tier = v;
        };
    };
    # Every type that holds no aspect, by its constructor: an aborting value ends no evaluation.
    test-each-such-type = {
      expr = builtins.mapAttrs (_: type: read (declares type) [ { tier = X; } ]) plain;
      expected = builtins.mapAttrs (_: _: served) plain;
    };
    # The `check` of an author's own text or number is never asked about a set, which it may not survive.
    test-the-check-of-a-type-is-not-asked = {
      expr = builtins.mapAttrs (_: t: read (declares t.type) [ { tier = t.good; } ]) checked;
      expected = builtins.mapAttrs (_: _: served) checked;
    };
    # an option whose type may hold an aspect is a position, as an undeclared key is
    test-an-option-that-may-hold-an-aspect-is-one = {
      expr = builtins.mapAttrs (_: type: (holds type).nodes) positions;
      expected = builtins.mapAttrs (_: _: [
        "us/good"
        "us/tier"
      ]) positions;
    };
    # LIMIT: a type that bears the constructor of a text is a text, whatever it takes. An aspect there is no node, and its
    # name is refused to who includes it (`../tests-error.nix` has the text).
    test-a-type-that-borrows-the-constructor-of-a-text-is-a-text = {
      expr =
        builtins.mapAttrs
          (
            _: type:
            let
              t = fleet {
                over = declares type;
                beside = _: {
                  us = m "us" // {
                    tier = m "kid" // {
                      name = "kid";
                    };
                  };
                  byName.includes = [ "us/tier" ];
                };
                at.byName = [ "byName" ];
              };
            in
            {
              inherit (t.answers) byName h1 h2;
              nodes = builtins.filter (i: i == "us/tier") (aspects.graphFacts t.cnf t.values).nodes;
            }
          )
          {
            text = genMerge.types.str // {
              check = _: true;
              merge = _: ds: (builtins.head ds).value;
            };
            own = lib.mkOptionType {
              name = "str";
              check = _: true;
              merge = _: ds: (builtins.head ds).value;
            };
            # the way out: a name of its own
            named = lib.mkOptionType {
              name = "part";
              check = _: true;
              merge = _: ds: (builtins.head ds).value;
            };
          };
      expected =
        let
          v = {
            h1 = [ "us" ];
            h2 = [ "other" ];
            byName = "refused";
            nodes = [ ];
          };
        in
        {
          text = v;
          own = v;
          named = v // {
            byName = [
              "byName"
              "us/tier"
            ];
            nodes = [ "us/tier" ];
          };
        };
    };
    # An `apply` may make an aspect of a text, in any declaration of the option, and of the aspect's own texts too.
    test-an-option-with-an-apply-is-a-position =
      let
        made =
          key: aspectModules:
          builtins.filter (i: i == "us/${key}") (nodesOf { inherit aspectModules; } [ { ${key} = "text"; } ]);
        applied = key: {
          options.${key} = genMerge.mkOption {
            type = genMerge.types.str;
            apply = _: m "made" // { name = "made"; };
          };
        };
      in
      {
        expr = {
          alone = made "tier" [ (applied "tier") ];
          beside = made "tier" [
            { options.tier = genMerge.mkOption { type = genMerge.types.str; }; }
            (applied "tier")
          ];
          description = made "description" [ (applied "description") ];
        };
        expected = {
          alone = [ "us/tier" ];
          beside = [ "us/tier" ];
          description = [ "us/description" ];
        };
      };
    # an aspect in a list that is not `includes` is no node
    test-a-list-holds-no-node = {
      expr =
        (read (declares (genMerge.types.listOf genMerge.types.raw)) [
          { tier = [ (m "e" // { name = "e"; }) ]; }
        ]).nodes;
      expected = [ "us" ];
    };
    # The same list for who searches an authored aspect before it is merged. The order of the names is not promised.
    test-the-names-are-published = {
      expr =
        let
          names = aspectModules: lib.sort lib.lessThan (aspects.plainOptions { inherit aspectModules; });
        in
        {
          none = names [ ];
          text = names [ (option text) ];
          raw = names [ (option genMerge.types.raw) ];
          # a module that says nothing without its arguments hides what the others declare
          unread = names [
            (option text)
            ({ config, ... }: if config.name == "x" then { } else option text)
          ];
        };
      expected =
        let
          own = [
            "description"
            "name"
          ];
        in
        {
          none = own;
          text = own ++ [ "tier" ];
          raw = own;
          unread = own;
        };
    };
    # In a set that the type did not stamp, `description` is a key like any other.
    test-in-a-set-of-no-type-it-is-a-key = {
      expr =
        let
          t = tree { } [ ];
        in
        (aspects.graphFacts t.cnf {
          ed = {
            name = "ed";
            description = {
              name = "d";
            }
            // m "d";
          };
        }).nodes;
      expected = [
        "ed"
        "ed/description"
      ];
    };
  };
}
