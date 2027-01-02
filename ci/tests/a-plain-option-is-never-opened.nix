# AN OPTION WHOSE DECLARED TYPE HOLDS NO SET IS NO POSITION OF AN ASPECT: a `description`, a `name`, a text or a number that
# an aspect module declares. The graph is found without opening one, so a text that ends the evaluation is for who reads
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
  }
  // builtins.listToAttrs (
    map
      (type: {
        name = "of-type-${type.name}";
        value = read (declares type) [ { tier = X; } ];
      })
      [
        genMerge.types.int
        genMerge.types.float
        genMerge.types.bool
        genMerge.types.path
        (genMerge.types.enum "colour" [
          "a"
          "b"
        ])
        (genMerge.types.either genMerge.types.str genMerge.types.int)
        (genMerge.types.listOf genMerge.types.raw)
        # and by the types of nixpkgs
        lib.types.str
        lib.types.nonEmptyStr
        lib.types.singleLineStr
        lib.types.lines
        (lib.types.strMatching "a")
        lib.types.port
        lib.types.package
        (lib.types.enum [ "a" ])
      ]
  );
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
    # an option whose type may hold a set is a position, as an undeclared key is
    test-an-option-that-may-hold-a-set-is-one = {
      expr =
        let
          # a type that borrows the name of a text
          borrowed = check: (holds (genMerge.types.str // { inherit check; })).nodes;
        in
        {
          raw = (holds genMerge.types.raw).nodes;
          nullOrRaw = (holds (genMerge.types.nullOr genMerge.types.raw)).nodes;
          eitherRaw = (holds (genMerge.types.either genMerge.types.str genMerge.types.raw)).nodes;
          takesAnySet = borrowed (_: true);
          takesASetThatIsNoGuard = borrowed (v: !(v ? __guard));
          takesAGuard = borrowed (v: builtins.isString v || v ? __guard);
        };
      expected =
        let
          v = [
            "us/good"
            "us/tier"
          ];
        in
        {
          raw = v;
          nullOrRaw = v;
          eitherRaw = v;
          takesAnySet = v;
          takesASetThatIsNoGuard = v;
          takesAGuard = v;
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
