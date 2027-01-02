# `providerPrefix` WRITTEN AT `mkAspectSchema` (den-hoag-5dqyw). A door that omits it takes the
# schema's, a door that repeats it agrees, and any other value is refused at the call. Read with the
# schema's cnf, `graphFacts`, `flatten` and `childrenOf` answer for the tree that was built.
{ aspects, genMerge, ... }:
let
  ks.classOne.category = "class";
  cnfAt = prefix: {
    keySemantics = ks;
    providerPrefix = prefix;
  };
  bare.keySemantics = ks;
  schemaOf = aspects.mkAspectSchema;

  decls = {
    a.classOne = { };
    a.b.classOne = { };
    a.b.includes = [ { classOne = { }; } ];
    a.w = aspects.guard (aspects.pred.has "host") { classOne = { }; };
    user.includes = [
      "a"
      (aspects.guard (aspects.pred.has "host") { classOne = { }; })
    ];
  };

  eval = mods: (genMerge.evalModuleTree { } (mods ++ [ { aspects = decls; } ])).config.aspects;
  doors = {
    mkAspectOption = cnf: args: eval [ { options.aspects = (schemaOf cnf).mkAspectOption args; } ];
    mkAspectModule = cnf: args: eval [ ((schemaOf cnf).mkAspectModule args) ];
  };

  # Every identity a reader takes from the tree, read with `readCnf`.
  answers =
    readCnf: tree:
    let
      facts = aspects.graphFacts readCnf tree;
    in
    {
      stamps = [
        tree.a.id_hash
        tree.a.b.id_hash
      ];
      inherit (facts)
        nodeIdOf
        parentOf
        includesOf
        includeSitesOf
        ;
      flat = builtins.attrNames (aspects.flatten tree);
      children = aspects.childrenOf readCnf tree [ "a" ];
    };

  spellings =
    door:
    let
      build = doors.${door};
      at = cnfAt [ "x" ];
    in
    {
      atSchema = answers at (build at { });
      atBoth = answers at (build at { providerPrefix = [ "x" ]; });
      atDoor = answers at (build bare { providerPrefix = [ "x" ]; });
    };

  oneOrigin =
    door:
    let
      s = spellings door;
      none = answers bare (doors.${door} bare { });
    in
    {
      schemaIsDoor = s.atSchema == s.atDoor;
      bothIsDoor = s.atBoth == s.atDoor;
      root = s.atSchema.nodeIdOf.a;
      nested = s.atSchema.nodeIdOf."a/b";
      children = map (r: r.origin) s.atSchema.children;
      # control: the prefix moves the stamps and the ids
      stampsMoved = s.atSchema.stamps != none.stamps;
      unprefixed = none.nodeIdOf.a;
    };
  oneOriginExpected = {
    schemaIsDoor = true;
    bothIsDoor = true;
    root = "x/a";
    nested = "x/a/b";
    children = [
      [ "x" ]
      [ "x" ]
    ];
    stampsMoved = true;
    unprefixed = "a";
  };

  accepts = v: (builtins.tryEval (builtins.seq v true)).success;
  atTheCall =
    door:
    let
      step = (schemaOf (cnfAt [ "x" ])).${door};
    in
    {
      other = accepts (step {
        providerPrefix = [ "y" ];
      });
      empty = accepts (step {
        providerPrefix = [ ];
      });
      equal = accepts (step {
        providerPrefix = [ "x" ];
      });
      omitted = accepts (step { });
      schemaEmpty = accepts (
        (schemaOf (cnfAt [ ])).${door} {
          providerPrefix = [ "y" ];
        }
      );
    };
  atTheCallExpected = {
    other = false;
    empty = false;
    equal = true;
    omitted = true;
    schemaEmpty = true;
  };

  # Two sources with an aspect of one name, the far one's origin written at its schema alone.
  far =
    (genMerge.evalModuleTree { } [
      ((schemaOf (cnfAt [ "far" ])).mkAspectModule { })
      { aspects.b.description = "far"; }
    ]).config.aspects;
  local =
    (genMerge.evalModuleTree { } [
      ((schemaOf bare).mkAspectModule { })
      {
        aspects.b.description = "local";
        aspects.user.includes = [ far.b ];
      }
    ]).config.aspects;

  nsAt =
    cnf:
    (genMerge.evalModuleTree { } [
      { options.schema = (schemaOf cnf).schemaOption; }
      ((schemaOf cnf).mkNamespace { name = "tools"; })
      { tools.web.nested.classOne = { }; }
    ]).config.tools;
  # A prefix computed from `name` or from `config`, written at the schema alone.
  idUnder =
    prefix:
    (genMerge.evalModuleTree { } [
      { options.aspects = (schemaOf bare).mkAspectOption { providerPrefix = prefix; }; }
      { aspects.a.classOne = { }; }
    ]).config.aspects.a.id_hash;
  computed =
    door:
    let
      made =
        prefix:
        let
          m = (schemaOf (cnfAt prefix)).${door} { };
        in
        if door == "mkAspectOption" then { options.aspects = m; } else { imports = [ m ]; };
      body.aspects.a.classOne = { };
    in
    {
      name =
        (genMerge.evalModuleTree { } [
          {
            options.box = genMerge.mkOption {
              type = genMerge.types.lazyAttrsOf (genMerge.types.submodule ({ name, ... }: made [ name ]));
              default = { };
            };
          }
          { box.x = body; }
        ]).config.box.x.aspects.a.id_hash == idUnder [ "x" ];
      config =
        (genMerge.evalModuleTree { } [
          { options.source = genMerge.mkOption { default = "x"; }; }
          ({ config, ... }: made [ config.source ])
          body
        ]).config.aspects.a.id_hash == idUnder [ "x" ];
    };
  computedExpected = {
    name = true;
    config = true;
  };

  # A prefix that throws: only an identity reads it, as when it is written at the door.
  unread =
    door:
    let
      made = (schemaOf (cnfAt (throw "unread"))).${door} { };
      tree =
        (genMerge.evalModuleTree { } [
          (if door == "mkAspectOption" then { options.aspects = made; } else made)
          { aspects.a.description = "q"; }
        ]).config.aspects;
    in
    {
      call = accepts made;
      description = tree.a.description;
      id = accepts tree.a.id_hash;
    };
  unreadExpected = {
    call = true;
    description = "q";
    id = false;
  };
in
{
  flake.tests.schema-prefix = {
    test-option-door-takes-a-computed-prefix = {
      expr = computed "mkAspectOption";
      expected = computedExpected;
    };
    test-module-door-takes-a-computed-prefix = {
      expr = computed "mkAspectModule";
      expected = computedExpected;
    };
    test-option-door-reads-no-prefix-nobody-asks-for = {
      expr = unread "mkAspectOption";
      expected = unreadExpected;
    };
    test-module-door-reads-no-prefix-nobody-asks-for = {
      expr = unread "mkAspectModule";
      expected = unreadExpected;
    };
    test-option-door-both-spellings-give-one-origin = {
      expr = oneOrigin "mkAspectOption";
      expected = oneOriginExpected;
    };
    test-module-door-both-spellings-give-one-origin = {
      expr = oneOrigin "mkAspectModule";
      expected = oneOriginExpected;
    };
    test-option-door-refuses-a-second-answer-at-the-call = {
      expr = atTheCall "mkAspectOption";
      expected = atTheCallExpected;
    };
    test-module-door-refuses-a-second-answer-at-the-call = {
      expr = atTheCall "mkAspectModule";
      expected = atTheCallExpected;
    };
    # The far node is not this tree's: its value resolves to no local node and is refused.
    test-an-include-by-value-does-not-take-the-local-name = {
      expr = {
        stampsDiffer = far.b.id_hash != local.b.id_hash;
        resolved = accepts (builtins.deepSeq (aspects.graphFacts bare local).includesOf null);
        control = (aspects.graphFacts (cnfAt [ "far" ]) far).nodeIdOf.b;
      };
      expected = {
        stampsDiffer = true;
        resolved = false;
        control = "far/b";
      };
    };
    # A namespace's origin is its name, whatever the schema's prefix.
    test-a-namespace-keeps-its-own-origin = {
      expr = {
        same = (nsAt (cnfAt [ "x" ])).web.id_hash == (nsAt bare).web.id_hash;
        nested = (nsAt (cnfAt [ "x" ])).web.nested.id_hash == (nsAt bare).web.nested.id_hash;
        control = (nsAt bare).web.id_hash != far.b.id_hash;
      };
      expected = {
        same = true;
        nested = true;
        control = true;
      };
    };
  };
}
