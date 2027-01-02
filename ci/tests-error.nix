# THE SECOND TEST OUTPUT — cells whose subject is an ERROR MESSAGE.
#
# `tryEval` discards a thrown text, so it can assert THAT a door refuses and never WHAT it says.
# `expectedError` asserts the message. These cells cannot live in `flake.tests`: the batch asserter
# behind `checks.default` forces every `expr` there unconditionally, so a throwing cell crashes that
# gate instead of failing. This file sits outside `./tests` (the whole of `testModules`), so the split
# is structural. `expectedError.msg` is SEARCHED, not whole-matched, so every pattern is anchored at
# both ends and built by escaping the literal text.
#
#   nix-unit --flake ./ci#testsError
{
  lib,
  aspects,
  cnfInternals,
  mkSchemaEval,
  genMerge,
  genSchema,
  genIdentity,
  genAlgebra,
  prelude,
  typesInternals,
  ...
}:
let
  exactly = msg: "^" + lib.escapeRegex msg + "$";
  # gen-prelude's refusal text, composed with this library's own literal door, field and accepted
  # set (den-hoag-7jltk): every assertion kept, none of gen-prelude's wording copied.
  inherit (prelude) refusals;
  wcnf.keySemantics.classOne.category = "class";
  gv = aspects.mkGuardVocab { };
  carrier =
    v:
    (aspects.aspectType wcnf).merge
      [ "n" ]
      [
        {
          file = "<a>";
          value = v;
        }
        {
          file = "<b>";
          value = gv.vocab.whenEq [ "host" ] "nope" { description = "b"; };
        }
      ];
  # A value containing itself, a real derivation, and `n` nested aspect positions over an `includes` list:
  # the guard carrier's positions walk (den-hoag-avtgy).
  cyclic =
    let
      s = {
        a = s;
      };
    in
    s;
  prim = builtins.derivation {
    name = "probe";
    system = "x86_64-linux";
    builder = "/bin/sh";
  };
  chain =
    n: builtins.foldl' (acc: _: { m = acc; }) { includes = [ "q" ]; } (builtins.genList (i: i) n);
  positionsBudgetText = "gen-aspects: aspect `n`: a plain definition beside a guard nests aspect positions deeper than ${toString typesInternals.identityDepth} levels; a value that deep is almost always CYCLIC (an attrset containing itself). Pass a finite, acyclic value, or hold it under a declared key, which the carrier's positions walk does not enter.";
  thrown = expr: msg: {
    expr = builtins.deepSeq expr null;
    expectedError = {
      type = "ThrownError";
      inherit msg;
    };
  };
  schemaBad = aspects.mkAspectSchema { keySemantics.bad.category = "bogus"; };
  refusal =
    got:
    exactly (
      "gen-aspects.keyRef: got ${got}, expected a reference: an origin-qualified string "
      + "(\"<origin>/<path>\") or { path; origin ? [ ]; }, each a \"/\"-joined string or a list of strings"
    );
  # deepSeq, so a refusal left lazy inside a field still reaches the cell.
  cell = ref: got: {
    expr = builtins.deepSeq (aspects.keyRef ref) null;
    expectedError = {
      type = "ThrownError";
      msg = refusal got;
    };
  };
in
{
  # The name of a place that is none, where an edit of a finished aspect put an aspect: refused for what it is, below it
  # too, and the way out that the text names is served.
  flake.testsError.a-plain-option-is-never-opened =
    let
      inherit
        (import ./fixtures/unopened-keys.nix {
          inherit aspects genMerge mkSchemaEval;
        })
        fleet
        m
        ;
      h1 =
        include:
        (fleet {
          beside = a: {
            box = a.ed // {
              description = a.other;
            };
            tall.part = m "part";
            us = m "us" // {
              includes = [ include ];
            };
          };
        }).reached
          "h1";
      noPlace =
        name:
        exactly "gen-aspects.includes (aspect 'us', include position 0): '${name}' is no aspect. `description` is an option of the aspect 'box' whose declared type holds none, such as a text. Give the aspect a key of its own, `aspects.box.<name> = …`, and include \"box/<name>\"; or include it by its value.";
    in
    {
      test-by-name = thrown (h1 "box/description") (noPlace "box/description");
      test-by-a-name-below = thrown (h1 "box/description/low") (noPlace "box/description/low");
      test-by-reference = thrown (h1 (aspects.keyRef { path = "box/description"; })) (
        noPlace "box/description"
      );
      # a type that takes aspects and bears the constructor of a text
      test-by-name-at-a-type-that-borrows-the-constructor-of-a-text =
        thrown
          (
            (fleet {
              over.aspectModules = [
                {
                  options.tier = genMerge.mkOption {
                    type = genMerge.types.str // {
                      check = _: true;
                      merge = _: ds: (builtins.head ds).value;
                    };
                    default = null;
                  };
                }
              ];
              beside = _: {
                box = m "box" // {
                  tier = m "kid" // {
                    name = "kid";
                  };
                };
                us = m "us" // {
                  includes = [ "box/tier" ];
                };
              };
            }).reached
              "h1"
          )
          (
            exactly "gen-aspects.includes (aspect 'us', include position 0): 'box/tier' is no aspect. `tier` is an option of the aspect 'box' whose declared type holds none, such as a text. Give the aspect a key of its own, `aspects.box.<name> = …`, and include \"box/<name>\"; or include it by its value."
          );
      test-the-way-out-by-a-key-of-its-own = {
        expr = h1 "tall/part";
        expected = [
          "us"
          "tall/part"
        ];
      };
    };
  flake.testsError.an-aspect-that-does-not-open =
    let
      inherit
        (import ./fixtures/unopened-keys.nix {
          inherit aspects genMerge mkSchemaEval;
        })
        boom
        fleet
        onHost
        m
        us
        ;
      mine = exactly "MINE";
      f = body: { lib, ... }: body;
      # h1 comes to `ed` by `include`; h2, which does not, is served in the same tree
      h1 =
        ed: include:
        let
          o = fleet (us include // { defs = [ { inherit ed; } ]; });
        in
        if o.answers.h2 == [ "other" ] then
          o.reached "h1"
        else
          throw "h2, which does not use the aspect, is refused";
      imports = f { imports = [ boom ]; };
      graph =
        let
          o = fleet { defs = [ { ed = imports; } ]; };
        in
        aspects.graphFacts o.cnf o.values;
      projected =
        let
          o = fleet { defs = [ { ed = imports; } ]; };
        in
        aspects.projectionFacts o.cnf o.values;
      guardReturned = exactly "gen-aspects: aspect `ed`: a module function of this aspect returns a guard. A function of the module arguments is a definition that always holds, so it can't be one that a guard decides. Write the guard as a definition of its own, `guard <condition> { … }`, or write a context function, `{ host, ... }: { … }`.";
    in
    {
      # who uses it gets its own error, in each way
      test-by-name = thrown (h1 imports (_: "ed")) mine;
      test-by-value = thrown (h1 imports (a: a.ed)) mine;
      test-by-reference = thrown (h1 imports (_: aspects.keyRef { path = "ed"; })) mine;
      test-by-a-name-below = thrown (h1 imports (_: "ed/good")) mine;
      test-a-throw = thrown (h1 boom (_: "ed")) mine;
      test-a-function-that-returns-a-guard = thrown (h1 (f (onHost (m "g"))) (_: "ed")) guardReturned;
      # each fact of the whole graph, and what stands for the aspect in what is known
      test-the-nodes = thrown graph.nodes mine;
      test-the-parents = thrown graph.parentOf mine;
      test-the-dead = thrown graph.deadNested mine;
      test-because = thrown (builtins.head graph.partial.because).target mine;
      test-its-class = thrown graph.partial.known.nodeData.ed.T mine;
      test-its-includes = thrown projected.includeSitesOf.ed mine;
      # the facts that delivery reads hold no list of all nodes
      test-the-nodes-of-a-projection = thrown projected.nodes mine;
    };
  flake.testsError.a-key-that-does-not-open =
    let
      inherit
        (import ./fixtures/unopened-keys.nix {
          inherit aspects genMerge mkSchemaEval;
        })
        bare
        boom
        breaks
        fleet
        m
        ;
      mine = exactly "MINE";
      orphan = "^gen-aspects: aspect `ed`: orphan leaf at `ed[.]Tt[.]marks` [(]a value of type list below the undeclared key path `Tt` ";
      # who does not use the aspect is served, in the same tree
      besideServed =
        o: v:
        if o.answers.h2 == [ "other" ] then v o else throw "h2, which does not use the aspect, is refused";
      h1 =
        bad: include:
        besideServed (fleet {
          inherit bad;
          beside = a: {
            us = m "us" // {
              includes = [ (include a) ];
            };
          };
        }) (o: o.reached "h1");
      editOfAGuard =
        edit:
        besideServed (fleet {
          bad = breaks.typo;
          beside = a: {
            gd = aspects.guard (aspects.pred.has "host") (m "gd");
            us = a.gd // edit a;
          };
        }) (o: o.reached "h1");
      facts = besideServed (fleet { bad = breaks.throws; }) (o: aspects.projectionFacts o.cnf o.values);
    in
    {
      # h1 uses the aspect: the key's own error, in each of its forms
      test-a-misspelt-class = thrown (h1 breaks.typo (_: "ed")) orphan;
      test-a-throw = thrown (h1 breaks.throws (_: "ed")) mine;
      test-a-throw-one-level-lower = thrown (h1 breaks.throwsLower (_: "ed")) mine;
      test-a-condition = thrown (h1 breaks.condition (_: "ed")) mine;
      test-by-a-copy = thrown (h1 breaks.typo (a: bare a.ed)) orphan;
      test-of-two-the-first-by-name = thrown (h1 (breaks.typo // breaks.throws) (_: "ed")) (orphan);
      # an edit of a guard beside it keeps its own refusal, and gives that of a key it brings along
      test-an-edit-of-a-guard =
        thrown (editOfAGuard (_: m "new"))
          "^gen-aspects[.]instancesFor: aspect 'us' is an edit of a guard or a function, and its `T` would be lost[.]";
      test-a-key-brought-to-a-guard = thrown (editOfAGuard (a: {
        other = a.ed.Tt;
      })) orphan;
      # the key asked for by name, and a name below it
      test-by-name = thrown (h1 breaks.throws (_: "ed/kid")) mine;
      test-by-a-name-below = thrown (h1 breaks.throws (_: "ed/kid/low")) mine;
      test-by-a-reference-below = thrown (h1 breaks.throws (
        _: aspects.keyRef { path = "ed/kid/low"; }
      )) mine;
      test-its-edge = thrown (builtins.head facts.treeEdgesOf.ed).target mine;
      test-its-id = thrown facts.nodeIdOf."ed/kid" mine;
      test-its-entry = thrown facts.references.registry.entries."ed/kid" mine;
      # a package that can't be built, at a declared option: unread it refuses nobody, and who reads it gets its own error
      test-a-package-that-throws-read = thrown (besideServed
        (fleet {
          over.aspectModules = [
            {
              options.tool = genMerge.mkOption {
                type = genMerge.types.raw;
                default = null;
              };
            }
          ];
          beside = _: {
            us = m "us" // {
              tool = {
                type = "derivation";
                name = "unbuildable";
                outPath = boom;
                out = boom;
              };
            };
          };
        })
        (
          o:
          if o.answers.h1 == [ "us" ] then
            o.values.us.tool.outPath
          else
            throw "h1, which reads no option, is refused"
        )
      ) mine;
      # an element written in place beside a fault elsewhere: its own error, not the other's
      test-an-element-in-place = thrown (h1 breaks.throws (
        _: m "in" // { Tz.marks = [ "x" ]; }
      )) "orphan leaf at `.*[.]Tz[.]marks`";
    };

  flake.testsError.edited-copies =
    let
      inherit (import ./fixtures/edited-copies.nix { inherit aspects mkSchemaEval; }) run;
      remedy = lib.escapeRegex ''Declare the changed aspect separately, for example `aspects.fresh.nixos.marks = [ "new" ];`, then include `config.aspects.fresh`.'';
      clash =
        members: change: field:
        thrown (run { inherit members change; }).main (
          "^gen-aspects[.]instancesFor: receiver 'main' reaches 'role' at '.*' and '.*' with different ${field}[.] "
          + remedy
          + "$"
        );
      refusal = change: cut: refusalFrom "box" change cut;
      refusalFrom =
        member: change: cut: detail:
        thrown
          (run {
            members = [ member ];
            inherit change cut;
          }).main
          ("^gen-aspects[.]includes .*: aspect 'role' includes ${detail}[.] " + remedy + "$");
    in
    {
      test-visible-edit-after-written-role = clash [ "role" "wrap" ] "visible" "includes";
      test-visible-edit-with-reversed-members = clash [ "wrap" "role" ] "visible" "includes";
      test-added-key-does-not-read-its-value = clash [ "pair" ] "keys" "keys";
      test-losing-list-is-read =
        thrown
          (run {
            members = [ "pair" ];
            change = "poison";
          }).main
          (exactly "losing list");
      test-inline-in-supplied-list =
        refusal "inline" false
          "an inline aspect or function in its supplied includes list";
      test-function-in-supplied-list =
        refusal "function" false
          "a function in its supplied includes list";
      test-inline-in-a-named-element-of-the-supplied-list =
        refusal "inline-in-named" false
          "an inline aspect or function in its supplied includes list";
      test-inline-in-an-unnamed-element-of-the-supplied-list =
        refusal "inline-in-unnamed" false
          "an inline aspect or function in its supplied includes list";
      test-function-in-a-named-element-of-the-supplied-list =
        refusal "function-in-named" false
          "an inline aspect or function in its supplied includes list";
      test-function-in-an-unnamed-element-of-the-supplied-list =
        refusal "function-in-unnamed" false
          "an inline aspect or function in its supplied includes list";
      test-list-edit-where-a-peer-scope-cuts =
        thrown
          (run {
            members = [ "box" ];
            change = "visible";
            cuts.peer = [ "extra" ];
            withPeer = true;
          }).main
          (
            "^gen-aspects[.]includes .*: aspect 'role' includes a visible edit in a tree whose scopes cut[.] "
            + remedy
            + "$"
          );
      test-cut-edit-with-cut-key = refusal "cuts" true "an edit of its cuts";
      # the same one level down, in an element of the copy's list
      test-list-edit-of-an-element-with-cut-key =
        refusal "list-in-element" true
          "a visible edit in a tree with a declared cut key";
      test-cut-edit-of-an-element-with-cut-key =
        refusal "cuts-in-element" true
          "a visible edit in a tree with a declared cut key";
      test-list-edit-below-a-cut-of-another-aspect =
        refusalFrom "passes" "visible" true
          "a visible edit in a tree with a declared cut key";
      test-list-edit-with-cut-key =
        refusal "visible" true
          "a visible edit in a tree with a declared cut key";
    };
  flake.testsError.namespace =
    let
      cnf = cnfInternals.cnfDefaults // {
        keySemantics.nixos.category = "class";
      };
      schema = aspects.mkAspectSchema { inherit (cnf) keySemantics; };
      legacy =
        (genMerge.evalModuleTree { } [
          ({ config, ... }: { options.tools = genMerge.mkOption { type = schema.mkNamespaceType config; }; })
          { tools.web.nixos = { }; }
        ]).config.tools;
      edit = web: web // { extra.nixos = { }; };
      withWarning = import ../lib/namespace.nix {
        merge = genMerge;
        inherit (aspects) aspectsRoot;
        inherit (cnfInternals) extendCnf;
        inherit (import ../lib/walk.nix) isGuardLeaf;
        structuralKeys = cnfInternals.nativeStructuralKeys;
        warn = msg: _: throw msg;
      } cnf (_: null);
      read =
        opts: module:
        (genMerge.evalModuleTree { } [
          (withWarning ({ name = "tools"; } // opts))
          module
        ]).config.tools.web.extra;
      publish =
        from: module:
        (genMerge.evalModuleTree { } [
          (schema.mkNamespace {
            name = "tools";
            inherit from;
          })
          module
        ]).config.tools;
      published = publish [ ] { tools.web.nixos = { }; };
      located = prefix: suffix: "^" + lib.escapeRegex prefix + ".+:[0-9]+" + lib.escapeRegex suffix + "$";
    in
    {
      test-import-warning = {
        expr = read { from = [ (legacy // { web = edit legacy.web; }) ]; } { };
        expectedError.msg = located "gen-aspects: namespace `tools' (imported at " ") imports aspects from a flake that publishes in an older way: `web'. At least one of them has an entry that this namespace does not declare. It may be an option of that flake, or an aspect that nobody finished, and such an aspect is NOT part of the namespace. If it is an option, declare it: `schema.aspect.options.<entry> = mkOption { … };'. If it is an aspect, write it in a module, as a set and not as a function: `tools.<aspect>.<entry> = { … };'. Or update the flake.";
      };
      test-copy-warning = {
        expr = read { } { tools.web = edit legacy.web; };
        expectedError.msg = located "gen-aspects: namespace `tools': `web/extra' belongs to an aspect that was copied by hand from outside a namespace (copied at " "). It may be an option, or an aspect that nobody finished, and such an aspect is NOT part of the namespace. If it is an option, declare it: `schema.aspect.options.extra = mkOption { … };'. If it is an aspect, write it in a module, as a set and not as a function: `tools.web.extra = { … };'.";
      };
      test-edit = {
        expr = (publish [ (published // { web = edit published.web; }) ] { }).web.extra;
        expectedError.msg = exactly "gen-aspects: namespace `tools': `web/extra' was put into this aspect after its flake had finished it, for example with `//'. Gen can't tell whether it is an option or an aspect. If it is an aspect, write it in a module, as a set and not as a function: `tools.web.extra = { … };'. If it is an option, declare it: `schema.aspect.options.extra = mkOption { … };'.";
      };
      test-collision = {
        expr = publish [ ] { tools.classes.nixos = { }; };
        expectedError.msg = exactly "gen-aspects: namespace `tools': [\"classes\"] is written as an aspect. `classes', `schema' and a framework's own fields hold what a namespace shares, and `_module' belongs to the module engine. A class or a kind is written at `namespace.tools'; another flake's namespace is named in `from'; an aspect needs another name.";
      };
      test-missing = {
        expr = publish [ (removeAttrs published [ "schema" ]) ] { };
        expectedError.msg = exactly "gen-aspects: namespace `tools': a set in `from' has no [\"schema\"], so it is not a published namespace. Publish `config.tools' whole: `namespaces.tools = config.tools;'. A plain set of aspects is written as `tools = …;'.";
      };
      test-field = {
        expr = (publish [ (published // { classes = published.web; }) ] { }).classes;
        expectedError.msg = exactly "gen-aspects: namespace `tools': [\"classes\"] in a set in `from' is an aspect, so it is not a published namespace. Publish `config.tools' whole: `namespaces.tools = config.tools;'.";
      };
      test-unfinished = {
        expr = (publish [ (published // { extra.nixos = { }; }) ] { }).extra;
        expectedError.msg = exactly "gen-aspects: namespace `tools': `extra' in a set in `from' is not a finished aspect. Publish `config.<namespace>'. An aspect you add is written in a module: `tools.extra = { … };'. A field of the publisher's framework is declared in `fields'.";
      };
      test-non-set = {
        expr = publish [ ] { tools = _: { }; };
        expectedError.msg = exactly "gen-aspects: namespace `tools' is a set of aspects by name, and a definition of it is a lambda. Write `tools.<aspect> = { … };'.";
      };
    };
  # An unknown root argument is refused by name before `forced` resolves anything, so the throwing
  # `src` is never reached.
  flake.testsError.root-entry.test-an-unknown-root-argument-is-refused-by-name-before-any-dependency = {
    expr = builtins.deepSeq (import ../default.nix {
      inherit prelude;
      src = _: throw "tests-error rootPlanted: a dependency was resolved before the check";
      bogus = 1;
    }) true;
    expectedError.msg =
      "^"
      + prelude.escapeRegex (
        prelude.refusals.unknownOption "gen-aspects" (builtins.attrNames (
          builtins.functionArgs (import ../default.nix)
        )) "bogus"
      )
      + "$";
  };

  # One cell per shape the door refuses (den-hoag-bkdkg). Each aborted uncaught before the guard:
  # `attribute 'path' missing`, `expected a list but found an integer`, `cannot coerce a set to a
  # string`; a bad `origin` was admitted and aborted downstream in gen-link.
  flake.testsError.key-ref-refusal = {
    test-set-without-path = cell { name = "a"; } "a set with no 'path' field";
    test-int = cell 3 "int";
    test-path-int = cell { path = 3; } "path = int";
    test-path-list-of-set = cell { path = [ { name = "a"; } ]; } "path = list holding a non-string";
    test-origin-int = cell {
      path = "s";
      origin = 3;
    } "origin = int";
    test-origin-list-of-set = cell {
      path = "s";
      origin = [ { } ];
    } "origin = list holding a non-string";
    # `splitSlash` drops empty segments, so these reached `builtins.head [ ]` (den-hoag-6c5s3).
    test-empty-string = cell "" "the string \"\", which has no non-empty segment";
    test-all-slash = cell "/" "the string \"/\", which has no non-empty segment";
    test-all-slashes = cell "///" "the string \"///\", which has no non-empty segment";
  };

  flake.testsError.guard-origins.test-cross-tree =
    let
      inherit (import ./guard-origins.nix { inherit aspects genMerge; }) source facts site;
      f = facts {
        p = source [ ] "iceberg" (throw "unread");
        q = source [ ] "igloo" "warm";
      };
    in
    {
      expr = f.parentOf.${site f "q"};
      expectedError = {
        type = "ThrownError";
        msg = exactly ''gen-aspects: ambiguous cross-tree collision at placed guard 'w/includes/["a:1","aspects","w","includes",0]' under 'p' and 'q' (unlabelled origins). Set a distinct providerPrefix on mkAspectOption for each independent tree, or include one shared declaration by reference.'';
      };
    };

  flake.testsError.guard-origins.test-cross-tree-reversed =
    let
      inherit (import ./guard-origins.nix { inherit aspects genMerge; }) source facts site;
      f = facts {
        p = source [ ] "igloo" "warm";
        q = source [ ] "iceberg" (throw "unread");
      };
    in
    {
      expr = f.parentOf.${site f "p"};
      expectedError = {
        type = "ThrownError";
        msg = exactly ''gen-aspects: ambiguous cross-tree collision at placed guard 'w/includes/["a:1","aspects","w","includes",0]' under 'p' and 'q' (unlabelled origins). Set a distinct providerPrefix on mkAspectOption for each independent tree, or include one shared declaration by reference.'';
      };
    };

  flake.testsError.include-envelope.test-unknown-cnf = {
    expr = aspects.mkIncludeElement { notAnOption = true; } "activate" null;
    expectedError = {
      type = "ThrownError";
      msg = exactly (refusals.unknownOption "gen-aspects.mkIncludeElement" aspects.cnfKeys "notAnOption");
    };
  };
  flake.testsError.include-envelope.test-unknown-tag = {
    expr = aspects.mkIncludeElement { } "unknown" (throw "payload");
    expectedError = {
      type = "ThrownError";
      msg = exactly ''gen-aspects.mkIncludeElement: invalid or unsupported __includeElement tag "unknown", fields ["__includeElement","payload","tag"]'';
    };
  };
  flake.testsError.include-envelope.test-missing-payload = {
    expr =
      (builtins.head (
        aspects.includeSitesOfInstance { elementSemantics.activate = { }; } { } {
          vertices.receiver.entry = {
            key = "source";
            includes = [
              {
                __includeElement = true;
                tag = "activate";
              }
            ];
          };
        } "receiver"
      )).kind;
    expectedError = {
      type = "ThrownError";
      msg = exactly ''gen-aspects: source, include position 0: invalid or unsupported __includeElement tag "activate", fields ["__includeElement","tag"]'';
    };
  };
  flake.testsError.include-envelope.test-throwing-lookup-names-site = {
    expr =
      (builtins.head (
        aspects.includeSitesOfInstance { elementSemantics.activate = throw "poison"; } { } {
          vertices.receiver.entry = {
            key = "source";
            includes = [
              {
                __includeElement = true;
                tag = "activate";
                payload = throw "payload";
              }
            ];
          };
        } "receiver"
      )).kind;
    expectedError = {
      type = "ThrownError";
      msg = exactly ''gen-aspects: source, include position 0: invalid or unsupported __includeElement tag "activate", fields ["__includeElement","payload","tag"]'';
    };
  };

  # den-hoag-2ejx: a malformed keySemantics category refuses BY NAME at the key that carries it, and
  # only there (an unrelated aspect's `name` read returns; ci/tests/key-semantics.nix (7)).
  flake.testsError.key-semantics-lazy-refusal.test-carrier-bad-category = {
    expr =
      builtins.deepSeq
        (genMerge.evalModuleTree { } [
          { options.schema = schemaBad.schemaOption; }
          (schemaBad.mkAspectModule { })
          { config.aspects.carrier.bad.x = 1; }
        ]).config.aspects.carrier.bad
        null;
    expectedError = {
      type = "ThrownError";
      msg = exactly "gen-aspects: keySemantics key 'bad' has unknown category 'bogus' (expected class|channel|facet|cut)";
    };
  };

  # A cut names an aspect of this tree. What names none is refused with the aspect, the key and the position,
  # when a visit reads the list; what a scope cuts, with the scope.
  flake.testsError.cuts =
    let
      cnf.keySemantics = {
        classOne.category = "class";
        without.category = "cut";
      };
      treeWith =
        without:
        (mkSchemaEval (
          cnf
          // {
            modules = [
              {
                config.aspects = {
                  a = {
                    inherit without;
                    includes = [ "x" ];
                  };
                  x = { };
                  # reached by nobody: a function, and content inside content
                  f = aspects.guard aspects.pred.always { };
                  c.includes = [ { includes = [ { includes = [ "x" ]; } ]; } ];
                };
              }
            ];
          }
        )).config.aspects;
      # the node id of inline content, the one with the longer way inside included
      inlineIds =
        builtins.filter (i: builtins.match "c/includes/.*" i != null)
          (aspects.graphFacts cnf (treeWith [ ])).nodes;
      inline = builtins.head (aspects.graphFacts cnf (treeWith [ ])).includesOf.c;
      inlineRefusal =
        door: position: id:
        "${door}, position ${toString position}: '${id}' is an inline content id. Use the holder and its merged include positions as the cut's place, for example `cuts.h.\"r/includes/0\" = [ \"x\" ];`.";
      placed =
        msg: place: said "gen-aspects.instancesFor (`cuts.h`): ${msg}" { env.cuts.h.${place} = [ "x" ]; };
      noPlace =
        place:
        placed "'${place}' is no place of this tree. A place is `\"\"` for the scope itself, an aspect's id or an instance's id, with `/includes/<i>` for each level of inline content below it." place;
      relation =
        {
          without ? [ ],
          env ? {
            cuts = { };
          },
          members ? [ "a" ],
          peers ? { },
        }:
        aspects.instancesFor cnf (treeWith without)
          (
            {
              suppliers = { };
              containment = { };
            }
            // env
          )
          (
            {
              h = {
                inherit members;
                sources = { };
              };
            }
            // peers
          );
      said = msg: args: {
        expr = builtins.deepSeq (relation args).cut.h.decided null;
        expectedError = {
          type = "ThrownError";
          msg = exactly msg;
        };
      };
      names = "A cut names an aspect of this tree: by its key, by its value, or by a `keyRef` of this tree's origin.";
      at = "gen-aspects: aspect `a`, `without`, position 0: ";
    in
    {
      test-a-key-of-no-aspect =
        said (refusals.unknownReference "gen-aspects: aspect `a`, `without`, position 0" "nowhere")
          { without = [ "nowhere" ]; };
      test-a-number = said "${at}a value of type int names no aspect. ${names}" { without = [ 1 ]; };
      test-content-written-in-place = said "${at}content written in place has no name. ${names}" {
        without = [ { classOne.k = 1; } ];
      };
      test-a-guard-written-in-place =
        said "${at}the function or guard written here is no declared aspect. ${names}"
          {
            without = [ (aspects.guard aspects.pred.always { }) ];
          };
      test-another-origin =
        said "${at}the reference names origin 'elsewhere', which this tree does not hold. ${names}"
          {
            without = [
              (aspects.keyRef {
                origin = [ "elsewhere" ];
                path = [ "x" ];
              })
            ];
          };
      test-a-reference-to-no-aspect = said "${at}no aspect is declared at 'nowhere'. ${names}" {
        without = [ (aspects.keyRef { path = [ "nowhere" ]; }) ];
      };
      test-a-scope-that-was-not-handed =
        said
          "gen-aspects.instancesFor: `cuts` names 'k', which `scopes` does not hand; what a scope cuts is written under that scope's own name."
          { env.cuts.k = [ "x" ]; };
      test-a-scope-names-no-aspect =
        said
          "gen-aspects.instancesFor (`cuts.h`): 'nowhere' is not a node of this tree; a cut is a `graphFacts` node id, as a member is (resolve a local key through `nodeIdOf`)."
          { env.cuts.h = [ "nowhere" ]; };
      test-an-inline-content-id-is-refused =
        said (inlineRefusal "gen-aspects.instancesFor (`cuts.h`)" 0 inline)
          {
            members = [ "c" ];
            env.cuts.h = [ inline ];
          };
      test-an-inline-content-id-beside-a-node-is-refused =
        said (inlineRefusal "gen-aspects.instancesFor (`cuts.h`)" 1 inline)
          {
            members = [ "c" ];
            env.cuts.h = [
              "x"
              inline
              inline
            ];
          };
      test-a-peers-inline-member-does-not-make-it-a-target =
        said (inlineRefusal "gen-aspects.instancesFor (`cuts.h`)" 0 inline)
          {
            members = [ "c" ];
            env.cuts = {
              h = [ inline ];
              k = throw "opened peer cuts";
            };
            peers.k = {
              members = [ inline ];
              sources = { };
            };
          };
      test-an-inline-member-is-only-a-target-at-the-root =
        said (inlineRefusal "gen-aspects.instancesFor (`cuts.h`, at 'c')" 0 inline)
          {
            members = [
              "c"
              inline
            ];
            env.cuts.h = {
              "" = [ inline ];
              c = [ inline ];
            };
          };
      test-a-nested-inline-content-id-is-refused =
        let
          id = builtins.head (builtins.filter (id: id != inline) inlineIds);
        in
        said (inlineRefusal "gen-aspects.instancesFor (`cuts.h`)" 0 id) {
          members = [ "c" ];
          env.cuts.h = [ id ];
        };
      test-a-misspelt-inline-id-is-unknown =
        said
          "gen-aspects.instancesFor (`cuts.h`): '${inline}!' is not a node of this tree; a cut is a `graphFacts` node id, as a member is (resolve a local key through `nodeIdOf`)."
          { env.cuts.h = [ "${inline}!" ]; };
      test-a-scopes-list-is-a-list =
        said "gen-aspects.instancesFor (`cuts.h`): must be a list of facts ids, not a string."
          { env.cuts.h = "x"; };
      # A place is checked by its name when the scope's map is read, whether anybody visits it or not.
      test-a-place-that-names-nothing = noPlace "aa";
      test-a-place-below-what-names-nothing = noPlace "aa/includes/0";
      test-a-place-below-the-scope = noPlace "/includes/0";
      test-a-place-with-a-short-instance-id = noPlace "aspect-instance:00";
      test-a-place-with-more-than-a-position = noPlace "a/includes/0x";
      test-a-place-at-another-key = noPlace "a/without/0";
      test-the-declaration-of-a-function = placed "'f' is the declaration of a function or a guard. A cut stands at its instances, each by its own id (`byNode.h.instantiates`)." "f";
      test-a-place-below-a-function = placed "'f/includes/0' is the declaration of a function or a guard. A cut stands at its instances, each by its own id (`byNode.h.instantiates`)." "f/includes/0";
      test-the-node-id-of-inline-content =
        let
          id = builtins.head (
            builtins.sort (a: b: builtins.stringLength a < builtins.stringLength b) inlineIds
          );
        in
        placed "'${id}' is the node id of inline content. Write its place by position: `c/includes/<i>`, `<i>` counted from 0 in the merged list." id;
      test-the-node-id-of-content-inside-content =
        let
          id = builtins.head (
            builtins.sort (a: b: builtins.stringLength a > builtins.stringLength b) inlineIds
          );
        in
        placed "'${id}' is the node id of inline content. Write its place by position: `c/includes/<i>/includes/<i>`, `<i>` counted from 0 in the merged list." id;
      test-a-position-the-element-does-not-have = placed "'a/includes/7' is no place of 'a': no inline content stands there." "a/includes/7";
      test-a-position-of-a-reference = placed "'a/includes/0' is no place of 'a': no inline content stands there." "a/includes/0";
      # a wrong name is said before any list is opened
      test-a-wrong-place-beside-a-list-that-throws =
        said
          "gen-aspects.instancesFor (`cuts.h`): 'aa' is no place of this tree. A place is `\"\"` for the scope itself, an aspect's id or an instance's id, with `/includes/<i>` for each level of inline content below it."
          {
            env.cuts.h = {
              "" = throw "opened";
              aa = throw "opened";
            };
          };
      test-a-place-lists-no-aspect =
        said
          "gen-aspects.instancesFor (`cuts.h`, at 'a'): 'nowhere' is not a node of this tree; a cut is a `graphFacts` node id, as a member is (resolve a local key through `nodeIdOf`)."
          { env.cuts.h.a = [ "nowhere" ]; };
      test-a-places-list-is-a-list =
        said "gen-aspects.instancesFor (`cuts.h`, at 'a'): must be a list of facts ids, not a string."
          { env.cuts.h.a = "x"; };
      test-cuts-is-a-set =
        said
          "gen-aspects.instancesFor: `cuts` must be an attrset `<scope> = [ <aspect id> ]` of what each scope does not visit, `{ }` when nothing is cut, not a list."
          { env.cuts = [ "x" ]; };
      test-cuts-left-out = said (refusals.missingField "gen-aspects.instancesFor" [
        "suppliers"
        "containment"
        "cuts"
      ] "cuts") { env = { }; };
      test-cuts-misspelt = said (refusals.missingField "gen-aspects.instancesFor" [
        "suppliers"
        "containment"
        "cuts"
      ] "cuts") { env.cust.h = [ "x" ]; };
      test-its-own-option = {
        expr = aspects.keyCategory {
          keySemantics.without = {
            category = "cut";
            option = { };
          };
        } "without";
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-aspects: keySemantics key 'without' is a cut and declares its own 'option'; a cut is always a list of references to aspects, so write `{ category = \"cut\"; }` alone";
        };
      };
    };

  # den-hoag-plm1h: `aspectsRoot(port) ∥ aspectsRoot(int)` merges and is met (den-hoag-rmxbx), so a
  # value `port` rejects is refused BY NAME at the value, naming the element option.
  flake.testsError.root-element-join-refusal.test-port-int-refuses-the-value =
    let
      rootWith = (aspects.aspectsRoot { keySemantics.a.category = "class"; }).functor.type;
      res = genMerge.evalModuleTree { } [
        { options.p = genMerge.mkOption { type = rootWith lib.types.port; }; }
        { options.p = genMerge.mkOption { type = rootWith lib.types.int; }; }
        { p.a = 70000; }
      ];
    in
    {
      expr = builtins.deepSeq res.config.p res.config.p;
      expectedError = {
        type = "ThrownError";
        msg = "^" + lib.escapeRegex "gen-merge: a definition for option `a' is not of type";
      };
    };

  # den-hoag-7gp66 P1/P2: the doors' shared checks, message pinned on the real path.
  flake.testsError.doors =
    let
      schema = aspects.mkAspectSchema { };
      unknown = door: accepted: exactly (refusals.unknownOption door accepted "notAnOption");
    in
    {
      # The `cnf` step (P2 L5): an unknown key is the shared check's refusal, naming the door and the
      # recognised set. A key the library no longer reads (`classes`, now a `keySemantics` entry of
      # category "class") is that same refusal, with no replacement text (den-hoag-c54n4).
      test-cnf-unknown-key = thrown (aspects.mkGuardVocab { notAnOption = 1; }) (
        unknown "gen-aspects.mkGuardVocab" aspects.cnfKeys
      );
      test-cnf-former-key-is-an-unknown-key = thrown (aspects.aspectsType { classes.nixos = { }; }) (
        exactly (refusals.unknownOption "gen-aspects.aspectsType" aspects.cnfKeys "classes")
      );
      # P3 row 33: the field's old name is the same plain refusal, never a retired-field text.
      test-cnf-old-node-kinds-name-is-an-unknown-key =
        thrown (aspects.keyCategory { entityKinds = null; } "nixos")
          (exactly (refusals.unknownOption "gen-aspects.keyCategory" aspects.cnfKeys "entityKinds"));
      # The firing record (P2 L5): a missing field is refused by name at its application.
      test-applyguardwith-missing-field =
        thrown
          ((aspects.mkGuardVocab { }).applyGuardWith {
            context = { };
            sources = { };
          })
          (
            exactly (refusals.missingField "gen-aspects.applyGuardWith" [ "context" "sources" "scope" ] "scope")
          );
      test-mk-aspect-option-unknown = thrown (schema.mkAspectOption { notAnOption = 1; }) (
        unknown "gen-aspects.mkAspectSchema.mkAspectOption" [ "providerPrefix" ]
      );
      test-mk-aspect-module-unknown = thrown (schema.mkAspectModule { notAnOption = 1; }) (
        unknown "gen-aspects.mkAspectSchema.mkAspectModule" [ "providerPrefix" ]
      );
    };

  # den-hoag-7gp66 P1: an include reference resolved by `prelude.identifierOf`, refused naming the door,
  # the aspect and the include position first.
  flake.testsError.includes-resolve =
    let
      tree =
        elems:
        mkSchemaEval {
          fixtureKeySemantics.nixos.category = "class";
          modules = [
            (
              { config, ... }:
              {
                config.aspects.lib.base.nixos.networking.domain = "b";
                config.aspects.app.includes = elems config;
              }
            )
          ];
        };
      read = elems: (aspects.graphFacts { } (tree elems).config.aspects).includesOf.app;
      door = "gen-aspects.includes (aspect 'app', include position 0)";
      notMember =
        h:
        exactly (
          refusals.unregisteredDeclaration door h [
            "app"
            "lib"
            "lib/base"
          ]
        );
      a = (tree (_: [ ])).config.aspects;
    in
    {
      # 6-c: a member re-keyed to spell another member.
      test-rekeyed-member = thrown (read (config: [ (config.aspects.lib.base // { key = "app"; }) ])) (
        notMember "app"
      );
      # gate C1: a stampless value naming a real member (handed to graphFacts directly — the include
      # element type re-mints the stamp from the value's own identity).
      test-stampless-real-member =
        thrown
          (aspects.graphFacts { } (
            a
            // {
              app = a.app // {
                includes = [ (removeAttrs a.lib.base [ "id_hash" ]) ];
              };
            }
          )).includesOf.app
          (notMember "lib/base");
      # A literal's `key` is a caller write of an identity input, refused by the type that writes it
      # (den-hoag-gywcg) before any registry lookup.
      test-key-naming-no-node = thrown (read (_: [ { key = "no/such"; } ])) (
        exactly "gen-aspects: the option `app.includes.\"[\\\"a:2\\\",\\\"aspects\\\",\\\"app\\\",\\\"includes\\\",0]\".key' is written by the aspect type; remove the definition."
      );
      test-bare-string-naming-nothing = thrown (read (_: [ "lib/bsae" ])) (
        exactly (refusals.unknownReference door "lib/bsae")
      );
    };

  # den-hoag-rc4mb: a member key `graphFacts` reads with an assumed type refuses naming the door, the
  # aspect, the include position where there is one, and the key.
  flake.testsError.member-key-type =
    let
      sites =
        m:
        (aspects.graphFacts { } {
          x = {
            name = "x";
          }
          // m;
        }).includeSitesOf;
      content = {
        key = "x/includes/0";
        meta.aspect-chain = [
          "x"
          "includes"
        ];
      };
      at0 = "gen-aspects.includes (aspect 'x', include position 0): ";
    in
    {
      test-includes-not-a-list = thrown (sites { includes = "notalist"; }) (
        exactly "gen-aspects.includes (aspect 'x'): 'includes' must be a list, not a string"
      );
      test-content-includes-not-a-list = thrown (sites {
        includes = [ (content // { includes = "notalist"; }) ];
      }) (exactly "${at0}'includes' must be a list, not a string");
      test-key-not-a-string = thrown (sites { includes = [ { key = 5; } ]; }) (
        exactly "${at0}'key' must be a string, not a int"
      );
      test-chain-not-a-list = thrown (sites {
        includes = [ (content // { meta.aspect-chain = "x/includes"; }) ];
      }) (exactly "${at0}'meta.aspect-chain' must be a list, not a string");
    };

  # An element of an `includes` list with a key nobody declared: the refusal names every such key, where the element
  # stands, what is declared there, and the ways out (`ci/tests/closed-keys-in-includes.nix` runs them).
  flake.testsError.closed-keys-in-includes =
    let
      cnf = {
        closedKeys = true;
        keySemantics.nixos.category = "class";
        nodeKinds = [ "host" ];
      };
      tree =
        includes:
        (mkSchemaEval (
          cnf
          // {
            fixtureKeySemantics = { };
            modules = [ { config.aspects.hem = { inherit includes; }; } ];
          }
        )).config.aspects;
      misspelt = {
        incude = [ ];
        whn = "x";
      };
      said =
        at: keys:
        exactly "gen-aspects: ${at}: undeclared aspect ${keys} (closed-key gate on). Declared keys: 'description', 'includes', 'meta', 'name', 'nixos'. Correct the spelling, declare the key in keySemantics, or list it in freeformKeys.";
      sites = includes: (aspects.graphFacts cnf (tree includes)).includeSitesOf.hem;
      source = genIdentity.hashIdentity "entity" [ "name" ] (_: "h");
      fired =
        includes:
        (aspects.instanceOf cnf { } {
          aspect = "hem";
          context.host = "h";
          sources.host = source;
        } (aspects.guard (aspects.pred.has "host") { inherit includes; })).entry.includes;
    in
    {
      test-in-a-plain-list =
        thrown
          (sites [
            { }
            misspelt
          ])
          (
            said "aspect `hem`, include element `[\"a:2\",\"aspects\",\"hem\",\"includes\",1]`" "keys 'incude', 'whn'"
          );
      test-in-a-plain-list-with-a-name =
        thrown
          (sites [
            {
              name = "p";
              __isPolicy = true;
            }
          ])
          (
            "^"
            + lib.escapeRegex "gen-aspects: aspect `hem`, include element `p@"
            + "[0-9]+:[0-9]+:[^`]*/tests-error[.]nix"
            + lib.escapeRegex "`: undeclared aspect key '__isPolicy' (closed-key gate on). Declared keys: 'description', 'includes', 'meta', 'name', 'nixos'. Correct the spelling, declare the key in keySemantics, or list it in freeformKeys."
            + "$"
          );
      test-in-a-fired-body = thrown (fired [
        { }
        { includes = [ { whn = "x"; } ]; }
      ]) (said "aspect `<guard>`, include position 1.0" "key 'whn'");
    };

  # den-hoag-661s2: the closed-key gate names the aspect beside the key, on both of its refusals.
  flake.testsError.closed-key-names-aspect =
    let
      gated =
        extra: body:
        (mkSchemaEval (
          {
            closedKeys = true;
            keySemantics.nixos.category = "class";
            modules = [ { config.aspects.hem = body; } ];
          }
          // extra
        )).config.aspects.hem;
    in
    {
      test-open-gate = thrown (gated { } { nixso.boot = { }; }).nixso (
        exactly "gen-aspects: aspect `hem`: undeclared aspect key 'nixso' (closed-key gate on; declare it in keySemantics or list it in freeformKeys)"
      );
      # An inline `includes` element is gated by the same submodule, and is named by its declaration:
      # its tree is evaluated at its declared position, so the segment is its declaration address
      # (the declaring module's anchor and the path to the element), never nixpkgs' `listOf` segment
      # `[definition n-entry m]`, which moves with module order.
      test-open-gate-include =
        thrown (builtins.head (gated { } { includes = [ { nixso.x = 1; } ]; }).includes).nixso
          (
            exactly "gen-aspects: aspect `hem.includes.[\"a:2\",\"aspects\",\"hem\",\"includes\",0]`: undeclared aspect key 'nixso' (closed-key gate on; declare it in keySemantics or list it in freeformKeys)"
          );
      test-recursive-gate = thrown (gated { recursiveClosed = true; } { ns.nixso = "x"; }).ns.nixso (
        exactly (
          "gen-aspects: aspect `hem.ns`: undeclared aspect key 'nixso' (value is not a nested aspect — a closed "
          + "aspect vocabulary admits an undeclared key only as a namespace attrset that recurses to a "
          + "declared class/channel/facet; a primitive/function/list value here is a typo or misplaced "
          + "content). Declare it in keySemantics, or nest it under a declared key."
        )
      );
      test-bare-module-include =
        thrown
          (builtins.head
            (mkSchemaEval {
              rejectBareModuleInclude = true;
              modules = [ { config.aspects.hem.includes = [ { imports = [ { } ]; } ]; } ];
            }).config.aspects.hem.includes
          )
          (
            exactly (
              "gen-aspects: includes element is a bare module ({ imports = [ … ]; }) with no aspect identity — "
              + "a class-content node included AS an aspect? An include must be an aspect (by value or fixpoint "
              + "ref), a keyRef, or a deferred fn/policy; `imports` is the module merge slot, never an aspect "
              + "content key."
            )
          );
    };

  # den-hoag-nwshf: a scalar or list at a freeform position whose enclosing aspect was itself reached
  # through the freeform slot is an orphan leaf, refused by name with its full key path, the declared
  # aspect it hangs below, and the declared class keys in full (no edit-distance suggestion). The
  # remedy names the extension route only where the type reads extensions.
  flake.testsError.orphan-leaf-names-path =
    let
      # Two classes and a channel: the message lists the class keys in full and only those.
      cnf.keySemantics = {
        nixos.category = "class";
        darwin.category = "class";
        welt.category = "channel";
      };
      at =
        body:
        (mkSchemaEval (
          cnf
          // {
            fixtureKeySemantics = { };
            modules = [ { config.aspects.hem = body; } ];
          }
        )).config.aspects.hem;
      # Composed from the cnf above, never restated, so the pin cannot drift from the fixture.
      classKeys = lib.concatStringsSep ", " (
        builtins.attrNames (lib.filterAttrs (_: e: e.category == "class") cnf.keySemantics)
      );
      declare =
        "Declare the key — a keySemantics class/channel/facet, or a schema extension "
        + "`schema.aspect.options.<key>` — or correct its spelling. Declared class keys: ${classKeys}.";
      # The include element's own segment, read from the library rather than restated, so the pin
      # cannot drift with gen-merge's naming of a list element (den-hoag-26thl).
      seg = (builtins.head (at { includes = [ { } ]; }).includes).name;
      show = genMerge.showOption;
      viaOption =
        (genMerge.evalModuleTree { } [
          { options.aspects = (aspects.mkAspectSchema cnf).mkAspectOption { }; }
          { config.aspects.hem.trim.x = 1; }
        ]).config.aspects.hem;
    in
    {
      test-names-the-class-keys = thrown (at { nixso.boot.enable = true; }).nixso.boot.enable (
        exactly (
          "gen-aspects: aspect `hem`: orphan leaf at `hem.nixso.boot.enable` (a value of type bool below "
          + "the undeclared key path `nixso.boot` is neither class content nor an aspect). "
          + declare
        )
      );
      test-list-leaf = thrown (at { trim.x = [ "a" ]; }).trim.x (
        exactly (
          "gen-aspects: aspect `hem`: orphan leaf at `hem.trim.x` (a value of type list below the "
          + "undeclared key path `trim` is neither class content nor an aspect). "
          + declare
        )
      );
      test-include-element-anchors =
        thrown (builtins.head (at { includes = [ { sub.x = 1; } ]; }).includes).sub.x
          (
            exactly (
              "gen-aspects: aspect `${
                show [
                  "hem"
                  "includes"
                  seg
                ]
              }`: orphan leaf at `${
                show [
                  "hem"
                  "includes"
                  seg
                  "sub"
                  "x"
                ]
              }` (a value of type int below the undeclared key path `sub` is neither class content "
              + "nor an aspect). "
              + declare
            )
          );
      test-option-door-names-keysemantics = thrown viaOption.trim.x (
        exactly (
          "gen-aspects: aspect `hem`: orphan leaf at `hem.trim.x` (a value of type int below the "
          + "undeclared key path `trim` is neither class content nor an aspect). Declare the key as a "
          + "keySemantics class/channel/facet (this aspect type reads no schema extension; "
          + "`mkAspectModule` threads them), or correct its spelling. Declared class keys: ${classKeys}."
        )
      );
    };

  # den-hoag-q17cc · a construction formal written at the kind entry's top level. Before the door each
  # evaluated at exit 0 and landed on EVERY aspect as a nested aspect, while the kind's own formal
  # stayed what the constructor fixed. Each cell reads the instance's key set, the read that used to
  # show the landed key, and never forces the landed value itself (it is self-similar).
  flake.testsError.construction-formal-refusals =
    let
      barKeysWith =
        entry:
        builtins.attrNames
          (mkSchemaEval {
            modules = [
              {
                config.schema.aspect = entry;
                config.aspects.bar = { };
              }
            ];
          }).config.aspects.bar;
    in
    {
      # G1 · a formal both libraries take: gen-schema's door answers, because its check wraps this
      # library's whole `mkType` result.
      test-shared-formal-gets-gen-schema-text =
        thrown (barKeysWith { keySemantics.darwin.category = "class"; })
          (
            "^"
            + lib.escapeRegex "gen-schema: kind 'aspect': declaration key 'keySemantics' is a construction formal of this schema"
          );

      # G2 · a formal only mkAspectSchema takes.
      test-cnf-formal-refuses-by-name = thrown (barKeysWith { providerPrefix = [ ]; }) (
        exactly "gen-aspects: kind 'aspect': declaration key 'providerPrefix' is an mkAspectSchema construction formal — it is fixed by `mkAspectSchema { providerPrefix = …; }`, and written on a kind entry it is not read as one; pass it there, or write `config.providerPrefix` for an instance field of that name, which a `closedKeys` schema must declare or list in `freeformKeys`"
      );

      # C2 on this path · a name gen-schema writes onto the kind value.
      test-published-name-refuses-on-this-path = thrown (barKeysWith { refs.forged = 1; }) (
        "^"
        + lib.escapeRegex "gen-schema: kind 'aspect': declaration key 'refs' is a name gen-schema writes onto the kind value"
      );

      # G7 · a collection named for a cnf formal.
      test-collection-named-for-a-formal-is-reserved =
        thrown
          (builtins.attrNames
            (mkSchemaEval {
              collections.providerPrefix.default = [ ];
              modules = [ { config.schema.aspect = { }; } ];
            }).config.schema.aspect
          )
          (
            exactly "gen-aspects: mkAspectSchema: collection 'providerPrefix' is reserved — it is an mkAspectSchema construction formal"
          );

      # den-hoag-erq8j G5 · a collection named for a key the aspect kind value writes. Before the
      # refusal the native module replaced it, and its value was lost without a word.
      test-collection-named-for-a-written-key-is-reserved =
        thrown
          (builtins.attrNames
            (mkSchemaEval {
              collections.__defsModule.default = "COLLECTION";
              modules = [ { config.schema.aspect = { }; } ];
            }).config.schema.aspect
          )
          (
            exactly "gen-aspects: mkAspectSchema: collection '__defsModule' is reserved — the aspect kind value writes it"
          );
    };

  # den-hoag-erq8j · a keySemantics key naming a structural option of the aspect type, and a
  # keySemantics that is no attrset, refused by name at WHNF of the entry point.
  flake.testsError.keysemantics-door = {
    test-structural-key-names-the-collision =
      thrown (aspects.mkAspectSchema { keySemantics.meta.category = "channel"; })
        (
          exactly "gen-aspects: keySemantics key 'meta' names a structural option of the aspect type (name, description, key, id_hash, meta, includes); a keySemantics entry declares a key beside them, never over one."
        );
    # den-hoag-jbddy · a name the module engine owns in every aspect's option tree.
    test-engine-key-module-names-the-collision =
      thrown (aspects.mkAspectSchema { keySemantics._module.category = "channel"; })
        (
          exactly "gen-aspects: keySemantics key '_module' names a key the module engine owns in every aspect's option tree (_freeformOptions, _module); a keySemantics entry declares a key beside them, never over one."
        );
    test-engine-key-freeform-options-names-the-collision =
      thrown (aspects.mkAspectSchema { keySemantics._freeformOptions.category = "channel"; })
        (
          exactly "gen-aspects: keySemantics key '_freeformOptions' names a key the module engine owns in every aspect's option tree (_freeformOptions, _module); a keySemantics entry declares a key beside them, never over one."
        );
    # The rendered set IS the aspect's option tree less the structural six, computed, not spelled.
    test-engine-keys-render-the-aspect-shape =
      let
        shape = builtins.filter (n: !(builtins.elem n aspects.structuralKeys)) (
          builtins.attrNames ((aspects.aspectSubmodule cnfInternals.cnfDefaults).getSubOptions [ ])
        );
      in
      thrown (aspects.mkAspectSchema { keySemantics._module.category = "channel"; }) (
        exactly "gen-aspects: keySemantics key '_module' names a key the module engine owns in every aspect's option tree (${builtins.concatStringsSep ", " shape}); a keySemantics entry declares a key beside them, never over one."
      );
    test-non-attrset-names-its-type = thrown (aspects.mkAspectSchema { keySemantics = [ ]; }) (
      exactly "gen-aspects: cnf.keySemantics must be an attrset of keySemantics entries keyed by the aspect key each declares; received: list."
    );
  };

  # ★ THE SAME NAMES IN A MODULE THE KIND ENTRY IMPORTS (den-hoag-8x97u). `mkType` marks the instance
  # modules it builds with gen-merge's `__reservedKeys` (`cnfKeys` ∪ gen-schema's `entryReservation`),
  # so the collector refuses the name with its owner's text and the module's attribution. Before the
  # door each read below listed the name among `aspects.bar`'s keys. Every read is SHALLOW, the key
  # list only: a deep force of the landed value at RED does not terminate under a 12G cap. The
  # controls, forced first: an imported declared option, and the same functor def importing one,
  # both compose 7.
  flake.testsError.imports-route-refusals =
    let
      int0 = genMerge.mkOption {
        type = genMerge.types.int;
        default = 0;
      };
      barWith =
        entry:
        (mkSchemaEval {
          modules = [
            {
              config.schema.aspect = entry;
              config.aspects.bar = { };
            }
          ];
        }).config.aspects.bar;
      functorDef = imported: { __functor = _: _: { imports = imported; }; };
      controls =
        (barWith {
          options.priority = int0;
          imports = [ { priority = 7; } ];
        }).priority == 7
        &&
          (barWith (functorDef [
            { options.priority = int0; }
            { priority = 7; }
          ])).priority == 7;
      owned = text: {
        type = "ThrownError";
        msg = "^" + lib.escapeRegex text + " [(]module `[^']*'[)]$";
      };
      cnfText =
        f:
        "gen-aspects: kind 'aspect': declaration key '${f}' is an mkAspectSchema construction formal, written in a module this kind entry imports — it is fixed by `mkAspectSchema { ${f} = …; }`, and written there it is not read as one; pass it there, or write `config.${f}` for an instance field of that name, which a `closedKeys` schema must declare or list in `freeformKeys`";
      # gen-schema's refusal, by its identifying sentence: the guidance after it is gen-schema's to
      # reword, and the module suffix is this library's.
      foreign = sentence: {
        type = "ThrownError";
        msg = "^" + lib.escapeRegex sentence + ".* [(]module `[^']*'[)]$";
      };
      cellWith = expectedError: entry: {
        expr =
          assert controls;
          builtins.attrNames (barWith entry);
        inherit expectedError;
      };
      cell = entry: text: cellWith (owned text) entry;
    in
    {
      # A cnf formal through a function module, read after gen-merge applies it.
      test-cnf-formal-through-function-module = cell {
        imports = [ ({ ... }: { closedKeys = true; }) ];
      } (cnfText "closedKeys");

      # A gen-schema formal through `imports`: gen-schema's text wins on the shared name.
      test-shared-formal-through-imports-gets-gen-schema-text =
        cellWith
          (foreign "gen-schema: kind 'aspect': declaration key 'keySemantics' is a construction formal of this schema, written in a module this kind entry imports")
          { imports = [ { keySemantics.darwin.category = "class"; } ]; };

      # A cnf formal through a whole-module `mkIf`, read after push-down.
      test-cnf-formal-through-mkif = cell {
        imports = [ (genMerge.mkIf true { providerPrefix = [ "x" ]; }) ];
      } (cnfText "providerPrefix");

      # A def carrying its own `__reservedKeys` beside an imports-route formal does not void the
      # reservation: the wrapper's record is read first (den-hoag-r05lc, record-first precedence).
      # The forged marker with an ordinary import is read as before (the cell's control).
      test-def-forging-its-own-reservation-still-refuses-by-name = {
        expr =
          assert controls;
          assert
            (barWith {
              __reservedKeys.names = { };
              options.priority = int0;
              imports = [ { priority = 7; } ];
            }).priority == 7;
          builtins.attrNames (barWith {
            __reservedKeys.names = { };
            imports = [ { providerPrefix = [ "x" ]; } ];
          });
        expectedError = owned (cnfText "providerPrefix");
      };

      # Over a gen-merge that does not read a functor module's record, the reservation would be
      # dropped silently; a kind whose entry imports a module refuses by name, naming the protocol it
      # requires (den-hoag-r05lc).
      test-gen-merge-without-the-record-carrier-refused-by-name =
        let
          withoutRecord = genMerge // {
            moduleSyntax = removeAttrs genMerge.moduleSyntax [ "functorRecord" ];
          };
          oldAspects = import ../lib {
            inherit prelude;
            merge = withoutRecord;
            schema = genSchema;
            identity = genIdentity;
            algebra = genAlgebra;
          };
          schema = oldAspects.mkAspectSchema { keySemantics.classOne.category = "class"; };
        in
        {
          expr =
            assert controls;
            builtins.attrNames
              (genMerge.evalModuleTree { } [
                { options.schema = schema.schemaOption; }
                (schema.mkAspectModule { })
                {
                  config.schema.aspect = {
                    options.priority = int0;
                    imports = [ { options.weight = int0; } ];
                  };
                  config.aspects.bar = { };
                }
              ]).config.aspects.bar;
          expectedError = {
            type = "ThrownError";
            msg = exactly "gen-aspects: kind 'aspect' reserves its construction formals in every module its entry imports, on the record of the module it wraps each definition in (`__reservedKeys'), and the gen-merge it is evaluated with does not read that record (its `moduleSyntax.functorRecord' does not list `__reservedKeys'). gen-aspects requires a gen-merge reading the reservation off a functor module's record; update the gen-merge input gen-aspects is built with.";
          };
        };

      # A FUNCTOR kind entry def importing a cnf formal: the def is wrapped, since its applied result
      # would drop an in-place marker. Its default-branch twin is gen-schema's function-def cell.
      test-functor-def-imports-route-formal-refuses = cell (functorDef [ { closedKeys = true; } ]) (
        cnfText "closedKeys"
      );
    };

  # The instance mint's doors (lib/instance.nix; den-hoag-0cmbt spec §2.5, cells I-6 and I-7). Each is a
  # catchable throw naming `instanceOf`. The spec gate's C3, a source refused by its kind tag, retired
  # with den-hoag-fkkzk: the mint now admits every identity-shaped source (ci/tests/source-door.nix).
  flake.testsError.instance-doors =
    let
      entity = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
      t = (genAlgebra.term genIdentity.hashIdentity).term;
      p = aspects.guard (aspects.pred.has "host") {
        description = t.concat [
          (t.lit "p-")
          (t.readCtx "host" [ ])
        ];
      };
      # reads `host` and `extra`, so `extra` with no source is the I-6 refusal
      bare = aspects.guard (aspects.pred.all [
        (aspects.pred.has "host")
        (aspects.pred.has "extra")
      ]) { description = t.readCtx "extra" [ ]; };
      mint =
        value: context: sources:
        aspects.instanceOf { } { } {
          aspect = "A";
          inherit context;
          inherit sources;
        } value;
      at = msg: exactly "gen-aspects.instanceOf: aspect `A` ${msg}";
      # a cnf that declares a set (`nodeKinds`), so a guard checked under it is not one checked under `{ }`
      oneSetCnf = {
        nodeKinds = [ "host" ];
        keySemantics.classOne.category = "class";
      };
    in
    {
      # RED (without the door): `attempt to call something which is not a function but a set`, uncatchable.
      test-not-parametric = thrown (mint { description = "s"; } { } { }) (
        at "is not parametric: it is not a guard record or carrier, so it has no instances."
      );
      # A first-order guard, alone or as a carrier's fragment, receives the coordinates it READS
      # (den-hoag-lwbb1, design Section 3's instance rule, answering 0cmbt O1), so a read with no
      # source is refused by the I-6 door. RED (without the derived reads): the lone record aborts as
      # above, uncatchably.
      test-guard-record = thrown (mint (gv.vocab.whenEq [ "host" ] "h1" { }) { host = "h1"; } { }) (
        at "reads formal(s) `host` with no known supplier; the sources map carries: ."
      );
      test-carrier-record-fragment = thrown (mint
        (carrier (
          gv.vocab.whenEq [ "host" ] "h1" {
            description = "a";
          }
        ))
        { host = "h1"; }
        { }
      ) (at "reads formal(s) `host` with no known supplier; the sources map carries: .");
      # den-hoag-ftmcn: a carrier's fragments are checked under the declared set of the cnf that built
      # them, so a mint under another cnf refuses with the firing's one-declared-set text, and it does
      # so at the mint: a read of the instance's formals alone refuses, as the firing would. RED (the
      # fragment read without the judgement, ftmcn-f1-v0): the formals are served, `{ host = <identity>; }`.
      # The same-cnf twins mint (ci/tests/instances.nix `test-*-same-cnf-formals`).
      test-carrier-foreign-cnf-formals =
        thrown
          (mint ((aspects.aspectType oneSetCnf).merge
            [ "n" ]
            [
              {
                file = "<a>";
                value = aspects.guard (aspects.pred.has "host") { description = "a"; };
              }
              {
                file = "<b>";
                value = aspects.guard (aspects.pred.has "host") { description = "b"; };
              }
            ]
          ) { host = "h1"; } { host = entity "h1"; }).formals
          (
            exactly "gen-aspects.guard: aspect `n`: one-declared-set: this guard was checked under the declared set [\"host\",\"class\",\"tags\"] and is fired under null; a guard is checked and resolved under ONE set, the framework's (fire it through the vocabulary of the cnf that placed it)."
          );
      # The same judgement for a lone guard already checked under another declared set (a placed guard),
      # which `checkGuardIn` passes as it is. This closes a serve PRE-EXISTING on 6357d57d. RED (without the
      # mint's judgement, on 6357d57d and on ftmcn-f1-v0 alike): the formals are served,
      # `{ host = <identity>; }`.
      test-lone-foreign-cnf-formals =
        thrown
          (mint ((aspects.aspectType oneSetCnf).merge
            [ "n" ]
            [
              {
                file = "<a>";
                value = aspects.guard (aspects.pred.has "host") { description = "a"; };
              }
            ]
          ) { host = "h1"; } { host = entity "h1"; }).formals
          (
            exactly "gen-aspects.guard: aspect `n`: one-declared-set: this guard was checked under the declared set [\"host\",\"class\",\"tags\"] and is fired under null; a guard is checked and resolved under ONE set, the framework's (fire it through the vocabulary of the cnf that placed it)."
          );
      # A carrier value of one aspect type placed as a definition of another splices its checked fragments
      # in whole, so one carrier holds fragments of two declared sets. Minted under the splicing cnf, the
      # spliced fragment refuses on a formals read. This closes a serve PRE-EXISTING on 6357d57d (its
      # re-check passed under the splicing cnf's vocabulary). RED (on 6357d57d and on ftmcn-f1-v0 alike):
      # the formals are served. The uniform control mints
      # (ci/tests/instances.nix `test-carrier-uniform-under-splicing-cnf-formals`).
      test-carrier-spliced-foreign-fragment-formals =
        let
          one = d: aspects.guard (aspects.pred.has "host") { description = d; };
          spliceCnf = {
            nodeKinds = [
              "host"
              "env"
            ];
            keySemantics.classOne.category = "class";
          };
          spliced =
            (aspects.aspectType oneSetCnf).merge
              [ "n" ]
              [
                {
                  file = "<a>";
                  value = one "a";
                }
                {
                  file = "<b>";
                  value = one "b";
                }
              ];
        in
        thrown
          (aspects.instanceOf spliceCnf { }
            {
              aspect = "A";
              context.host = "h1";
              sources.host = entity "h1";
            }
            (
              (aspects.aspectType spliceCnf).merge
                [ "n" ]
                [
                  {
                    file = "<s>";
                    value = spliced;
                  }
                  {
                    file = "<z>";
                    value = one "z";
                  }
                ]
            )
          ).formals
          (
            exactly "gen-aspects.guard: aspect `n`: one-declared-set: this guard was checked under the declared set [\"host\",\"class\",\"tags\"] and is fired under [\"host\",\"env\",\"class\",\"tags\"]; a guard is checked and resolved under ONE set, the framework's (fire it through the vocabulary of the cnf that placed it)."
          );
      # The same splice behind a HEAD fragment of the minting cnf: the judgement is per fragment, so a
      # fragment after the head is judged too. RED (a judgement of the head fragment alone, the gate's
      # `Vpc`; and on 6357d57d and ftmcn-f1-v0): the formals are served. The uniform control mints
      # (ci/tests/instances.nix `test-carrier-uniform-under-splicing-cnf-formals`).
      test-carrier-spliced-behind-head-formals =
        let
          one = d: aspects.guard (aspects.pred.has "host") { description = d; };
          spliceCnf = {
            nodeKinds = [
              "host"
              "env"
            ];
            keySemantics.classOne.category = "class";
          };
          spliced =
            (aspects.aspectType oneSetCnf).merge
              [ "n" ]
              [
                {
                  file = "<a>";
                  value = one "a";
                }
                {
                  file = "<b>";
                  value = one "b";
                }
              ];
        in
        thrown
          (aspects.instanceOf spliceCnf { }
            {
              aspect = "A";
              context.host = "h1";
              sources.host = entity "h1";
            }
            (
              (aspects.aspectType spliceCnf).merge
                [ "n" ]
                [
                  {
                    file = "<z>";
                    value = one "z";
                  }
                  {
                    file = "<s>";
                    value = spliced;
                  }
                ]
            )
          ).formals
          (
            exactly "gen-aspects.guard: aspect `n`: one-declared-set: this guard was checked under the declared set [\"host\",\"class\",\"tags\"] and is fired under [\"host\",\"env\",\"class\",\"tags\"]; a guard is checked and resolved under ONE set, the framework's (fire it through the vocabulary of the cnf that placed it)."
          );
      # I-6. RED (without the door): `attribute 'extra' missing`, uncatchable.
      test-no-supplier = thrown (mint bare
        {
          host = "h1";
          extra = "x";
        }
        { host = entity "h1"; }
      ) (at "reads formal(s) `extra` with no known supplier; the sources map carries: host.");
      # I-7. RED (without the door): `expected a list but found null`, uncatchable, in the kind check that
      # reads the shape this door establishes.
      test-value-as-source = thrown (mint p { host = "h1"; } { host = "h1"; }) (
        at "was handed a source for formal(s) `host` that is not an identity (`<kind>:<sha256>`); hand the identity of the entity or argument binding that supplied it, never its value."
      );
      # The argument record and its field types. RED (without the doors): the extra field and the
      # non-string `aspect` are admitted silently and the cell's empty context refuses at the
      # derived-reads door instead; string `sources` aborts `expected a set but found a string`, uncatchably.
      # P2 L5 (Q2 (A)): the pre-P2 one-record call is refused at the options step, naming its first
      # field; `scope` given on the record instead of the options is refused naming the options step
      # (G10). An extra field on the record itself is admitted (R5, `ci/tests/doors.nix`).
      test-old-one-record-shape = thrown (aspects.instanceOf { } {
        aspect = "A";
        value = p;
        context = { };
        sources = { };
      }) (exactly (refusals.unknownOption "gen-aspects.instanceOf" [ "scope" ] "aspect"));
      test-scope-on-the-record = thrown (aspects.instanceOf { } { } {
        aspect = "A";
        context = { };
        sources = { };
        scope = { };
      }) (exactly (refusals.guardedField "gen-aspects.instanceOf" "gen-aspects.instanceOf" "scope"));
      test-record-missing-field =
        thrown
          (aspects.instanceOf { } { } {
            aspect = "A";
            context = { };
          })
          (
            exactly (refusals.missingField "gen-aspects.instanceOf" [ "aspect" "context" "sources" ] "sources")
          );
      test-aspect-not-string =
        thrown
          (aspects.instanceOf { } { } {
            aspect = { };
            context = { };
            sources = { };
          } p)
          (
            exactly "gen-aspects.instanceOf: `aspect` must be the aspect's identity, a string; received: set."
          );
      test-sources-not-attrs = thrown (mint p { host = "h1"; } "h1") (
        at "was handed sources of type string; sources map each context key to the identity that supplied it."
      );
      # den-hoag-ohvjc: `scope` is an instance's `scope`. RED (without the door): `//` aborts `expected a
      # set but found a string` inside the firing, naming no door.
      test-scope-not-attrs =
        thrown
          (aspects.instanceOf { } { scope = "s"; } {
            aspect = "A";
            context = {
              host = "h1";
            };
            sources = {
              host = entity "h1";
            };
          } p)
          (
            at "was handed a scope of type string; a scope is an instance's `scope`, closures keyed by nested registration identifiers."
          );
    };

  # A function written at a class key, inside an instance, that reads an argument nothing supplies: the refusal
  # names the argument read, the class key, the aspect and the node (den-hoag-m4ows; the answers are
  # `ci/tests/class-module-argument.nix`). `the-argument-read` lacks two and reads the second. RED (one identity
  # for a host's and a user's absent argument): `at-a-user` names the node 'h'.
  flake.testsError.class-module-argument =
    let
      fixture = import ./fixtures/class-content.nix {
        inherit
          aspects
          genAlgebra
          genIdentity
          genMerge
          mkSchemaEval
          ;
      };
      refusal =
        n: k: fn: extra:
        thrown
          (fixture.run (
            {
              fns.part = { host, ... }: { includes = [ (fixture.atClass fn) ]; };
            }
            // extra
          )).content.${n}.marks
          (
            exactly "gen-aspects.instancesFor (node '${n}'): class-argument-absent: aspect `part` writes a function at class key `classOne` that takes `${k}`, which nothing supplies there. Supply `${k}` at the node or above it, give the argument a default, or write the function in `includes`, where a part whose argument nothing supplies gives nothing."
          );
      readsEnv = { env, config, ... }: { marks = [ env ]; };
      siblingRefusal =
        part:
        thrown
          (fixture.run {
            fns = { inherit part; };
            extraNodes.vm = {
              key = "vm";
              parent = "h";
            };
            nodeKinds = [
              "cluster"
              "host"
              "user"
              "vm"
            ];
          }).content.h.marks
          (
            exactly "gen-aspects.instancesFor (node 'h'): class-kinds-separated: aspect `part` writes a function at class key `classOne` that takes `user`, `vm`, and no entity below holds them together: entities of these kinds stand beside each other there. Write one function for each kind, or mark a name that is an argument `false` in `cnf.nodeKinds`."
          );
    in
    {
      test-plain-class-reads-without-a-supplier =
        thrown
          (fixture.run {
            fns.part = fixture.atClass (
              {
                user,
                env,
                config,
                ...
              }:
              {
                marks = [ "${user}-${env}" ];
              }
            );
          }).content.h.marks
          (
            exactly "gen-aspects.instancesFor (node 'h'): class-argument-absent: aspect `part` writes a function at class key `classOne` that takes `env`, which nothing supplies there. Supply `env` at the node or above it, give the argument a default, or write the function in `includes`, where a part whose argument nothing supplies gives nothing."
          );
      test-plain-class-reads-at-the-asking-host =
        thrown
          (fixture.run {
            fns.part = fixture.atClass (
              {
                user,
                env,
                config,
                ...
              }:
              {
                marks = [ "${user}-${env}" ];
              }
            );
            env.ann = "A";
          }).content.h.marks
          (
            exactly "gen-aspects.instancesFor (node 'h'): class-argument-absent: aspect `part` writes a function at class key `classOne` that takes `env`, which nothing supplies there. Supply `env` at the node or above it, give the argument a default, or write the function in `includes`, where a part whose argument nothing supplies gives nothing."
          );
      test-at-the-host = refusal "h" "env" readsEnv { };
      test-at-a-user = refusal "ann" "env" readsEnv { };
      test-the-argument-read =
        refusal "h" "guest"
          (
            {
              env,
              guest,
              config,
              ...
            }:
            {
              marks = [ guest ];
            }
          )
          {
            nodeKinds = {
              cluster = true;
              host = true;
              user = true;
              guest = false;
              env = false;
            };
          };
      test-beside-an-entity-held-below = refusal "h" "env" (
        {
          user,
          env,
          config,
          ...
        }:
        {
          marks = [ env ];
        }
      ) { };
      test-sibling-kinds = siblingRefusal (fixture.atClass ({ user, vm, ... }: { marks = [ "k" ]; }));
      test-sibling-kinds-in-a-function = siblingRefusal (
        { host, ... }: {
          includes = [ (fixture.atClass ({ user, vm, ... }: { marks = [ user ]; })) ];
        }
      );
    };

  # The instance relation's doors (lib/instance.nix `instancesFor`; den-hoag-0cmbt spec §2.6, the C1
  # revision gate's C-B, and R-10). Each is a catchable throw naming `instancesFor`, and the node.
  flake.testsError.instance-relation-doors =
    let
      entity = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
      tree = {
        p = aspects.guard (aspects.pred.has "host") {
          description = (genAlgebra.term genIdentity.hashIdentity).term.readCtx "host" [ ];
        };
        w = {
          name = "w";
          includes = [ "p" ];
        };
      };
      sup = {
        ${entity "h1"}.host = "h1";
        ${entity "u1"}.user = "u1";
      };
      ok = {
        members = [ "w" ];
        sources.host = entity "h1";
      };
      relC =
        suppliers: containment: scope:
        aspects.instancesFor { } tree {
          inherit suppliers;
          inherit containment;
          cuts = { };
        } { a = scope; };
      relWith = suppliers: relC suppliers { };
      rel = relWith sup;
      at = msg: exactly "gen-aspects.instancesFor (node 'a'): ${msg}";
      # The containment doors (den-hoag-8g2rn §2.6): h1 ⊃ u1.
      rec0 = parent: key: x: {
        inherit parent key;
        identity = entity x;
        marked = false;
        bindings = { };
      };
      cont = {
        h1 = rec0 null "host" "h1";
        u1 = rec0 "h1" "user" "u1";
      };
      supC = sup // {
        ${entity "kx"}.user = "kx";
        ${entity "kf"}.flavor = "kf";
        ${entity "kf2"}.flavor = "kf2";
      };
      relCont = c: relC supC c ok;
      atE = x: msg: exactly "gen-aspects.instancesFor (containment '${x}'): ${msg}";
      repeated =
        k: y: z:
        "entity key `${k}` is bound by '${y}' and again by its ancestor '${z}'; an entity key is bound once along containment (an argument binding re-declared there shadows).";
      # The source door (den-hoag-fkkzk arm (d)): `p`'s node id, and a vertex of this relation. The
      # tree is PLACED, since an unchecked first-order guard has no identity to be a member by.
      placed = (mkSchemaEval { modules = [ { config.aspects = tree; } ]; }).config.aspects;
      pid = aspects.aspectId [ ] (aspects.graphFacts { } placed).nodeData.p;
      vid = builtins.head (
        builtins.attrNames
          (aspects.instancesFor { } placed {
            suppliers = sup;
            containment = { };
            cuts = { };
          } { a = ok; }).vertices
      );
      ownRefused =
        src:
        thrown
          (aspects.instancesFor { } placed
            {
              suppliers = sup // {
                ${src}.host = "h2";
              };
              containment = { };
              cuts = { };
            }
            {
              a = ok;
              b = ok // {
                sources.host = src;
              };
            }
          )
          (
            exactly (
              "gen-aspects.instancesFor: aspect `${pid}` was handed, for formal(s) `host`, the identity of "
              + "a node of this relation's own graph, which supplies no argument; hand the identity of the "
              + "entity or argument binding that supplied it. An instance's reaching node is an edge, never "
              + "a formal's source."
            )
          );
      unsupplied =
        k:
        "key(s) '${k}' name a source that `suppliers` holds no value for under that key; a context value is supplied as `suppliers.<source>.<key>`, never beside the scope.";
      nodeDoor = import ./node-door.nix { inherit aspects genIdentity; };
      clash = at "binds `env` to another source than the containment coordinate of an entity it binds; a node reads its entities' coordinates, and a binding is overridden only on a containment record, where it shadows.";
    in
    builtins.mapAttrs (_: result: thrown result clash) nodeDoor.refused
    // {
      test-node-source-poison-is-live = thrown (nodeDoor.run "agpu" "poison" "ann") (
        exactly "forced env"
      );
      # The previous surface's call (scopes in the input's place) names the missing field.
      test-input-missing-suppliers = thrown (aspects.instancesFor { } tree { containment = { }; }) (
        exactly (
          refusals.missingField "gen-aspects.instancesFor" [ "suppliers" "containment" "cuts" ] "suppliers"
        )
      );
      test-suppliers-not-attrs = thrown (relWith [ ] ok) (
        exactly "gen-aspects.instancesFor: `suppliers` must be an attrset `<source identity>.<key> = <value>`, not a list."
      );
      test-scopes-not-attrs = thrown (aspects.instancesFor { } tree
        {
          suppliers = sup;
          containment = { };
          cuts = { };
        }
        [ ]
      ) (exactly "gen-aspects.instancesFor: `scopes` must be an attrset of node scopes, not a list.");
      # C-B. RED (without the door): `attribute '<member>' missing`, uncatchable.
      test-member-not-a-node = thrown (rel (ok // { members = [ "absent" ]; })) (
        at "member 'absent' is not a node of this tree; a member is a `graphFacts` node id (resolve a local key through `nodeIdOf`)."
      );
      test-member-not-a-string = thrown (rel (ok // { members = [ 1 ]; })) (
        at "member of type int is not a node of this tree; a member is a `graphFacts` node id (resolve a local key through `nodeIdOf`)."
      );
      test-members-not-a-list = thrown (rel (ok // { members = "w"; })) (
        at "`members` must be a list of facts ids, not a string."
      );
      test-scope-missing-sources = thrown (rel (removeAttrs ok [ "sources" ])) (
        exactly (
          refusals.missingField "gen-aspects.instancesFor (node 'a')" [ "members" "sources" ] "sources"
        )
      );
      test-scope-lookup-conflict = thrown (relWith (sup // { ${entity "h2"}.host = "h2"; }) (
        ok
        // {
          lookup.host = entity "h2";
        }
      )) (at "`lookup` and `sources` disagree on `host`.");
      test-scope-malformed-lookup = thrown (rel (ok // { lookup = [ ]; })) (
        at "`lookup` must be an attrset mapping each context key to its supplier's identity, not a list."
      );
      test-scope-lookup-unsupplied = thrown (rel (ok // { lookup.user = entity "missing"; })) (
        at (unsupplied "user")
      );
      test-scope-unknown-field = thrown (rel (ok // { extra = 1; })) (
        exactly (
          refusals.unknownOption "gen-aspects.instancesFor (node 'a')" [
            "members"
            "sources"
            "lookup"
          ] "extra"
        )
      );
      # R-10. The retired per-tuple `context` refuses through the closed-field door, with no tombstone.
      # RED (at bcc1329): `context` is accepted beside `sources`.
      test-scope-context-retired = thrown (rel (ok // { context.host = "h1"; })) (
        exactly (
          refusals.unknownOption "gen-aspects.instancesFor (node 'a')" [
            "members"
            "sources"
            "lookup"
          ] "context"
        )
      );
      # R-10. The supplier door: a source with no `suppliers` entry, an entry lacking the key, and a
      # source that is not a string, each named. RED (the door removed): an uncatchable missing attribute.
      test-source-not-supplied = thrown (rel (ok // { sources.host = entity "h9"; })) (
        at (unsupplied "host")
      );
      test-source-lacks-key = thrown (rel (ok // { sources.host = entity "u1"; })) (
        at (unsupplied "host")
      );
      test-source-not-a-string = thrown (rel (ok // { sources.host = 1; })) (at (unsupplied "host"));
      # RED (the membership check removed): each mints at rc 0.
      test-source-own-node-id = ownRefused pid;
      test-source-own-vertex-id = ownRefused vid;
      # den-hoag-8g2rn §2.6. The retired per-scope `descendants` refuses through the closed-field door
      # (LEGACY). A handed transitive view beside `containment` is an extra field of the open
      # `{ suppliers; containment; }` record since den-hoag-7gp66 P2 L5, admitted (R5's stated price).
      test-scope-descendants-retired = thrown (rel (ok // { descendants = [ ]; })) (
        exactly (
          refusals.unknownOption "gen-aspects.instancesFor (node 'a')" [
            "members"
            "sources"
            "lookup"
          ] "descendants"
        )
      );
      # OMIT: `containment` is required (`{ }` when there is none).
      test-containment-missing = thrown (aspects.instancesFor { } tree { suppliers = sup; }) (
        exactly (
          refusals.missingField "gen-aspects.instancesFor" [ "suppliers" "containment" "cuts" ] "containment"
        )
      );
      test-containment-not-attrs = thrown (relCont [ ]) (
        exactly "gen-aspects.instancesFor: `containment` must be an attrset `<identifier> = { parent; key; identity; marked; bindings; }`, not a list."
      );
      # BADREC: the record is exactly its five fields, each of its type.
      test-containment-record-missing-bindings =
        thrown (relCont (cont // { u1 = removeAttrs cont.u1 [ "bindings" ]; }))
          (
            exactly (
              refusals.missingField "gen-aspects.instancesFor (containment 'u1')" [
                "parent"
                "key"
                "identity"
                "marked"
                "bindings"
              ] "bindings"
            )
          );
      test-containment-record-unknown-field =
        thrown
          (relCont (
            cont
            // {
              u1 = cont.u1 // {
                extra = 1;
              };
            }
          ))
          (
            exactly (
              refusals.unknownOption "gen-aspects.instancesFor (containment 'u1')" [
                "parent"
                "key"
                "identity"
                "marked"
                "bindings"
              ] "extra"
            )
          );
      test-containment-key-not-a-string = thrown (relCont (
        cont
        // {
          u1 = cont.u1 // {
            key = 1;
          };
        }
      )) (atE "u1" "`key` must be the coordinate the entity binds, a string, not a int.");
      test-containment-bindings-not-attrs =
        thrown
          (relCont (
            cont
            // {
              u1 = cont.u1 // {
                bindings = [ ];
              };
            }
          ))
          (
            atE "u1" "`bindings` must be an attrset `<key> = <source>` of the argument bindings declared at this entity, not a list."
          );
      test-containment-marked-not-bool = thrown (relCont (
        cont
        // {
          u1 = cont.u1 // {
            marked = "yes";
          };
        }
      )) (atE "u1" "`marked` must be a bool, not a string.");
      # DANGLING and CYCLE.
      test-containment-dangling-parent = thrown (relCont (
        cont
        // {
          u1 = cont.u1 // {
            parent = "h9";
          };
        }
      )) (atE "u1" "`parent` must be null (a root) or the identifier of an entity of `containment`.");
      test-containment-cycle = thrown (relCont (
        cont
        // {
          h1 = cont.h1 // {
            parent = "u1";
          };
        }
      )) (atE "h1" "its parent chain is a cycle through 'h1'; containment is a forest.");
      # REPKEY: an entity key bound twice along a chain, in both directions (an ancestor's argument
      # binding named like a descendant's entity key too), and in a subtree no node reaches (the door's
      # totality, gate C2). RED (the fold checking only the entity's own key): `-arg` admits; (the
      # chains forced only where a neighbourhood reads them, v1.1): `-unreached` admits.
      test-containment-repeated-entity-key = thrown (relCont (cont // { h2 = rec0 "h1" "host" "h2"; })) (
        atE "h2" (repeated "host" "h2" "h1")
      );
      test-containment-repeated-entity-key-arg = thrown (relCont (
        cont
        // {
          h1 = cont.h1 // {
            bindings.user = entity "kx";
          };
        }
      )) (atE "u1" (repeated "user" "u1" "h1"));
      test-containment-repeated-entity-key-unreached = thrown (relC
        (
          supC
          // {
            ${entity "h3"}.host = "h3";
            ${entity "h4"}.host = "h4";
          }
        )
        (
          cont
          // {
            h3 = rec0 null "host" "h3";
            h4 = rec0 "h3" "host" "h4";
          }
        )
        ok
      ) (atE "h4" (repeated "host" "h4" "h3"));
      # A containment entity's coordinate naming a source `suppliers` lacks refuses at every call,
      # reached or not (gate C2). RED (v1.1): admitted while no neighbourhood reads u9.
      test-containment-coordinate-not-supplied-unreached = thrown (relCont (
        cont
        // {
          u9 = rec0 "h9" "user" "u9" // {
            parent = null;
          };
        }
      )) (atE "u9" (unsupplied "user"));
      # ALIAS-dupid and SELFKEY (P1).
      test-containment-one-identity-two-identifiers = thrown (relCont (cont // { u1b = cont.u1; })) (
        exactly "gen-aspects.instancesFor: containment entities 'u1', 'u1b' carry one identity; an entity has one identifier."
      );
      # ... with no node scope at all too. RED (v1.1, the identity index forced only by a node's
      # tuple): admitted.
      test-containment-one-identity-two-identifiers-no-scope =
        thrown
          (aspects.instancesFor { } tree {
            suppliers = supC;
            containment = cont // {
              x1 = rec0 null "host" "q";
              x2 = rec0 null "host" "q";
            };
            cuts = { };
          } { })
          (
            exactly "gen-aspects.instancesFor: containment entities 'x1', 'x2' carry one identity; an entity has one identifier."
          );
      test-containment-keyed-by-identity =
        thrown
          (relCont {
            ${entity "h1"} = rec0 null "host" "h1";
          })
          (
            atE (entity "h1") "is keyed by its own identity; key it by the entity's identifier, which orders siblings (an identity is a hash, and no order may depend on it, ADR-0016 r5)."
          );
      # MISKEY: a node binding an entity under another key than its own.
      test-node-binds-entity-under-another-key = thrown (relC
        (
          supC
          // {
            ${entity "u1"} = {
              user = "u1";
              host = "u1h";
            };
          }
        )
        cont
        (ok // { sources.host = entity "u1"; })
      ) (at "binds `host` to containment entity 'u1', whose key is `user`.");
      # PLANT-node: a descendant rebinding an entity key the node binds to another source.
      test-node-descendant-rebinds =
        thrown
          (relC supC cont (
            ok
            // {
              sources = {
                host = entity "h1";
                user = entity "kx";
              };
            }
          ))
          (
            at "a descendant of the tuple binds `user` to another source than the tuple does; a descendant extends its ancestor's bindings and never rebinds one."
          );
      # THE NODE DOOR (gate C3): a node binding an argument against the coordinate of an entity it binds;
      # the override belongs on the containment record, where it shadows. RED (v1.1, no node door):
      # admitted at rc 0 whenever no member fans out.
      test-node-overrides-an-inherited-binding =
        thrown
          (relC supC
            (
              cont
              // {
                h1 = cont.h1 // {
                  bindings.flavor = entity "kf";
                };
              }
            )
            (
              ok
              // {
                sources = {
                  host = entity "h1";
                  user = entity "u1";
                  flavor = entity "kf2";
                };
              }
            )
          )
          (
            at "binds `flavor` to another source than the containment coordinate of an entity it binds; a node reads its entities' coordinates, and a binding is overridden only on a containment record, where it shadows."
          );
    };

  # First-order guards (den-hoag-lwbb1 unit 2, specs/2026-10-02-gen-aspects-first-order-guards-spec-v1.md
  # §3a's message parity): each refusal of the declaration check, of the door's totality and of the
  # declared set, by its whole text. The value plane's `first-order-guards` cells assert that each is
  # CATCHABLE; these assert what it SAYS.
  flake.testsError.first-order-guards =
    let
      T = genAlgebra.term genIdentity.hashIdentity;
      t = T.term;
      src = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
      place =
        cnf: defs:
        (mkSchemaEval (
          cnf
          // {
            keySemantics.nixos.category = "class";
            modules = [ { config.aspects = defs; } ];
          }
        )).config.aspects;
      rid =
        (T.refId {
          declared = {
            site = "outer";
            reads = [ "thimble" ];
          };
        }).right;
      nid =
        (T.refId {
          nested = {
            outer = rid;
            sources.thimble = src "p";
            position = [
              "includes"
              0
            ];
            reads = [ ];
          };
        }).right;
      dn = aspects.guard (aspects.pred.has "thimble") (t.ref rid);
      go =
        door:
        (aspects.instanceOf { ref = door; } { } {
          aspect = "x";
          context = {
            thimble = "p";
          };
          sources = {
            thimble = src "p";
          };
        } dn).entry;
      self = aspects.guard aspects.pred.always { sub = self; };
      door =
        msg:
        exactly "gen-aspects: cnf.ref must be null or the framework's door, a function of `{ id; context; sources; captured; }`; ${msg}.";
      shape =
        msg:
        exactly "gen-aspects.guard: aspect `<guard>`: door-result-shape: the door (`cnf.ref`) answered ${rid} with ${msg}; a door answers `{ right = { output; scope; }; }`, its scope keyed by nested registration identifiers (gen-algebra `refId`) each naming the position of a guard in `output`.";
      kinds =
        got:
        exactly "gen-aspects: cnf.nodeKinds must be null, a list of coordinate names (strings), or an attrset marking each declared coordinate `true` when it is a node kind; received: ${got}.";
    in
    {
      test-guard-depth = thrown (aspects.aspectKey (place { } { s = self; }).s) (
        exactly "gen-aspects.guard: aspect `s`, the guard nested 256 deep at `sub`: guard-depth: the guard body nests deeper than 256 levels at `sub`; a body that deep is almost always CYCLIC (a guard whose body holds itself, or an attrset containing itself). Pass a finite, acyclic body."
      );
      test-door-not-a-function = thrown (go "x") (door "received: string");
      # den-hoag-s1ua7 / den-hoag-3nr2o: a refusal-shaped body that gen-algebra's `isRefusal` takes
      # refuses by its code even with no witness; another library's refusal value refuses with the plain
      # plane's text (den-hoag-3sk7j); a hand-spelled term record refuses by name.
      test-body-refusal-without-witness = thrown (gv.applyGuard { }
        (place { } {
          d = aspects.guard aspects.pred.always { l.left.code = "x"; };
        }).d
      ) (exactly "gen-aspects.guard: aspect `d`: x: {}");
      test-body-failure-list =
        thrown
          (gv.applyGuard { }
            (place { } {
              d = aspects.guard aspects.pred.always { l.left = [ { message = "m"; } ]; };
            }).d
          )
          (
            exactly "gen-aspects.guard: aspect `d`: a refusal value reached an aspect position: an Either refusal carrying a failure list (`{ left = [ failure … ]; }`, gen-types / gen-schema `runValidators`, gen-algebra `collectErrors`), not an aspect. A call that returns its refusals as values refused, and its result was placed here unread; read the refusal where it was returned. Its message: m. A context closure crosses the gen-rules door: declare the aspect through the framework's surface, so that gen-rules' lowering turns the closure into a door node, or write it as a guard term."
          );
      test-body-hand-spelled-term =
        thrown
          (gv.applyGuard { }
            (place { } {
              d = aspects.guard aspects.pred.always {
                x = {
                  __bodyTerm = "Lit";
                  value = 1;
                };
              };
            }).d
          )
          (
            exactly "gen-aspects.guard: aspect `d`: term-not-constructed: {\"former\":\"Lit\",\"remedy\":\"a term is built by the formers (`term.lit`, `term.attrs`, ...), which mint it; a record that spells `__bodyTerm` by hand is not a term\"}"
          );
      # A guard record requires `condition` and `body` and is otherwise open (R5). A record with no
      # `condition`, including one that spells some other key where the condition belongs, is
      # refused by name and catchably, where it used to abort on `attribute 'condition' missing`
      # (ADR-0025 item 1). A key beside a present `condition` is admitted (`ci/tests/guard.nix`).
      test-a-guard-record-without-condition-is-refused-by-name =
        thrown
          (aspects.applyGuard { class = "nixos"; } {
            __guard = true;
            body.x = 1;
          })
          (
            exactly (
              refusals.missingField "gen-aspects.guard: aspect `<guard>`" [ "condition" "body" ] "condition"
            )
          );
      test-a-guard-record-with-pred-for-condition-is-refused-by-name =
        thrown
          (aspects.applyGuard { class = "nixos"; } {
            __guard = true;
            pred = aspects.pred.class "nixos";
            body.x = 1;
          })
          (
            exactly (
              refusals.missingField "gen-aspects.guard: aspect `<guard>`" [ "condition" "body" ] "condition"
            )
          );
      test-door-functor-not-a-function = thrown (go { __functor = 5; }) (
        door "received: a set whose `__functor` is of type int, not a function"
      );
      test-door-functor-forgot-its-argument =
        thrown
          (go {
            __functor = self: {
              right = {
                output = { };
                scope = { };
              };
            };
          })
          (
            door "received: a functor whose `__functor` returns a value of type set, not a function; a functor door is `self: { id, context, sources, captured, ... }: …`"
          );
      test-door-formals-omit = thrown (go ({ id }: { })) (
        door "its formals omit `context`, `sources`, `captured` and take no `...`, so the call would be refused"
      );
      # den-hoag-gtwxg U2a: the pattern is read by `prelude.patternOf`, so an empty set pattern is a
      # set pattern naming none of the four fields. RED at gen-aspects 70d554e: admitted, and the
      # resolver's call then aborted past `tryEval` (`called with unexpected argument`).
      test-door-empty-set-pattern = thrown (go ({ }: { })) (
        door "its formals omit `id`, `context`, `sources`, `captured` and take no `...`, so the call would be refused"
      );
      # Gate C1: a functor is read at the lambda its `__functor` returns, which is what the call
      # applies; its published `__functionArgs` is a claim the call never checks.
      test-door-functor-published-formals-are-not-read =
        thrown
          (go {
            __functor = self: { id }: id;
            __functionArgs = {
              id = false;
              context = false;
              sources = false;
              captured = false;
            };
          })
          (
            door "its formals omit `context`, `sources`, `captured` and take no `...`, so the call would be refused"
          );
      # gen-prelude reads a pattern past any length of `@`-name (den-hoag-590wt), so a door whose
      # 1100-character name pushes its head past prelude's prefix is admitted by its pattern, and it
      # meets this library's own refusal of its answer (`{ }` is no `Either`) when it fires.
      test-door-long-name-is-read-and-its-answer-refused = thrown (go (
        import (
          builtins.toFile "long-name.nix" "${
            builtins.concatStringsSep "" (builtins.genList (_: "x") 1100)
          }@{ id, context, sources, captured }: { }"
        )
      )) ("^" + lib.escapeRegex "gen-aspects.guard: aspect `<guard>`: ref-result-shape: " + ".*$");
      test-door-formals-foreign = thrown (go (
        {
          id,
          context,
          sources,
          captured,
          extra,
        }:
        { }
      )) (door "it requires `extra`, which the call never supplies");
      # An answer that is no `Either` is gen-algebra's resolver's refusal, rendered at the guard; only a
      # `right` off the record shape is this door's `door-result-shape`.
      test-door-answer-not-an-either =
        thrown
          (go (_: {
            output = { };
            scope = { };
          }))
          (exactly "gen-aspects.guard: aspect `<guard>`: ref-result-shape: ${builtins.toJSON { id = rid; }}");
      test-door-right-int = thrown (go (_: {
        right = 5;
      })) (shape "a `right` that is not { output; scope; } (got int)");
      test-door-scope-key = thrown (go (_: {
        right = {
          output = { };
          scope.nope = null;
        };
      })) (shape "a scope key that is not a nested registration identifier: nope");
      # den-hoag-gxh0f: an over-length nested registration id (> maxIdLength = 8192 bytes) is
      # diagnosed in the existing `located` / `problems` path through `shape`, naming the nest depth,
      # byte length, byte limit, and remedy without adding a pass on success or reordering an earlier
      # malformed scope key; an over-length non-nested key keeps the existing malformed-key message.
      test-door-overlength-nested-id-names-nest-depth =
        let
          longNested =
            "{\"nested\":{\"outer\":\""
            + builtins.concatStringsSep "" (builtins.genList (_: "a") 8200)
            + "\"}}";
        in
        thrown
          (go (_: {
            right = {
              output = { };
              scope.${longNested} = null;
            };
          }))
          (
            shape "a nested registration identifier at nest depth 1 of ${toString (builtins.stringLength longNested)} bytes, exceeding the 8192-byte identifier limit (flatten the nested functions or split the inner function into a separate aspect)"
          );
      test-door-ninth-nested-function-names-depth-8 =
        let
          longNested =
            "{\"nested\":{\"outer\":\""
            + builtins.concatStringsSep "" (builtins.genList (_: "a") 8200)
            + "\"}}";
          mkNested =
            k:
            (T.refId {
              nested = {
                outer =
                  (T.refId {
                    declared = {
                      site = "s${toString k}";
                      reads = [ ];
                    };
                  }).right;
                sources.thimble = src "p";
                position = [
                  "includes"
                  0
                ];
                reads = [ ];
              };
            }).right;
          chainIds = builtins.genList mkNested 7;
          stepAt =
            i:
            let
              nextId = if i < 7 then builtins.elemAt chainIds i else longNested;
            in
            {
              right = {
                output.includes = [ (aspects.guard aspects.pred.always (t.ref nextId)) ];
                scope.${nextId} = { };
              };
            };
          indexOf =
            id:
            let
              found = builtins.filter (i: builtins.elemAt chainIds i == id) (builtins.genList (i: i) 7);
            in
            if id == rid then 0 else (builtins.head found) + 1;
        in
        thrown (go ({ id, ... }: stepAt (indexOf id))) (
          let
            lastId = builtins.elemAt chainIds 6;
            shortLast =
              if builtins.stringLength lastId > 120 then builtins.substring 0 120 lastId + "…" else lastId;
          in
          exactly "gen-aspects.guard: aspect `<guard>`: door-result-shape: the door (`cnf.ref`) answered ${shortLast} with a nested registration identifier at nest depth 8 of ${toString (builtins.stringLength longNested)} bytes, exceeding the 8192-byte identifier limit (flatten the nested functions or split the inner function into a separate aspect); a door answers `{ right = { output; scope; }; }`, its scope keyed by nested registration identifiers (gen-algebra `refId`) each naming the position of a guard in `output`."
        );
      test-door-earlier-bad-key-keeps-order-ahead-of-later-overlength =
        let
          longNested =
            "{\"nested\":{\"outer\":\""
            + builtins.concatStringsSep "" (builtins.genList (_: "a") 8200)
            + "\"}}";
        in
        thrown (go (_: {
          right = {
            output = { };
            scope = {
              "0-bad" = null;
              ${longNested} = null;
            };
          };
        })) (shape "a scope key that is not a nested registration identifier: 0-bad");
      test-door-overlength-non-nested-key-stays-shape =
        let
          longGarbage = builtins.concatStringsSep "" (builtins.genList (_: "x") 8200);
          shortGarbage = builtins.substring 0 120 longGarbage + "…";
        in
        thrown (go (_: {
          right = {
            output = { };
            scope.${longGarbage} = null;
          };
        })) (shape "a scope key that is not a nested registration identifier: ${shortGarbage}");
      test-door-scope-position-absent = thrown (go (_: {
        right = {
          output = { };
          scope.${nid} = null;
        };
      })) (shape "a scope position [\"includes\",0] that `output` does not hold");
      test-door-scope-position-not-a-guard = thrown (go (_: {
        right = {
          output.includes = [ "plain" ];
          scope.${nid} = null;
        };
      })) (shape "a scope position [\"includes\",0] that holds a string, not a guard");
      test-ref-id-domain =
        thrown (place { } { d = aspects.guard aspects.pred.always (t.ref "{\"declared\":{\"site\":"); }).d
          (
            exactly "gen-aspects.guard: aspect `d`: ref-id-domain: a door registration reference's identifier is outside refId's grammar (or longer than 8192 characters), so it cannot be read back: {\"declared\":{\"site\":; build it with gen-algebra's `refId`."
          );
      test-node-kinds-list-witness = thrown (place {
        nodeKinds = [
          "a"
          1
        ];
      } { }) (kinds "a list holding a value of type int");
      test-node-kinds-attrset-witness = thrown (place { nodeKinds.a = "yes"; } { }) (
        kinds "an attrset whose value at `a` is of type string"
      );
      test-node-kinds-string-witness = thrown (place { nodeKinds = "host"; } { }) (kinds "string");
      test-module-fn-self-returning-at-aspect =
        thrown
          (place { } {
            n =
              let
                m = { lib, ... }: m;
              in
              m;
          }).n.description
          (
            "^"
            + lib.escapeRegex "gen-merge: module `<unknown-file>' is a function whose result is lambda, not an attribute set"
          );
      test-closure-body-remedy =
        thrown (place { } { g = aspects.guard aspects.pred.always (ctx: { }); }).g
          (
            exactly "gen-aspects.guard: aspect `g`: term-function: {\"remedy\":\"a closure is not a term\"}. A guard body is data: module content belongs under a class key. A context closure crosses the gen-rules door: declare the aspect through the framework's surface, or write the body as a guard term (`guard (pred.has <coordinate>) <body>`)."
          );
      # den-hoag-egkyp: a closure below an aspect key is checked in its key's frame, so the refusal names the key.
      test-closure-at-field-names-key =
        thrown (place { } { g = aspects.guard aspects.pred.always { f = ctx: { }; }; }).g
          (
            exactly "gen-aspects.guard: aspect `g`: term-function: {\"key\":\"f\",\"remedy\":\"a function is admitted only in a declared module slot; write a term, or declare the closure through the framework's surface\"}. A guard body is data: module content belongs under a class key. A context closure crosses the gen-rules door: declare the aspect through the framework's surface, or write the body as a guard term (`guard (pred.has <coordinate>) <body>`)."
          );
    };

  # den-hoag-1cw8z: a guard term holding a value that throws is refused catchably and by name, wherever the
  # guard is checked (ADR-0025 item 1). gen-algebra refuses the literal as `lit-payload-throws` with
  # `message = null`, since `tryEval` keeps no thrown text; the renderer reads `message` only where it is a
  # string, so the refusal names the aspect and the failing value's path inside its literal. Each cell is
  # `thrown`, so it asserts the throw is catchable (`ThrownError`) as well as its whole text. RED mutants:
  # render reading `l.witness.message or (…)` interpolates the null, an uncatchable coercion error, and every
  # cell fails; toFragment naming `d.loc or [ "<guard-carrier>" ]` names `<guard-carrier>` in the two
  # carrier cells. The same refusal through the gen-rules door is gen-rules' to pin (its unused-aspect cell).
  flake.testsError.guard-term-throwing-literal =
    let
      place =
        defs:
        (mkSchemaEval {
          nodeKinds = [ "host" ];
          keySemantics.nixos.category = "class";
          modules = map (d: { config.aspects.ed = d; }) defs;
        }).config.aspects;
      gvh = aspects.mkGuardVocab {
        nodeKinds = [ "host" ];
        keySemantics.nixos.category = "class";
      };
      fire = gvh.applyGuard { host.name = "igloo"; };
      body = {
        nixos.x = 1;
      };
      eqName = v: aspects.pred.eq [ "host" "name" ] v;
      gT = v: aspects.guard (eqName v) body;
      fails =
        at: p:
        exactly "gen-aspects.guard: ${at}: lit-payload-throws: a value in this guard's term fails when it is read (at its literal path ${p}); Nix keeps only that it failed, not its message, so the value itself must be corrected";
    in
    {
      test-lone-guard = thrown (fire (place [ (gT (throw "T")) ]).ed) (fails "aspect `ed`" "[]");
      test-throwing-value-deep-in-the-literal = thrown (fire
        (place [
          (gT {
            a = [
              1
              (throw "T")
            ];
          })
        ]).ed
      ) (fails "aspect `ed`" ''["a","1"]'');
      test-carrier-fragment = thrown (fire
        (place [
          { nixos.p = 1; }
          (gT (throw "T"))
        ]).ed
      ) (fails "aspect `ed`" "[]");
      test-nested-key = thrown (fire (place [ { sub = gT (throw "T"); } ]).ed.sub) (
        fails "aspect `ed.sub`" "[]"
      );
      test-nested-carrier = thrown (fire
        (place [
          { sub.nixos.p = 1; }
          { sub = gT (throw "T"); }
        ]).ed.sub
      ) (fails "aspect `ed.sub`" "[]");
      # The literal is an operand of `all`; its path is still inside the literal.
      test-inside-all = thrown (fire
        (place [
          (aspects.guard (aspects.pred.all [
            (aspects.pred.has "host")
            (eqName (throw "T"))
          ]) body)
        ]).ed
      ) (fails "aspect `ed`" "[]");
      # A raw record has no position, so the refusal keeps the `<guard>` placeholder.
      test-raw-guard-record = thrown (fire (gT (throw "T"))) (fails "aspect `<guard>`" "[]");
      # A guard chain collapses before the check that refuses here.
      test-guard-chain = thrown (fire
        (place [ (aspects.guard (aspects.pred.has "host") (gT (throw "T"))) ]).ed
      ) (fails "aspect `ed`" "[]");
    };

  # den-hoag-o1sh3: a checked guard is returned as it is, never checked again, so a `//` copy that writes a
  # plain body over a placed guard's term (`config.aspects.g // { body = …; }`) reached its firing with no
  # term and aborted past `tryEval` (`attribute '__bodyTerm' missing`, ADR-0025 item 1). It is refused by
  # name, catchably. The original's body holds a nested guard, so its firing resolves the term rather than
  # serving plain data. RED mutant: drop the `body-not-a-term` branch in `fireScopedAt`, and the abort returns.
  flake.testsError.guard-copy-body-not-a-term.test-a-plain-body-written-over-a-checked-guard-is-refused =
    let
      cnf = {
        nodeKinds = [ "host" ];
        keySemantics.nixos.category = "class";
      };
      tree =
        (mkSchemaEval (
          cnf
          // {
            modules = [
              {
                config.aspects.g = aspects.guard (aspects.pred.eq [ "host" "name" ] "igloo") {
                  nixos.x = 1;
                  sub = aspects.guard (aspects.pred.has "host") { nixos.z = 1; };
                };
              }
              (
                { config, ... }:
                {
                  config.aspects.h = config.aspects.g // {
                    body = {
                      nixos.y = 2;
                    };
                  };
                }
              )
            ];
          }
        )).config.aspects;
    in
    thrown ((aspects.mkGuardVocab cnf).applyGuard { host.name = "igloo"; } tree.h) (
      exactly "gen-aspects.guard: aspect `h`: body-not-a-term: this guard was checked, but its body is not a guard term: it was written over after the check (a `//` copy of a placed guard), and a checked guard is never checked again. Build a new guard instead: `guard <condition> <body>`."
    );

  flake.testsError.guard-copy-instance =
    let
      inherit (import ./fixtures/guard-copy.nix { inherit aspects genIdentity mkSchemaEval; }) read;
      at =
        name:
        exactly "gen-aspects.guard: aspect `${name}`: body-not-a-term: this guard was checked, but its body is not a guard term: it was written over after the check (a `//` copy of a placed guard), and a checked guard is never checked again. Build a new guard instead: `guard <condition> <body>`.";
    in
    {
      test-direct = thrown (read "direct" { nixos.y = 2; }) (at "h");
      test-carrier = thrown (read "carrier" null) (at "h");
      test-nested = thrown (read "nested" (_: { })) (at "h.sub");
      test-target = thrown (read "target" [ ]) (at "d");
      test-placed = thrown (read "placed" null) (at ''h.includes.["a:3","aspects","h","includes",0]'');
    };

  # Stage 2b, the message (spec §2.10 [v1 G-C4], §3a): every site that refuses a context closure names
  # the gen-rules door and the guard-term remedy. The structure
  # half (that each refusal is catchable, beside its admitted control) is `ci/tests` `closure-door`.
  flake.testsError.closure-door =
    let
      place =
        defsList:
        (mkSchemaEval {
          keySemantics.nixos.category = "class";
          modules = map (d: { config.aspects = d; }) defsList;
        }).config.aspects;
      bare =
        loc:
        exactly (
          "gen-aspects: aspect `${loc}`: a context closure reached a gen-aspects-typed position. gen-aspects "
          + "holds first-order guards only; a closure crosses the gen-rules door. Declare the aspect through the "
          + "framework's surface, so that gen-rules' lowering turns the closure into a door node, or write it as a "
          + "guard term (`guard (pred.has <coordinate>) <body>`). If the closure sits in the result of a module "
          + "function written at an aspect position (`{ config, ... }: { includes = [ ({ thimble, ... }: …) ]; }`), the "
          + "lowering reaches it only where the framework mounts gen-rules' registration table inside the aspect "
          + "submodule (`cnf.aspectModules`); "
          + "without that mount the closure arrives here unlowered. A closure that reads none of the module function's "
          + "arguments can also be written beside the function instead of inside it."
        );
    in
    {
      test-bare-closure-at-aspect = thrown (place [ { x = { thimble, ... }: { }; } ]).x (bare "x");
      test-closure-in-includes =
        thrown (place [ { x.includes = [ ({ host, ... }: { }) ]; } ]).x.includes
          (bare "x.includes.[definition 1-entry 1]");
      test-closure-multidef =
        thrown
          (place [
            { x.description = "a"; }
            { x = { thimble, ... }: { }; }
          ]).x
          (bare "x");
      # alhfc gate X1: the closure inside an aspect-position module function's result. The message says
      # what happened to it and recommends no route for that shape (an open owner reading).
      test-closure-inside-module-fn-result =
        thrown (place [ { x = { config, ... }: { includes = [ ({ host, ... }: { }) ]; }; } ]).x.includes
          (bare "x.includes.[definition 1-entry 1]");
      # den-hoag-20yyg: an undeclared namespace class key holding a module function (e.g. a class
      # module taking a class-specific argument like `osConfig` outside `cnf.moduleArgs`) names the
      # undeclared key and the schema declaration that admits it.
      test-undeclared-namespace-class-key-names-key-and-declaration =
        thrown (place [ { foo.bar.extra = { osConfig, ... }: { }; } ]).foo.bar.extra
          (
            exactly (
              "gen-aspects: aspect `foo.bar.extra`: a context closure reached a gen-aspects-typed position. gen-aspects "
              + "holds first-order guards only; a closure crosses the gen-rules door. Declare the aspect through the "
              + "framework's surface, so that gen-rules' lowering turns the closure into a door node, or write it as a "
              + "guard term (`guard (pred.has <coordinate>) <body>`). If the closure sits in the result of a module "
              + "function written at an aspect position (`{ config, ... }: { includes = [ ({ thimble, ... }: …) ]; }`), the "
              + "lowering reaches it only where the framework mounts gen-rules' registration table inside the aspect "
              + "submodule (`cnf.aspectModules`); "
              + "without that mount the closure arrives here unlowered. A closure that reads none of the module function's "
              + "arguments can also be written beside the function instead of inside it."
              + " If `extra` is an undeclared class key holding a module function, declare `extra` in the aspect schema (`cnf.keySemantics.extra.category = \"class\"`)."
            )
          );
      test-closure-guard-body =
        thrown (place [ { g = aspects.guard aspects.pred.always ({ host, ... }: { }); } ]).g
          (
            exactly "gen-aspects.guard: aspect `g`: term-function: {\"remedy\":\"a closure is not a term\"}. A guard body is data: module content belongs under a class key. A context closure crosses the gen-rules door: declare the aspect through the framework's surface, or write the body as a guard term (`guard (pred.has <coordinate>) <body>`)."
          );
      test-applyguard-closure = thrown (aspects.applyGuard { host = "h"; } ({ host, ... }: { })) (
        exactly "gen-aspects.guard: applyGuard: a context closure was handed where a guard record belongs. gen-aspects holds first-order guards only; a closure crosses the gen-rules door. Declare the aspect through the framework's surface, or write it as a guard term (`guard (pred.has <coordinate>) <body>`)."
      );
      test-defer-include-resolution-retired =
        thrown
          (mkSchemaEval {
            deferIncludeResolution = true;
            modules = [ ];
          }).config.aspects
          (
            exactly (
              refusals.unknownOption "gen-aspects.mkAspectSchema" aspects.cnfKeys "deferIncludeResolution"
            )
          );
    };

  # den-hoag-ywlww: two firing definitions of one parametric aspect that disagree on a scalar are
  # refused by name at the carrier's discharge, as nixpkgs refuses the same two definitions. They
  # read one value at rc 0 before (`mergeDefaultOption`'s `//` fold).
  flake.testsError.guard-carrier-conflict.test-conflicting-scalar-refused =
    let
      always = gv.vocab.always;
      eval = mkSchemaEval {
        modules = [
          { config.aspects.dup = always { description = "a"; }; }
          { config.aspects.dup = always { description = "b"; }; }
        ];
      };
    in
    thrown (gv.applyGuard { } eval.config.aspects.dup) (
      "^" + lib.escapeRegex "gen-merge: the option `dup.description' has conflicting definitions:"
    );
  # den-hoag-bgeum (spec §3a A3, gate C1): an instance's member that refuses is refused at its own
  # read, named by aspect AND field; a context-free include element that refuses at the declaration
  # is named by aspect and include position, though nothing instantiates the declaration. The
  # structure halves are `ci/tests` `instantiation-edge`.
  flake.testsError.instantiation-edge =
    let
      t = (genAlgebra.term genIdentity.hashIdentity).term;
      g = aspects.guard;
      has = aspects.pred.has;
      # `k` holding `elem` at its static `includes`, and the read that forces its classification.
      staticTerm =
        elem:
        (aspects.graphFacts { } (
          (mkSchemaEval { modules = [ { config.aspects.k.includes = [ elem ]; } ]; }).config.aspects
        )).includeSitesOf.k;
      tree =
        (mkSchemaEval {
          modules = [
            {
              config.aspects = {
                lazy = g (has "host") {
                  fine = "fine";
                  bad = t.readCtx "host" [ "deep" ];
                };
                neverFires = g (has "user") { includes = [ (t.concat [ (t.lit 1) ]) ]; };
              };
            }
          ];
        }).config.aspects;
      src = "entity:" + builtins.hashString "sha256" "h1";
      r =
        aspects.instancesFor { } tree
          {
            suppliers = {
              ${src}.host = "h1";
            };
            containment = { };
            cuts = { };
          }
          {
            n = {
              members = [ "lazy" ];
              sources.host = src;
            };
          };
    in
    {
      test-member-refuses-by-field = thrown r.vertices.${builtins.head r.reaches.n.lazy}.entry.bad (
        "^" + lib.escapeRegex "gen-aspects.guard: aspect `lazy`, field `bad`: projection-path-missing: "
      );
      # P1: the TOP former decides the code. `ReadCtx` and `Default` are `unsafe-read`; every other former
      # is `static-term`, whose message claims nothing about what the term reads (`readFrom` reads a
      # source, a `concat` may hold a context read), and neither message is the other's.
      test-static-term-at-include-refuses-by-name = thrown (staticTerm (t.readCtx "host" [ ])) (
        "^"
        + lib.escapeRegex "gen-aspects.guard: aspect `k`, include position 0, a static declaration: unsafe-read: the include position holds a ReadCtx term, and a static declaration has no condition covering a context read (`always` covers nothing); declare the aspect parametrically, `guard (pred.has <coordinate>) { includes = [ … ]; }`, or name the aspect to include"
      );
      test-static-default-refuses-as-unsafe-read =
        thrown (staticTerm (t.default "host" [ ] (t.lit "d")))
          (
            "^"
            + lib.escapeRegex "gen-aspects.guard: aspect `k`, include position 0, a static declaration: unsafe-read: the include position holds a Default term"
          );
      test-static-lit-refuses-as-static-term = thrown (staticTerm (t.lit "c")) (
        "^"
        + lib.escapeRegex "gen-aspects.guard: aspect `k`, include position 0, a static declaration: static-term: the include position holds a Lit term; only static content is admitted at a static include position; declare the aspect parametrically, `guard (pred.has <coordinate>) { includes = [ … ]; }`, or name the aspect to include"
      );
      test-static-read-from-refuses-as-static-term = thrown (staticTerm (t.readFrom "src" [ ])) (
        "^"
        + lib.escapeRegex "gen-aspects.guard: aspect `k`, include position 0, a static declaration: static-term: the include position holds a ReadFrom term"
      );
      test-static-reading-concat-refuses-as-static-term =
        thrown
          (staticTerm (
            t.concat [
              (t.lit "a")
              (t.readCtx "host" [ ])
            ]
          ))
          (
            "^"
            + lib.escapeRegex "gen-aspects.guard: aspect `k`, include position 0, a static declaration: static-term: the include position holds a Concat term"
          );
      test-static-term-in-carrier-refuses-by-name =
        thrown
          (aspects.graphFacts { } (
            (mkSchemaEval {
              modules = [
                { config.aspects.k = g (has "host") { includes = [ (t.readCtx "host" [ ]) ]; }; }
                { config.aspects.k.includes = [ (t.lit "s2") ]; }
              ];
            }).config.aspects
          )).includeSitesOf.k
          (
            "^"
            + lib.escapeRegex "gen-aspects.guard: aspect `k`, include position 0, a static declaration: static-term: the include position holds a Lit term"
          );
      test-declaration-member-refuses-by-position = thrown (aspects.graphFacts { } tree).includesOf (
        "^"
        + lib.escapeRegex "gen-aspects.guard: aspect `neverFires`, include position 0, a declaration member resolved once at the declaration: former-operand-type: "
      );
    };

  # The unscoped arm of `instance-scope` (den-hoag-ohvjc §3a G1′): a deferred door node fired with no
  # scope takes the door's fallback, which re-applies the outer, and the poisoned door
  # (`ci/fixtures/scope-door.nix`) throws there. It pins that the out-of-domain path is still the
  # fallback; the value plane pins that the scoped arm does not throw.
  flake.testsError.instance-scope =
    let
      T = genAlgebra.term genIdentity.hashIdentity;
      sd = import ./fixtures/scope-door.nix { inherit aspects T; };
      src = n: "entity:" + builtins.hashString "sha256" n;
      kinds.nodeKinds = {
        thimble = true;
        bobbin = true;
      };
      unscoped =
        depth:
        let
          o = aspects.instanceOf (kinds // { ref = sd.door depth false; }) { } {
            aspect = "outer";
            context = {
              thimble = "h0";
            };
            sources = {
              thimble = src "h0";
            };
          } (sd.outerNode depth);
          first = builtins.head o.entry.includes;
        in
        (aspects.instanceOf (kinds // { ref = sd.door depth true; }) { } {
          aspect = "inner";
          context = {
            thimble = "h0";
            bobbin = "u0";
          };
          sources = {
            thimble = src "h0";
            bobbin = src "u0";
          };
        } (if depth == 1 then first else builtins.head first.includes)).entry;
    in
    {
      test-unscoped-takes-fallback = thrown (unscoped 1) (
        exactly "scope-door: the outer closure was re-applied"
      );
      test-unscoped-takes-fallback-depth-2 = thrown (unscoped 2) (
        exactly "scope-door: the outer closure was re-applied"
      );
    };

  # den-hoag-3sk7j (spec §3a, the message): a refusal VALUE of a value-regime library at an aspect
  # position is refused by name, naming its encoding, its code and the gen-rules door; the producer's
  # own message is carried. The structure half (catchable, beside its admitted control) is
  # `ci/tests` `refusal-value`.
  flake.testsError.refusal-value-door =
    let
      place =
        defs:
        (mkSchemaEval {
          keySemantics.nixos.category = "class";
          modules = [ { config.aspects = defs; } ];
        }).config.aspects;
      inc = v: builtins.head (place { x.includes = [ v ]; }).x.includes;
      door =
        loc: kind: code: carried:
        exactly (
          "gen-aspects: aspect `${loc}`: a refusal value reached an aspect position: ${kind}"
          + (if code == null then "" else " with code `${code}`")
          + ", not an aspect. A call that returns its refusals as values refused, and its result was "
          + "placed here unread; read the refusal where it was returned.${carried} A context closure crosses "
          + "the gen-rules door: declare the aspect through the framework's surface, so that gen-rules' "
          + "lowering turns the closure into a door node, or write it as a guard term."
        );
      record = "a refusal record (`{ refused = true; code; … }`, gen-program)";
      at = "x.includes.[definition 1-entry 1]";
    in
    {
      test-record-escape-retired-in-includes = thrown (inc {
        refused = true;
        blamed = "author";
        code = "policy-body/escape-retired";
        witness.retired = "escape";
        message = "`escape` is retired";
      }) (door at record "policy-body/escape-retired" " Its message: `escape` is retired.");
      test-record-flat-witness-in-includes = thrown (inc {
        refused = true;
        blamed = "author";
        code = "policy-body/skeleton-malformed";
        witness = 42;
        message = "a policy body is a record.";
      }) (door at record "policy-body/skeleton-malformed" " Its message: a policy body is a record.");
      test-either-left-in-includes =
        thrown
          (inc {
            left = {
              code = "unsafe-read";
              witness.message = "read outside the guard";
            };
          })
          (
            door at "an Either refusal (`{ left = { code; witness; }; }`, gen-algebra / gen-rules)"
              "unsafe-read"
              " Its message: read outside the guard."
          );
      test-crossing-refusal-in-includes = thrown (inc {
        __crossingResult = "refusal";
        refusal = {
          code = "c";
          blamed = "author";
          witness = { };
        };
      }) (door at "a crossing refusal (`__crossingResult = \"refusal\"`, gen-bind)" "c" "");
      test-record-flat-witness-at-root =
        thrown
          (place {
            x = {
              refused = true;
              blamed = "author";
              code = "policy-body/skeleton-malformed";
              witness = 42;
              message = "m";
            };
          }).x
          (door "x" record "policy-body/skeleton-malformed" " Its message: m.");
      # The failure-list Either from its real producer (gen-schema `runValidators`): no code, and the
      # first failure's message is carried.
      test-failure-list-left-in-includes =
        thrown
          (inc (
            genSchema.runValidators "host" [
              {
                name = "named";
                pred = i: i ? name;
                message = "a host is named";
              }
            ] { h = { }; }
          ))
          (
            door at
              "an Either refusal carrying a failure list (`{ left = [ failure … ]; }`, gen-types / gen-schema `runValidators`, gen-algebra `collectErrors`)"
              null
              " Its message: a host is named."
          );
    };

  # A declaration's identity inputs (den-hoag-qseuh, den-hoag-gywcg). The type defines `meta.loc` at a
  # tree position, so a caller's unequal write, malformed or not, conflicts with it at merge and refuses
  # by name; `"zz"` and `[ 1 ]` aborted the evaluator inside the key before. A chain that contradicts the
  # declared path refuses by name (identity design Q4).
  flake.testsError.identity-inputs =
    let
      keyOf =
        def:
        aspects.aspectKey
          (mkSchemaEval {
            modules = [ { config.aspects.x = def; } ];
          }).config.aspects.x;
      conflicting =
        got:
        "^"
        + lib.escapeRegex (
          "gen-merge: the option `x.meta.loc' has conflicting definitions:\n"
          + "- In `<unknown-file>': <a list>\n"
          + "- In `<unknown-file>': ${got}"
        );
      contradicts =
        chain:
        exactly (
          "gen-aspects: identity: `x` sets meta.aspect-chain = ${chain}, which contradicts its declared path [ x ]. "
          + "meta.aspect-chain is a rendering of the declared path and never an identity input; remove the definition."
        );
    in
    {
      test-loc-string = thrown (keyOf { meta.loc = "zz"; }) (conflicting "\"zz\"");
      test-loc-non-string = thrown (keyOf { meta.loc = [ 1 ]; }) (conflicting "<a list>");
      test-loc-empty = thrown (keyOf { meta.loc = [ ]; }) (conflicting "<a list>");
      test-chain-contradicts = thrown (keyOf { meta.aspect-chain = [ "k" ]; }) (contradicts "[ k ]");
      # A malformed chain is rendered by its type, never coerced: interpolating it aborted uncatchably.
      test-chain-malformed = thrown (keyOf { meta.aspect-chain = [ 1 ]; }) (contradicts "a list");
    };

  # The type is the one writer of `key`, `id_hash` and `meta.loc` (den-hoag-gywcg). A write that wins
  # by priority refuses where it is read, and a NAMED include element's write refuses by name before the
  # element is read as a module (where its `key` would be the module key, dropped silently).
  # A write under a property that is not the stamped value: the refusal of a guarded aspect names the option.
  flake.testsError.guard-written-refusal =
    let
      read =
        field:
        let
          v = aspects.mkGuardVocab { };
        in
        (v.applyGuard { }
          (mkSchemaEval {
            modules = [
              { config.aspects.x = v.vocab.always { ${field} = genMerge.mkForce "other"; }; }
              { config.aspects.x = v.vocab.always { ${field} = "other"; }; }
            ];
          }).config.aspects.x
        ).${field};
      written =
        field:
        exactly "gen-aspects: the option `x.${field}' is written by the aspect type; remove the definition.";
    in
    {
      test-key = thrown (read "key") (written "key");
      test-id-hash = thrown (read "id_hash") (written "id_hash");
    };

  flake.testsError.structured-key-writes =
    let
      at =
        def:
        (mkSchemaEval {
          modules = [ { config.aspects.x = def; } ];
        }).config.aspects.x;
      el =
        write:
        builtins.head
          (mkSchemaEval {
            modules = [
              {
                config.aspects.loom.includes = [
                  (
                    {
                      name = "t";
                    }
                    // write
                  )
                ];
              }
            ];
          }).config.aspects.loom.includes;
      typeWrites =
        field:
        exactly "gen-aspects: the option `x.${field}' is written by the aspect type; remove the definition.";
      elementWrites =
        field:
        exactly "gen-aspects: an include element named `t' writes `${field}', which the aspect type writes; remove the definition.";
      # One include element exactly as written (no `name` added).
      elAs =
        e:
        builtins.head
          (mkSchemaEval {
            modules = [ { config.aspects.loom.includes = [ e ]; } ];
          }).config.aspects.loom.includes;
      # `id` on an include element is reserved (den-hoag-l2yba; ADR-0034; ADR-0025 item 1): at a
      # stamped member by name, and where the reader meets data the type never stamped, at its door.
      idNamed = exactly "gen-aspects: an include element named `t' writes `id', which is reserved and keys nothing: an include element is keyed by its declaring position. Declare the node as an aspect and include it, or remove the definition.";
      idUnnamed = exactly "gen-aspects: an unnamed include element writes `id', which is reserved and keys nothing: an include element is keyed by its declaring position. Declare the node as an aspect and include it, or remove the definition.";
      idRead =
        host:
        exactly "gen-aspects.includes (aspect '${host}', include position 0): an include element writes `id', which is reserved on an include element: an include element is never keyed by an `id' it writes. Declare the node as an aspect and include it, or remove the definition.";
    in
    {
      test-key = thrown (at { key = "y"; }).key (typeWrites "key");
      test-id-hash = thrown (at { id_hash = "aspect:0"; }).id_hash (typeWrites "id_hash");
      test-loc-forced-at-key = thrown (aspects.aspectKey (at {
        meta.loc = genMerge.mkForce [ "y" ];
      })) (typeWrites "meta.loc");
      test-loc-forced-at-id = thrown (aspects.aspectId [ ] (at {
        meta.loc = genMerge.mkForce [ "y" ];
      })) (typeWrites "meta.loc");
      test-element-key = thrown (el { key = "q"; }).key (elementWrites "key");
      test-element-id-hash = thrown (el { id_hash = "aspect:0"; }).id_hash (elementWrites "id_hash");
      test-element-loc = thrown (aspects.aspectKey (el {
        meta.loc = [ "q" ];
      })) (elementWrites "meta.loc");
      test-element-id = thrown (aspects.aspectKey (el {
        id = "q";
      })) idNamed;
      test-unnamed-element-id = thrown (aspects.aspectKey (elAs {
        id = "q";
      })) idUnnamed;
      test-bare-module-element-id = thrown (aspects.aspectKey (elAs {
        imports = [ { } ];
        id = "q";
      })) idUnnamed;
      test-bare-module-named-element-id = thrown (aspects.aspectKey (elAs {
        name = "t";
        imports = [ { } ];
        id = "q";
      })) idNamed;
      # A non-string `name` is rendered by its type, never coerced (an uncatchable abort before).
      test-element-key-nonstring-name =
        thrown
          (elAs {
            name = 5;
            key = "q";
          }).key
          (
            exactly "gen-aspects: an include element named `<a int>' writes `key', which the aspect type writes; remove the definition."
          );
      test-fired-element-id = thrown (aspects.includeSitesOfInstance { }
        (mkSchemaEval { modules = [ ]; }).config.aspects
        {
          vertices.y.entry.includes = [
            {
              name = "t";
              id = "q";
            }
          ];
        }
        "y"
      ) (idRead "<entry>");
      test-guard-body-element-id =
        thrown
          (aspects.graphFacts { }
            (mkSchemaEval {
              modules = [
                {
                  config.aspects.a = gv.vocab.whenEq [ "host" ] "h" { includes = [ { id = "q"; } ]; };
                }
              ];
            }).config.aspects
          ).includesOf.a
          (idRead "a");
    };

  # A functor-form module function at an aspect position is refused by name at every site that reads a
  # definition: single def, multi def, a guard-bearing multi def and an include element (den-hoag-a3eys).
  # The structure half, beside its lambda twin and the functor context closure, is `ci/tests`
  # `functor-module-refusal`.
  flake.testsError.functor-module-refusal =
    let
      fm = {
        __functionArgs = {
          config = false;
        };
        __functor =
          _:
          { config, ... }:
          { };
      };
      place =
        defs:
        (mkSchemaEval {
          keySemantics.nixos.category = "class";
          modules = map (d: { config.aspects.x = d; }) defs;
        }).config.aspects.x;
      other.description = "o";
      guarded = gv.vocab.whenEq [ "host" ] "nope" { description = "g"; };
      msg =
        loc:
        exactly (
          "gen-aspects: aspect `${loc}`: a functor-form module function (an attrset with `__functor`, as "
          + "`setFunctionArgs` builds) reached an aspect position. A submodule reads an attrset definition as "
          + "config, never as a module, so its `__functor` key would be kept as an aspect attribute and nothing "
          + "would be delivered. Write it as a lambda: `{ config, ... }: { ... }`."
        );
      fc = {
        __functor =
          _:
          { thimble, ... }:
          {
            description = thimble;
          };
      };
      fcMsg =
        loc:
        exactly (
          "gen-aspects: aspect `${loc}`: an attrset whose `__functor` yields a context closure reached an aspect "
          + "position. A submodule reads an attrset definition as config, so nothing would be delivered, and "
          + "gen-rules' lowering does not lower a functor at an aspect position. Write it as a lambda closure "
          + "(`{ thimble, ... }: { ... }`), or have the framework lower its own form first."
        );
    in
    {
      test-single = thrown (place [ fm ]).nixos (msg "x");
      test-multi =
        thrown
          (place [
            fm
            other
          ]).nixos
          (msg "x");
      test-guard-sibling =
        thrown
          (place [
            fm
            guarded
          ]).nixos
          (msg "x");
      test-element = thrown (place [ { includes = [ fm ]; } ]).includes (
        msg "x.includes.[definition 1-entry 1]"
      );
      # A functor whose `__functionArgs` is not an attrset is not a module function: it must neither
      # abort the interpreter uncatchably nor be refused as one.
      test-malformed-functionargs-is-not-an-abort = {
        expr =
          (place [
            {
              __functionArgs = 5;
              __functor =
                _:
                { config, ... }:
                { };
            }
          ]).nixos;
        expected = null;
      };
      # Nor does formals whose values are not Booleans (`setFunctionArgs` takes Booleans only).
      test-nonbool-functionargs-is-not-an-abort = {
        expr =
          (place [
            {
              __functionArgs = {
                config = 5;
              };
              __functor =
                _:
                { config, ... }:
                { };
            }
          ]).nixos;
        expected = null;
      };
      test-string-functionargs-is-not-an-abort = {
        expr =
          (place [
            {
              __functionArgs = {
                config = "x";
              };
              __functor =
                _:
                { config, ... }:
                { };
            }
          ]).nixos;
        expected = null;
      };
      # A functor whose `__functor` yields a context closure is refused by name (den-hoag-iy9qh), as an
      # unlowered lambda closure is; the structure half is `ci/tests` `functor-module-refusal`.
      test-functor-closure-single = thrown (place [ fc ]).nixos (fcMsg "x");
      test-functor-closure-element = thrown (place [ { includes = [ fc ]; } ]).includes (
        fcMsg "x.includes.[definition 1-entry 1]"
      );
    };

  # den-hoag-3849t K2: a functor-form module function at a nested key of a plain definition beside a
  # guard record is coerced as a lambda is, so the typed element refuses it by the functor's own name,
  # as T4's does. RED (gen-aspects 36b3879): it was held raw at rc 0, and the projection that only
  # excluded `_type` walked into `__functor` and named a context closure at `sub.__functor.includes`.
  flake.testsError.carrier-nested-positions = {
    test-a-functor-module-function-at-a-nested-key-is-refused-by-name =
      thrown
        (mkSchemaEval {
          modules = [
            { config.aspects.main = gv.vocab.always { description = "G"; }; }
            {
              config.aspects.main.sub = {
                __functionArgs = {
                  config = false;
                };
                __functor =
                  _:
                  { config, ... }:
                  { };
              };
            }
          ];
        }).config.aspects.main.fragments
        (
          exactly (
            "gen-aspects: aspect `main.sub.includes.[definition 1-entry 1]`: a functor-form module function (an "
            + "attrset with `__functor`, as `setFunctionArgs` builds) reached an aspect position. A submodule reads "
            + "an attrset definition as config, never as a module, so its `__functor` key would be kept as an aspect "
            + "attribute and nothing would be delivered. Write it as a lambda: `{ config, ... }: { ... }`."
          )
        );

    # den-hoag-3849t C1: a functor CONTEXT closure at a nested key of a plain definition beside a guard
    # record is coerced as a functor module function is, so the typed element refuses it by name, as T4's
    # does (den-hoag-iy9qh). RED (before the edit): it was held raw at rc 0 and served as nothing.
    test-a-functor-context-closure-at-a-nested-key-is-refused-by-name =
      thrown
        (mkSchemaEval {
          modules = [
            { config.aspects.main = gv.vocab.always { description = "G"; }; }
            {
              config.aspects.main.sub = {
                __functor =
                  _:
                  { thimble, ... }:
                  {
                    description = thimble;
                  };
              };
            }
          ];
        }).config.aspects.main.fragments
        (
          exactly (
            "gen-aspects: aspect `main.sub.includes.[definition 1-entry 1]`: an attrset whose `__functor` yields a "
            + "context closure reached an aspect position. A submodule reads an attrset definition as config, so "
            + "nothing would be delivered, and gen-rules' lowering does not lower a functor at an aspect position. "
            + "Write it as a lambda closure (`{ thimble, ... }: { ... }`), or have the framework lower its own form "
            + "first."
          )
        );
  };

  # den-hoag-15wnx: the message halves of `ci/tests` `guard-nested-property`.
  flake.testsError.guard-nested-property =
    let
      fireMain =
        ctx: defs:
        gv.applyGuard ctx
          (mkSchemaEval { modules = map (v: { config.aspects.main = v; }) defs; }).config.aspects.main;
      cortex = gv.vocab.whenEq [ "thimble" "name" ] "cortex";
      fires.thimble.name = "cortex";
      # the fixture: a guard record that always fires, a plain definition, and a sibling aspect
      dup =
        v:
        gv.applyGuard { }
          (mkSchemaEval {
            modules = [
              { config.aspects.dup = gv.vocab.always { description = "g"; }; }
              { config.aspects.dup = v; }
              { config.aspects.q.description = "q"; }
            ];
          }).config.aspects.dup;
      render =
        v:
        if builtins.isAttrs v then
          (if v ? description then [ v.description ] else [ ])
          ++ builtins.concatMap render (v.includes or [ ])
          ++ (if v ? sub then render v.sub else [ ])
        else
          [ ];
      e = {
        description = "e";
      };
      always = gv.vocab.always { description = "s"; };
      besideGuard =
        v:
        (fireMain fires [
          (cortex { classTwo.r = "R"; })
          { sub = v; }
        ]).sub;
      markerRefused =
        v: t:
        thrown (besideGuard v) (
          exactly "gen-aspects.guard: guard carrier at `main.sub`: a `${t}` marker sits under mkIf, mkMerge or mkOverride at this nested aspect position. The property is pushed onto the position's keys, as a submodule reads it, and a `${t}` marker has no keys to take it, so the same definitions with no guard are refused too. Write the marker at the key it applies to (`main.sub.<key>`), or remove the property around it."
        );
      scalarRefused =
        v:
        thrown (besideGuard v) (
          exactly "gen-aspects.guard: guard carrier at `main.sub`: mkIf, mkMerge or mkOverride wraps a value of type `int` at this nested aspect position. A property there is pushed onto the position's keys, so it wraps an attribute set, and the same definitions with no guard are refused too. Write the value without the property, or define the keys it wraps."
        );
      switchedOffGuard =
        v:
        thrown (aspects.flatten
          (mkSchemaEval { modules = [ { config.aspects.main.sub = v; } ]; }).config.aspects
        ) (exactly "gen-merge: option `main.sub.__guard' has no definitions after priority resolution");
    in
    {
      # A guard read as config has its keys take the `mkIf`, and a switched-off `__guard` is refused by name, never
      # served as an empty aspect: a reader of the tree tests that key as a Boolean. RED (the empty value served for
      # every key): the walk aborts, "expected a Boolean but found a set", for every host.
      test-switched-off-guard-inside-a-priority-refused-by-name = switchedOffGuard (
        genMerge.mkForce (genMerge.mkIf false always)
      );
      test-switched-off-guard-from-a-module-function-refused-by-name = switchedOffGuard (
        { config, ... }: genMerge.mkIf false always
      );
      # A nested key that an aspect module switches off is refused as undefined where nobody else wrote into the aspect
      # above it: `main.sub.sub` is the empty aspect of a switched-off key, and the key below it is refused. RED (`{ }`
      # there): the tree has no end, and its reader overflows the stack.
      test-module-key-switched-off-below-a-switched-off-aspect-refused-by-name =
        thrown
          (mkSchemaEval {
            aspectModules = [
              ({ name, ... }: { config = genMerge.mkIf (name == "main") { sub.description = "s"; }; })
            ];
            modules = [ { config.aspects.main = { }; } ];
          }).config.aspects.main.sub.sub
          (exactly "gen-merge: option `main.sub.sub.sub' has no definitions after priority resolution");
      # An aspect module that writes a key inside the aspect of that name, where nobody else wrote, has no end.
      test-module-key-recurring-below-a-switched-off-aspect-refused-by-name =
        thrown
          (mkSchemaEval {
            aspectModules = [
              ({ name, ... }: { config = genMerge.mkIf (name == "sub") { sub.description = "s"; }; })
            ];
            modules = [ { config.aspects.main.sub = genMerge.mkIf false { }; } ];
          }).config.aspects.main.sub.sub
          (
            exactly (
              "gen-aspects: aspect `main.sub.sub`: an aspect module writes the nested key `sub' again inside an aspect of "
              + "that name that nobody else wrote into, so the tree has no end. Give the module a condition that is false "
              + "there."
            )
          );
      # Survivors that are not all plain attrsets take `anything` whole, so an attrset beside a scalar is
      # its leaf conflict, refused by name. RED (the field level applied to every survivor list): refused
      # instead as definitions `lazyAttrsOf' cannot consume, and the scalar cells in `ci/tests` refuse.
      test-mixed-survivors-refused-by-name = thrown (fireMain fires [
        (cortex { classTwo.r = "R"; })
        "x"
      ]) ("^" + lib.escapeRegex "gen-merge: the option `main' has conflicting definitions:");

      # Below a residual property at a nested aspect position (gen-merge's override strip keeps the inner
      # `mkIf`/`mkMerge`), a marker with no keys to take the push-down, and a value that is not an attribute set,
      # are refused by name, as the same definitions with no guard are. RED (the nested receiver reading the
      # winner as data, `mergeDefs = law`): no refusal; `sub` serves the outer marker's keys. Controls, served:
      # ci/tests `guard-nested-property` `test-marker-outside-a-residual-property-is-served`.
      test-marker-under-a-residual-if-refused-by-name = markerRefused (genMerge.mkForce (
        genMerge.mkIf true (genMerge.mkBefore { classTwo.s = "S"; })
      )) "order";
      test-marker-under-a-residual-merge-refused-by-name = markerRefused (genMerge.mkForce (
        genMerge.mkMerge [ (genMerge.mkBefore { classTwo.s = "S"; }) ]
      )) "order";
      test-definition-under-a-residual-if-refused-by-name = markerRefused (genMerge.mkForce (
        genMerge.mkIf true (
          genMerge.mkDefinition {
            file = "f";
            value.classTwo.s = "S";
          }
        )
      )) "definition";
      # A residual property over a value that is not an attribute set, switched on or off: gen-merge refuses
      # the same definition with no guard ("a property there ... wraps an attribute set"). RED (`mergeDefs =
      # law`): the marker's keys served; (the value discharged in place) `5` and `{ }` served.
      test-residual-property-over-a-scalar-refused-by-name = scalarRefused (
        genMerge.mkForce (genMerge.mkIf true 5)
      );
      test-switched-off-property-over-a-scalar-refused-by-name = scalarRefused (
        genMerge.mkForce (genMerge.mkIf false 5)
      );

      # A priority over raw content alone, an `mkIf` over a typed position, and a priority over the
      # top-level `includes` are served. A priority over a nested typed position is served as the module
      # system serves it (den-hoag-fjdnf): ci/tests `guard-nested-property`.
      test-control-override-paths-served = {
        expr = {
          scalarForce = render (dup {
            sub = genMerge.mkForce { description = "s"; };
          });
          ifOverIncludes = render (dup {
            sub = genMerge.mkIf true { includes = [ e ]; };
          });
          includesForce = render (dup {
            includes = genMerge.mkForce [ e ];
          });
        };
        expected = {
          scalarForce = [
            "g"
            "s"
          ];
          ifOverIncludes = [
            "g"
            "e"
          ];
          includesForce = [
            "g"
            "e"
          ];
        };
      };
    };

  # A guard body's undeclared key is refused with the static body's own text: one judgement, so each
  # guard row and its static twin are pinned to ONE composed message (ci/tests `guard-undeclared-key`
  # pins that each is catchable, and its door row).
  flake.testsError.guard-undeclared-key =
    let
      T = genAlgebra.term genIdentity.hashIdentity;
      t = T.term;
      src = n: "entity:" + builtins.hashString "sha256" n;
      cnfOf = extra: { keySemantics.nixos.category = "class"; } // extra;
      placed =
        extra: value:
        (mkSchemaEval (
          cnfOf extra
          // {
            fixtureKeySemantics = { };
            modules = [
              {
                config.schema.aspect.options.ext = genMerge.mkOption {
                  type = genMerge.types.str;
                  default = "";
                };
              }
              { config.aspects.x = value; }
            ];
          }
        )).config.aspects;
      facts =
        extra: value:
        let
          f = aspects.graphFacts (cnfOf extra) (placed extra value);
        in
        {
          inherit (f) nodes deadNested deliversOf;
        };
      entry =
        extra: value:
        (aspects.instanceOf (cnfOf extra) { } {
          aspect = "x";
          context = {
            host = "h1";
            payload.hm = "u";
          };
          sources = {
            host = src "h1";
            payload = src "p1";
          };
        } (placed extra value).x).entry;
      g = aspects.guard (aspects.pred.has "host");
      closed.closedKeys = true;
      orphan = exactly (
        "gen-aspects: aspect `x`: orphan leaf at `x.hm.home.username` (a value of type string below "
        + "the undeclared key path `hm.home` is neither class content nor an aspect). Declare the key — "
        + "a keySemantics class/channel/facet, or a schema extension `schema.aspect.options.<key>` — or "
        + "correct its spelling. Declared class keys: nixos."
      );
      gate =
        k:
        exactly "gen-aspects: aspect `x`: undeclared aspect key '${k}' (closed-key gate on; declare it in keySemantics or list it in freeformKeys)";
      rid =
        (T.refId {
          declared = {
            site = "out";
            reads = [ "host" ];
          };
        }).right;
      # Below the listed key `sub` a guard body's first-level scalar is an orphan leaf named from `x`.
      listed = {
        closedKeys = true;
        freeformKeys = [ "sub" ];
      };
      listedOrphan = exactly (
        "gen-aspects: aspect `x`: orphan leaf at `x.sub.foo` (a value of type int below "
        + "the undeclared key path `sub` is neither class content nor an aspect). Declare the key — "
        + "a keySemantics class/channel/facet, or a schema extension `schema.aspect.options.<key>` — or "
        + "correct its spelling. Declared class keys: nixos."
      );
    in
    {
      test-listed-orphan-leaf-static = thrown (facts listed { sub.foo = 1; }) listedOrphan;
      test-listed-orphan-leaf-guard-at-the-key = thrown (facts listed {
        sub = g { foo = 1; };
      }) listedOrphan;
      test-listed-orphan-leaf-nested-guard = thrown (facts listed (g {
        sub = g { foo = 1; };
      })) listedOrphan;
      test-orphan-leaf-static = thrown (facts { } { hm.home.username = "u"; }) orphan;
      test-orphan-leaf-guard = thrown (facts { } (g {
        hm.home.username = "u";
      })) orphan;
      test-closed-gate-static = thrown (facts closed { hm = "u"; }) (gate "hm");
      test-closed-gate-guard = thrown (entry closed (g {
        hm = "u";
      })) (gate "hm");
      test-closed-gate-above-an-extension-static = thrown (facts closed { sub.inner.ext = "deep"; }) (
        gate "sub"
      );
      test-closed-gate-above-an-extension-guard = thrown (facts closed (g {
        sub.inner.ext = "deep";
      })) (gate "sub");
      test-fired-context-read = thrown (entry closed (
        aspects.guard (aspects.pred.all [
          (aspects.pred.has "host")
          (aspects.pred.has "payload")
        ]) (t.readCtx "payload" [ ])
      )) (gate "hm");
      test-fired-door-output = thrown (entry {
        closedKeys = true;
        ref = _: {
          right = {
            output.hm = "u";
            scope = { };
          };
        };
      } (g (t.ref rid))) (gate "hm");
    };
  # A plain definition beside a guard is refused with the text it is refused with alone: each row pins the
  # instance of the same definition, with no guard and beside one that does not fire, to ONE message.
  flake.testsError.guard-plain-part =
    let
      instanceAt =
        extra: defs:
        let
          cnf = {
            keySemantics.nixos.category = "class";
          }
          // extra;
          src = genIdentity.hashIdentity "entity" [ "name" ] (_: "h1");
          tree =
            (mkSchemaEval (
              cnf
              // {
                fixtureKeySemantics = { };
                modules = map (d: { config.aspects.x = d; }) defs;
              }
            )).config.aspects;
        in
        map (v: v.entry.nixos or null) (
          builtins.attrValues
            (aspects.instancesFor cnf tree
              {
                suppliers.${src}.host = "h";
                containment = { };
                cuts = { };
              }
              {
                n = {
                  members = [ "x" ];
                  sources.host = src;
                };
              }
            ).vertices
        );
      never = aspects.guard (aspects.pred.has "user") { nixos.m = [ "g" ]; };
      rows = name: extra: def: msg: {
        "test-${name}-alone" = thrown (instanceAt extra [ def ]) (exactly msg);
        "test-${name}-beside-a-guard" = thrown (instanceAt extra [
          def
          never
        ]) (exactly msg);
      };
      closed.closedKeys = true;
      recursive = closed // {
        recursiveClosed = true;
      };
      gateText = "gen-aspects: aspect `x`: undeclared aspect key 'typo' (closed-key gate on; declare it in keySemantics or list it in freeformKeys)";
      recursiveText =
        at:
        "gen-aspects: aspect `${at}`: undeclared aspect key 'typo' (value is not a nested aspect — a closed "
        + "aspect vocabulary admits an undeclared key only as a namespace attrset that recurses to a "
        + "declared class/channel/facet; a primitive/function/list value here is a typo or misplaced "
        + "content). Declare it in keySemantics, or nest it under a declared key.";
      orphanText =
        "gen-aspects: aspect `x`: orphan leaf at `x.deep.typo` (a value of type string below "
        + "the undeclared key path `deep` is neither class content nor an aspect). Declare the key — "
        + "a keySemantics class/channel/facet, or a schema extension `schema.aspect.options.<key>` — or "
        + "correct its spelling. Declared class keys: nixos.";
    in
    {
      # the leaf's own throw reaches the reader that selects the aspect (parity, no wrong build: the carrier's
      # construction raises it with no judgement too)
      test-a-leaf-s-own-throw-is-not-swallowed = thrown (instanceAt { } [
        { q = throw "SIBLING"; }
        never
      ]) (exactly "SIBLING");
    }
    // rows "closed-key" closed { typo = "v"; } gateText
    // rows "closed-function" closed { typo = { config, ... }: { }; } gateText
    // rows "recursive-leaf" recursive { deep.typo = "v"; } (recursiveText "x.deep")
    // rows "recursive-function" recursive { typo = { config, ... }: { }; } (recursiveText "x")
    // rows "orphan-leaf" { } { deep.typo = "v"; } orphanText
    // rows "guard-below-an-undeclared-key" { } {
      deep = aspects.guard (aspects.pred.has "host") { typo = "v"; };
    } orphanText;
  # lib/schema.nix: a prefix written at the schema and a different one at a door is refused by name,
  # at the call (`thrown` forces the door's result to WHNF and beyond; the cells in
  # `tests/schema-prefix.nix` force it to WHNF alone).
  flake.testsError.schema-prefix =
    let
      schema = aspects.mkAspectSchema { providerPrefix = [ "x" ]; };
      text =
        door: given:
        "gen-aspects: ${door}: `providerPrefix` is written twice and the two differ: [\"x\"] at `mkAspectSchema`, ${given} at this call. Declare it once, or give `mkAspectSchema` none and write each source's own prefix at its call: `${door} { providerPrefix = …; }`.";
      at = door: prefix: given: {
        expr = builtins.seq (schema.${door} { providerPrefix = prefix; }) null;
        expectedError = {
          type = "ThrownError";
          msg = exactly (text door given);
        };
      };
    in
    {
      test-option-door-other = at "mkAspectOption" [ "y" ] "[\"y\"]";
      test-option-door-empty = at "mkAspectOption" [ ] "[]";
      test-module-door-other = at "mkAspectModule" [ "y" ] "[\"y\"]";
      test-module-door-empty = at "mkAspectModule" [ ] "[]";
    };
  # lib/children.nix: an absent parent is refused by name, never read as a childless one, and a claimed
  # origin or coordinate the parent was not built at is refused by name.
  flake.testsError.children-refusal = {
    test-function-path = thrown (aspects.childBundle { } { } (y: y)).name (
      exactly "gen-aspects.childBundle: takes the parent's container-relative path as a list of strings, not a lambda."
    );
    test-claimed-origin =
      thrown
        (aspects.childrenOf { providerPrefix = [ "far" ]; } {
          loom = {
            name = "loom";
          };
        } [ "loom" ])
        (
          exactly "gen-aspects.childrenOf: the parent `loom' was not built under this cnf's `providerPrefix` (its stamp is another origin's, or it carries none); read the tree with the cnf it was evaluated under."
        );
    test-claimed-coordinate =
      thrown
        (aspects.childrenOf { } {
          x =
            (genMerge.evalModuleTree { } [
              ((aspects.mkAspectSchema { }).mkAspectModule { })
              { aspects.loom.warp = { }; }
            ]).config.aspects.loom;
        } [ "x" ])
        (
          exactly "gen-aspects.childrenOf: the parent reached at `x' was declared at `loom'; a node's coordinate is its own declared path, so name the parent by that path in the tree it was declared in."
        );
    test-absent-parent = thrown (aspects.childrenOf { } { } [ "nope" ]) (
      exactly "gen-aspects.childrenOf: the parent `nope' is absent; name an aspect of this tree by its container-relative path (a list of segments)."
    );
    test-guard-leaf-parent =
      thrown (aspects.childBundle { } { g = aspects.guard (aspects.pred.has "rope") { }; } [ "g" ])
        (
          exactly "gen-aspects.childBundle: the parent `g' is a guard leaf, whose content exists only once a context is supplied; name an aspect of this tree by its container-relative path (a list of segments)."
        );
  };

  # den-hoag-47cn: a guard carrier's term identity is the one mint, so what it cannot take refuses by
  # name, through the public `guardKey`. A sealed fragment (a module function's applied element) and a
  # `__guard` record no constructor builds are this library's refusals; a plain fragment the mint
  # refuses is the mint's own, naming its kind and label. RED (gen-aspects 62d2f93): each keyed, by
  # source position (`guard-loc:n`), by `guard:always:…`, or by the derivation's `outPath`.
  flake.testsError.guard-carrier-identity = {
    test-sealed-fragment =
      thrown
        (aspects.guardKey (
          carrier (
            { config, ... }:
            {
              includes = [ { description = "y"; } ];
            }
          )
        ))
        (
          exactly "gen-aspects: identity: the guard carrier at `n` holds a module function's applied element, which is sealed: it has no identity, so the carrier has none (ADR-0034). Its declaration keys by its declared path (`key`); to give the term an identity, write the module function's content as data or as a guard term."
        );
    test-bare-guard-record =
      thrown
        (aspects.guardKey {
          __guard = true;
          pred.p = "always";
          body.x = 1;
        })
        (
          exactly "gen-aspects: identity: a guard record with neither `condition` nor `fragments` has no identity. A guard record is built by `guard` (a term over `pred`) or by the aspect type's carrier."
        );
    test-lambda-in-a-plain-fragment = thrown (aspects.guardKey (carrier [ (x: x) ])) (
      exactly "identity: a lambda in an identity position; kind \"guard-carrier\", label \"fragments\""
    );
    test-derivation-in-a-plain-fragment =
      thrown
        (aspects.guardKey (carrier {
          pkg = {
            type = "derivation";
            drvPath = "/nix/store/00000000000000000000000000000000-probe.drv";
            outPath = "/nix/store/00000000000000000000000000000000-probe";
          };
        }))
        (
          exactly "identity: a derivation in an identity position; kind \"guard-carrier\", label \"fragments\""
        );
  };

  # den-hoag-avtgy: the guard carrier's positions walk refuses a value it cannot place by name, naming the
  # carrier's own aspect and the budget, and a real derivation (whose `out` is itself) is carried whole, so
  # the mint refuses it. RED (fc475f7): the cyclic and derivation cells abort `max-call-depth exceeded`,
  # uncatchably, so the whole `--tests-error` run exits non-zero rather than reporting a cell; the chain
  # cell's shape was served there, so its own RED is "did not throw".
  flake.testsError.guard-carrier-walk = {
    test-a-cyclic-value-is-refused-by-the-budget = thrown (aspects.guardKey (carrier {
      k = cyclic;
    })) (exactly positionsBudgetText);
    test-a-chain-past-the-budget-is-refused-by-the-budget = thrown (builtins.length
      (carrier (chain (typesInternals.identityDepth + 8))).fragments
    ) (exactly positionsBudgetText);
    test-a-real-derivation-in-a-plain-fragment =
      thrown
        (aspects.guardKey (carrier {
          pkg = prim;
        }))
        (
          exactly "identity: a derivation in an identity position; kind \"guard-carrier\", label \"fragments\""
        );
  };

  # den-hoag-ciixa (gate K-1): a non-Boolean class-root `mkIf` in an applied body refuses at the mint with
  # gen-merge's own text (`dischargeIn`), a thrown error, as the terminal refuses it at base. RED a bare
  # `if` on the condition: `expected a Boolean but found a string`, a type error.
  flake.testsError.applied-class-values.test-a-non-Boolean-condition-refuses-with-gen-merges-text =
    let
      entity = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
      cnf.keySemantics = {
        classOne.category = "class";
        classTwo.category = "class";
      };
      as =
        (mkSchemaEval {
          modules = [
            {
              config.aspects.dNB = aspects.guard (aspects.pred.has "host") {
                classOne = genMerge.mkIf "yes" { l = [ "nb" ]; };
              };
            }
          ];
        }).config.aspects;
    in
    thrown
      (aspects.instanceOf cnf { } {
        aspect = aspects.aspectId [ "probe" ] { name = "dNB"; };
        context.host = "h1";
        sources.host = entity "h1";
      } as.dNB).entry.classOne
      (exactly "‘mkIf’ called with a non-Boolean condition");

  # G5 (den-hoag-42j86): a guard placed BY VALUE resolves to the named guard only when its declared
  # path names a guard node of this tree, its term mint is that node's and its field set is
  # unchanged (design §4: a `//` that changes the name set is not the minted value). Any other is
  # refused by name at its element. RED (no field-set test): `edited` and `addIncludes` resolve to
  # `n` and the edit is dropped at rc 0; (no G5 arm): all three are a second anonymous node.
  flake.testsError.placed-guard-by-value =
    let
      inherit (aspects) guard pred;
      cnf = {
        keySemantics.nixos.category = "class";
        nodeKinds.host = true;
      };
      sitesWith =
        edit:
        (aspects.graphFacts cnf
          (genMerge.evalModuleTree { } [
            ((aspects.mkAspectSchema cnf).mkAspectModule { })
            (
              { config, ... }:
              {
                aspects.a.includes = [ (edit config.aspects.n) ];
                aspects.n = guard (pred.has "host") { nixos.marks = [ "n" ]; };
              }
            )
          ]).config.aspects
        ).includeSitesOf.a;
      notThatGuard =
        k:
        "gen-aspects.includes (aspect 'a', include position 0): a guard placed by value names the declared path `${k}', and it is not that guard of this tree (no guard node is declared there, its term was checked elsewhere, or its fields were changed by an edit): include the guard by key, or write it at this position as its own declaration.";
    in
    {
      test-a-rekeyed-guard-value-is-refused-by-name = thrown (sitesWith (
        n:
        n
        // {
          meta = n.meta // {
            loc = [ "nope" ];
          };
        }
      )) (exactly (notThatGuard "nope"));
      test-an-edited-guard-value-is-refused-by-name = thrown (sitesWith (
        n: n // { description = "edited"; }
      )) (exactly (notThatGuard "n"));
      test-a-guard-value-with-includes-added-is-refused-by-name = thrown (sitesWith (
        n: n // { includes = [ "z" ]; }
      )) (exactly (notThatGuard "n"));
    };
  # A guard chain is one guard (den-hoag-016hl / den-hoag-cg8kg, specs/016hl-cg8kg-nested-guard-normalize-v1.md
  # §3a row 20): the named refusals of the chain walk, at the declaration check and at a door's return, and
  # of a wrapped include element, by their whole text. The value plane's `guard-chain` cells assert that
  # each is CATCHABLE; these assert what it SAYS.
  flake.testsError.guard-chain =
    let
      T = genAlgebra.term genIdentity.hashIdentity;
      g = aspects.guard;
      P = aspects.pred;
      A = P.eq [ "a" ] "on";
      B = P.eq [ "b" ] "on";
      body = {
        includes = [ "y" ];
        nixos.l = [ "IN" ];
      };
      rid =
        site:
        (T.refId {
          declared = {
            inherit site;
            reads = [ "host" ];
          };
        }).right;
      node = site: g (P.has "host") (T.term.ref (rid site));
      fns = {
        fnIfString = _: genMerge.mkIf "s" body;
        fnSelf = _: node "fnSelf";
        fnMerge = _: genMerge.mkMerge [ body ];
        fnUserGuard =
          _:
          g (P.eq [
            "user"
            "name"
          ] "alice") body;
        fnWrapped = _: { includes = [ (genMerge.mkIf true { includes = [ "y" ]; }) ]; };
        fnWmerge = _: { includes = [ (genMerge.mkMerge [ { includes = [ "y" ]; } ]) ]; };
        fnWforce = _: { includes = [ (genMerge.mkForce { includes = [ "y" ]; }) ]; };
        fnWorder = _: { includes = [ (genMerge.mkBefore [ "y" ]) ]; };
      };
      door =
        {
          id,
          context,
          sources,
          captured,
        }:
        {
          right = {
            output = fns.${(builtins.fromJSON id).declared.site} context;
            scope = { };
          };
        };
      cnf = {
        keySemantics.nixos.category = "class";
        ref = door;
      };
      place =
        defs:
        (mkSchemaEval (
          cnf
          // {
            fixtureKeySemantics = { };
            modules = [
              {
                config.aspects = {
                  y.nixos.l = [ "from-y" ];
                }
                // defs;
              }
            ];
          }
        )).config.aspects;
      src = genIdentity.hashIdentity "entity" [ "name" ] (_: "s");
      fireDoor =
        site:
        (aspects.mkGuardVocab cnf).applyGuardWith {
          context = {
            host = "h";
            a = "on";
            b = "on";
          };
          sources = {
            host = src;
            a = src;
            b = src;
          };
          scope = { };
        } (node site);
      unservedInner =
        (place {
          u = g B {
            includes = [ (g P.always { nixos.l = [ "q" ]; }) ];
            nixos.l = [ "un" ];
          };
        }).u;
      wReg = place { w = node "fnWrapped"; };
      wRel =
        aspects.instancesFor cnf wReg
          {
            suppliers.${src} = {
              host = "h";
            };
            containment = { };
            cuts = { };
          }
          {
            n = {
              members = [ "w" ];
              sources.host = src;
            };
          };
      wSites = map (aspects.includeSitesOfInstance cnf wReg wRel) (builtins.attrNames wRel.vertices);
      # the same reading for a door returning any listed wrapper, at aspect `w`
      sitesOf =
        site:
        let
          reg = place { w = node site; };
          rel =
            aspects.instancesFor cnf reg
              {
                suppliers.${src} = {
                  host = "h";
                };
                containment = { };
                cuts = { };
              }
              {
                n = {
                  members = [ "w" ];
                  sources.host = src;
                };
              };
        in
        map (aspects.includeSitesOfInstance cnf reg rel) (builtins.attrNames rel.vertices);
      wrappedText =
        type:
        exactly "gen-aspects.includes (aspect 'w', include position 0): wrapped-include-element: the element is a module-system `${type}` wrapper in a body the aspect type never merged (a guard's or a function's fired body), so the wrapper is not discharged. Write the condition as a guard element (`guard <condition> <element>`), or move the element to a plain aspect's `includes`.";
    in
    {
      test-nested-checked-body = thrown (aspects.guardKey (place { o = g A unservedInner; }).o) (
        exactly "gen-aspects.guard: aspect `o`: nested-checked-body: the whole body is a guard already checked elsewhere (a placed guard) whose body holds terms or nested guards, so it cannot be folded into this guard's condition. Write the inner guard inline (`guard <condition> <body>`), or include the placed guard by name (`includes = [ \"<name>\" ]`)."
      );
      test-mkif-condition-declared =
        thrown (aspects.guardKey (place { m = g A (genMerge.mkIf "s" body); }).m)
          (
            exactly "gen-aspects.guard: aspect `m`: mkif-condition: the body's `mkIf` condition is a string, not a Boolean; a guard's whole body may be `mkIf <Boolean> <body>`, and a condition over the context is a guard (`guard <condition> <body>`)."
          );
      test-mkif-condition-door-return = thrown (fireDoor "fnIfString") (
        exactly "gen-aspects.guard: aspect `<guard>`: mkif-condition: the door output's `mkIf` condition is a string, not a Boolean; a door may return `mkIf <Boolean> <body>`, and a condition over the context is a guard (`guard <condition> <body>`)."
      );
      test-cyclic-door-guard-depth = thrown (fireDoor "fnSelf") (
        exactly "gen-aspects.guard: aspect `<guard>`: guard-depth: the guard body nests deeper than 256 levels at `the body`; a body that deep is almost always CYCLIC (a guard whose body holds itself, or an attrset containing itself). Pass a finite, acyclic body."
      );
      test-whole-body-wrapper-declared =
        thrown (aspects.guardKey (place { m = g A (genMerge.mkMerge [ body ]); }).m)
          (
            exactly "gen-aspects.guard: aspect `m`: whole-body-wrapper: the guard's whole body is a module-system `merge` wrapper (`mkMerge`, `mkOverride`/`mkForce`/`mkDefault`, `mkOrder`), which a guard does not distribute over, so its definitions would be lost. Write one guard per definition, or put the wrapper under a key of the body."
          );
      test-whole-body-wrapper-door-return = thrown (fireDoor "fnMerge") (
        exactly "gen-aspects.guard: aspect `<guard>`: whole-body-wrapper: the door's output is a module-system `merge` wrapper (`mkMerge`, `mkOverride`/`mkForce`/`mkDefault`, `mkOrder`), which a guard does not distribute over, so its definitions would be lost. Write one guard per definition, or put the wrapper under a key of the body."
      );
      test-returned-reads-not-taken = thrown (fireDoor "fnUserGuard") (
        exactly "gen-aspects.guard: aspect `<guard>`: returned-reads-not-taken: the function returned a condition that reads `user`, which the function does not take, so its instance would not carry it and every value of it would share one answer. Take the coordinate in the function's pattern."
      );
      test-wrapped-include-element-merge = thrown (sitesOf "fnWmerge") (wrappedText "merge");
      test-wrapped-include-element-override = thrown (sitesOf "fnWforce") (wrappedText "override");
      test-wrapped-include-element-order = thrown (sitesOf "fnWorder") (wrappedText "order");
      test-wrapped-include-element = thrown wSites (
        exactly "gen-aspects.includes (aspect 'w', include position 0): wrapped-include-element: the element is a module-system `if` wrapper in a body the aspect type never merged (a guard's or a function's fired body), so the wrapper is not discharged. Write the condition as a guard element (`guard <condition> <element>`), or move the element to a plain aspect's `includes`."
      );
    };

  # den-hoag-04woi: a nested aspect named like a record marker. The value plane
  # (`ci/tests/reserved-nested-name.nix`) pins that these refuse catchably and that every served shape
  # equals its `normal` twin; these pin what the refusals SAY. A `__bodyTerm` that is no string and no
  # structured child is refused at its include index before any rendering interpolates it; a stamped
  # Lit beside an aspect holding a guard child `__bodyTerm` keeps its own refusal at its own index; and
  # a nested aspect `__bodyTerm` in a guard BODY is the stated divergence, refused by gen-algebra's
  # owner predicate as a hand-spelled term (den-hoag-3nr2o), naming the aspect and no path.
  flake.testsError.reserved-nested-name =
    let
      rcnf.keySemantics.classOne.category = "class";
      rraw = {
        classOne.data = [ "R" ];
      };
      rt = (genAlgebra.term genIdentity.hashIdentity).term;
      rreg = mods: (mkSchemaEval { modules = mods; }).config.aspects;
      rfacts = aspects.graphFacts rcnf;
    in
    {
      test-invalid-bodyTerm-index-0 =
        thrown
          (rfacts (rreg [ { config.aspects.q.includes = [ { __bodyTerm = 42; } ]; } ])).includeSitesOf.q
          (
            exactly "gen-aspects: aspect `q`, include position 0: invalid __bodyTerm at includes[0].__bodyTerm"
          );
      test-invalid-bodyTerm-index-1 =
        thrown
          (rfacts (rreg [
            {
              config.aspects.q.includes = [
                rraw
                { __bodyTerm = 42; }
              ];
            }
          ])).includeSitesOf.q
          (
            exactly "gen-aspects: aspect `q`, include position 1: invalid __bodyTerm at includes[1].__bodyTerm"
          );
      test-lit-second-beside-bodyTerm-child =
        thrown
          (rfacts (rreg [
            { config.aspects.p.__bodyTerm = aspects.guard (aspects.pred.has "user") rraw; }
            (
              { config, ... }:
              {
                config.aspects.q.includes = [
                  config.aspects.p
                  (rt.lit "x")
                ];
              }
            )
          ])).includesOf
          (
            exactly "gen-aspects.guard: aspect `q`, include position 1, a static declaration: static-term: the include position holds a Lit term; only static content is admitted at a static include position; declare the aspect parametrically, `guard (pred.has <coordinate>) { includes = [ … ]; }`, or name the aspect to include"
          );
      test-guard-body-bodyTerm-is-a-hand-spelled-term =
        thrown
          (rreg [
            {
              config.aspects.p = aspects.guard (aspects.pred.has "user") {
                __bodyTerm = rraw;
                classOne.data = [ "P" ];
              };
            }
          ]).p
          (
            exactly "gen-aspects.guard: aspect `p`: term-vocabulary: {\"former\":{\"classOne\":{\"data\":[\"R\"]}},\"vocabulary\":[\"Lit\",\"ReadCtx\",\"If\",\"Attrs\",\"List\",\"Concat\",\"PathJoin\",\"Apply\",\"Default\",\"Ref\",\"Has\",\"Eq\",\"All\",\"Any\",\"Always\",\"Not\"]}"
          );
    };

  # A module beside definitions that are all functions of the user (lib/instance.nix `written`,
  # den-hoag-7z9yc): what the module writes into the aspect reaches no instance, so the reach refuses.
  flake.testsError.module-beside-functions-of-the-user =
    let
      entity = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
      t = (genAlgebra.term genIdentity.hashIdentity).term;
      cnf = {
        keySemantics.nixos.category = "class";
        aspectModules = [
          (
            { name, ... }:
            {
              includes = genMerge.mkIf (name == "y") [ "z" ];
              nixos = genMerge.mkIf (name == "x") { marks = [ "M" ]; };
            }
          )
          (
            { name, config, ... }:
            {
              nixos = genMerge.mkIf (name == "v" || name == "c" || name == "e") {
                marks = [ config.description ];
              };
            }
          )
        ];
      };
      user = n: aspects.guard (aspects.pred.has "user") { nixos.marks = [ n ]; };
      values =
        (mkSchemaEval {
          inherit (cnf) keySemantics aspectModules;
          modules = [
            { config.aspects.x = user "k"; }
            { config.aspects.x = user "q"; }
            { config.aspects.y = user "k"; }
            {
              config.aspects.y = aspects.guard (aspects.pred.has "user") {
                includes = t.ifThenElse (t.eq [ "user" ] "u1") (t.lit (genMerge.mkForce [ ])) (t.lit [ ]);
              };
            }
            { config.aspects.z.nixos.marks = [ "z" ]; }
            {
              config.aspects.e = aspects.guard (aspects.pred.has "user") {
                description = t.concat [
                  (t.lit "for ")
                  (t.readCtx "user" [ ])
                ];
              };
            }
            { config.aspects.v.nixos.marks = [ "p" ]; }
            {
              config.aspects.c = {
                description = "A";
                nixos.marks = [ "p" ];
              };
            }
            { config.aspects.c = aspects.guard (aspects.pred.has "user") { description = "B"; }; }
            {
              config.aspects.v = aspects.guard (aspects.pred.has "user") {
                description = t.concat [
                  (t.lit "for ")
                  (t.readCtx "user" [ ])
                ];
              };
            }
            {
              config.aspects.w.includes = [
                "x"
                "y"
                "v"
                "c"
                "e"
              ];
            }
          ];
        }).config.aspects;
      rec0 = parent: key: x: {
        inherit parent key;
        identity = entity x;
        marked = false;
        bindings = { };
      };
      r =
        aspects.instancesFor cnf values
          {
            suppliers = {
              ${entity "h1"}.host = "h1";
              ${entity "u1"}.user = "u1";
              ${entity "u2"}.user = "u2";
            };
            containment = {
              h1 = rec0 null "host" "h1";
              u1 = rec0 "h1" "user" "u1";
              u2 = rec0 "h1" "user" "u2";
            };
            cuts = { };
          }
          {
            a = {
              members = [ (aspects.graphFacts cnf values).nodeIdOf.w ];
              sources.host = entity "h1";
            };
          };
    in
    {
      # one definition holds at the host, and the module asks for what each user's says (lib/module-fold.nix `together`)
      test-what-differs-between-two-users-beside-the-host-s =
        thrown (map (i: r.vertices.${i}.entry.nixos or null) r.reaches.a.v)
          (
            exactly "gen-aspects: aspect `v`: a module mounted into every aspect would write one thing at `nixos' for one entity below this scope and another for the next. The module writes into the aspect once for whoever reads it. What it writes depends on a definition that is a function for those entities, or is outranked by one for some of them alone. Make that definition say the same for all of them, or list the aspect at each entity."
          );
      # two values of one priority conflict, as they do in a plain aspect, and it is said in the same words
      test-a-conflict-with-the-user-s-definition-is-the-conflict =
        thrown (map (i: r.vertices.${i}.entry.nixos or null) r.reaches.a.c)
          (
            exactly "gen-merge: the option `c.description' has conflicting definitions:\n- In `<unknown-file> (a definition of this aspect)': \"B\"\n- In `<unknown-file> (a definition of this aspect)': \"A\""
          );
      # one function for two users and nothing held at the host
      test-what-differs-between-two-users =
        thrown (map (i: r.vertices.${i}.entry.nixos or null) r.reaches.a.e)
          (
            exactly "gen-aspects: aspect `e`: a module mounted into every aspect would write one thing at `nixos' for one entity below this scope and another for the next. The module writes into the aspect once for whoever reads it. What it writes depends on a definition that is a function for those entities, or is outranked by one for some of them alone. Make that definition say the same for all of them, or list the aspect at each entity."
          );
      test-the-reach-refuses-by-name = thrown (map (i: r.vertices.${i}.entry.nixos) r.reaches.a.x) (
        exactly "gen-aspects.instancesFor: aspect `x`: every definition of it is a function of a coordinate this scope does not bind, so each is applied for the entities below it, and a module mounted into every aspect (`cnf.aspectModules`, a keySemantics facet's `module`, or the schema's definitions module) writes content into the aspect itself. That content reaches no definition's instance and would be dropped; write it as a definition of the aspect instead."
      );
      test-a-forced-empty-list-cannot-hide-a-module-list =
        thrown (map (i: r.vertices.${i}.entry.nixos) r.reaches.a.y)
          (
            exactly "gen-aspects.instancesFor: aspect `y`: every definition of it is a function of a coordinate this scope does not bind, so each is applied for the entities below it, and a module mounted into every aspect (`cnf.aspectModules`, a keySemantics facet's `module`, or the schema's definitions module) writes content into the aspect itself. That content reaches no definition's instance and would be dropped; write it as a definition of the aspect instead. For `includes`, write the list in a definition at this scope or in an aspect listed by the descendant."
          );
    };
  # A module function beside a guard (lib/module-fold.nix `reader`, lib/types.nix `standingFor`): what it can't be told.
  flake.testsError.module-functions-beside-a-guard =
    let
      cnf.keySemantics.nixos.category = "class";
      vocab = aspects.mkGuardVocab cnf;
      has = aspects.guard (aspects.pred.has "host");
      carrier =
        defs:
        (mkSchemaEval {
          inherit (cnf) keySemantics;
          modules = map (x: { config.aspects = { inherit x; }; }) ([ (has { description = "G"; }) ] ++ defs);
        }).config.aspects.x;
      fired = defs: vocab.applyGuard { host = "h"; } (carrier defs);
      plain =
        defs:
        (aspects.graphFacts cnf
          (mkSchemaEval {
            inherit (cnf) keySemantics;
            modules = map (x: { config.aspects = { inherit x; }; }) defs;
          }).config.aspects
        ).nodes;
      guardReturned = exactly "gen-aspects: aspect `x`: a module function of this aspect returns a guard. A function of the module arguments is a definition that always holds, so it can't be one that a guard decides. Write the guard as a definition of its own, `guard <condition> { … }`, or write a context function, `{ host, ... }: { … }`.";
      content =
        path:
        exactly "gen-aspects: aspect `x`: a module function of this aspect reads the content of `${path}`, an aspect that carries a guard of its own. That guard fires on its own, so its content is not known where the function is applied. Read it from a context function, or give `${path}` a definition without a guard.";
      reads = f: [
        { sub = has { description = "S"; }; }
        ({ config, ... }: { includes = [ { description = f config; } ]; })
      ];
      entity = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
      t = (genAlgebra.term genIdentity.hashIdentity).term;
    in
    {
      test-the-content-of-a-guarded-nested-aspect =
        thrown (builtins.head (fired (reads (c: c.sub.description))).includes).description
          (content "sub");
      test-or-does-not-read-it-as-absent =
        thrown (builtins.head (fired (reads (c: c.sub.description or "none"))).includes).description
          (content "sub");
      # the element that holds the closures of a function's result is applied with no guard fired
      test-a-closure-in-the-result-asks =
        thrown
          (builtins.head
            (builtins.head
              (builtins.head (
                builtins.filter (f: f.ofFunctions or false)
                  (carrier [ ({ config, ... }: { includes = [ { description = config.description; } ]; }) ]).fragments
              )).body.content.includes
            ).includes
          ).description
          (
            exactly "gen-aspects: aspect `x`: a function at a class key or in the list that a module function of this aspect returns reads `config.description`. The aspect has definitions with a guard, and the closure is registered before any of them fires, so it would read a value that is no instance's. Write that function in a definition of its own, or read the value in the module function's own content."
          );
      # a guard that a module function returns: beside a guard, beside a set, and alone. The refusal is a PRESENT
      # LIMIT of this version, not a rule (modules-on-every-route's `present-limit` cell has its program).
      test-a-function-returns-a-guard-beside-a-guard =
        thrown (fired [ ({ lib, ... }: has { description = "R"; }) ]).description
          guardReturned;
      test-a-function-returns-a-guard-beside-a-set = thrown (plain [
        { nixos.marks = [ "p" ]; }
        ({ lib, ... }: has { description = "R"; })
      ]) guardReturned;
      # alone it is fired as the guard record that its keys make, and the condition of that is refused
      test-a-function-alone-returns-a-guard =
        thrown
          (mkSchemaEval {
            inherit (cnf) keySemantics;
            modules = [ { config.aspects.x = { lib, ... }: has { description = "R"; }; } ];
          }).config.aspects.x.condition.__bodyTerm
          guardReturned;
      # two users who differ, and a function at the host that asks
      test-what-differs-between-two-users =
        let
          values =
            (mkSchemaEval {
              inherit (cnf) keySemantics;
              modules = [
                {
                  config.aspects.x = aspects.guard (aspects.pred.has "user") {
                    description = t.concat [
                      (t.lit "for ")
                      (t.readCtx "user" [ ])
                    ];
                  };
                }
                { config.aspects.x = { config, ... }: { nixos.marks = [ config.description ]; }; }
              ];
            }).config.aspects;
          at = parent: key: n: {
            inherit parent key;
            identity = entity n;
            marked = false;
            bindings = { };
          };
          r =
            aspects.instancesFor cnf values
              {
                suppliers = {
                  ${entity "h1"}.host = "h1";
                  ${entity "u1"}.user = "u1";
                  ${entity "u2"}.user = "u2";
                };
                containment = {
                  h1 = at null "host" "h1";
                  u1 = at "h1" "user" "u1";
                  u2 = at "h1" "user" "u2";
                };
                cuts = { };
              }
              {
                a = {
                  members = [ "x" ];
                  sources.host = entity "h1";
                };
              };
        in
        thrown (map (i: r.vertices.${i}.entry.nixos or null) r.reaches.a.x) (
          exactly "gen-aspects: aspect `x`: a module function of this aspect, or a module mounted into every aspect would write one thing at `nixos' for one entity below this scope and another for the next. The module writes into the aspect once for whoever reads it. What it writes depends on a definition that is a function for those entities, or is outranked by one for some of them alone. Make that definition say the same for all of them, or list the aspect at each entity."
        );
    };
  # The set derived from the suppliers (ci/tests/supplied-names.nix): what each refusal names.
  flake.testsError.supplied-names =
    let
      entity = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
      t = (genAlgebra.term genIdentity.hashIdentity).term;
      inherit (aspects) guard pred;
      host = guard (pred.has "host") { description = "a"; };
      relOf =
        extra: defs:
        aspects.instancesFor { }
          (mkSchemaEval { modules = map (a: { config.aspects = { inherit a; }; }) defs; }).config.aspects
          {
            suppliers = {
              ${entity "h"}.host = "h";
              ${entity "u"}.greeting = "hi";
            }
            // extra;
            containment = { };
            cuts = { };
          }
          {
            n = {
              members = [ "a" ];
              sources.host = entity "h";
            };
          };
      # `greeting` is supplied and absent at `n`, `hots` nobody supplies.
      both = pred.all [
        (pred.has "greeting")
        (pred.has "hots")
      ];
      unsupplied =
        at:
        exactly "gen-aspects.guard: ${at}: undeclared-name: 'hots' is not a declared coordinate; did you mean one of: greeting, host";
    in
    {
      # The name nobody supplies is named, not the supplied one that stands before it.
      test-one-of-several-definitions-names-it =
        let
          r = relOf { } [
            host
            (guard both { classOne.q = 1; })
          ];
        in
        thrown (map (i: r.vertices.${i}.entry.description) r.reaches.n.a) (unsupplied "aspect `a`");
      test-a-field-of-a-body-names-it =
        let
          r = relOf { } [
            (guard (pred.has "host") { description = t.ifThenElse both (t.lit "yes") (t.lit "no"); })
          ];
        in
        thrown (map (i: r.vertices.${i}.entry.description) r.reaches.n.a) (
          unsupplied "aspect `a`, field `description`"
        );
      # An entry that is not an attrset names nothing, and is refused where the names are read.
      test-an-entry-that-is-no-attrset =
        thrown
          (relOf { "the kinds" = [ "user" ]; } [ (guard (pred.has "greeting") { description = "a"; }) ])
          .reaches.n
          (
            exactly "gen-aspects.instancesFor: `suppliers.the kinds` must be an attrset `<key> = <value>` of what the source supplies, not a list."
          );
    };

  flake.testsError.reader-fields =
    let
      f = import ./fixtures/reader-fields.nix {
        inherit
          aspects
          genIdentity
          genAlgebra
          mkSchemaEval
          genMerge
          ;
      };
      error =
        field: why:
        thrown field (
          exactly "gen-aspects.instancesFor: ${why}. Put the function in g.includes for per-reader delivery, or list a separate aspect at the reader for its own entry."
        );
    in
    {
      test-ambiguous = error f.ambiguous.e.sub "g.sub needs user from different suppliers";
      test-before-body = error f.guarded.e.sub "g.sub needs user from different suppliers";
      test-deep = error f.deep.e.sub.deep "g.sub.deep needs user from different suppliers";
      test-absent = thrown f.absent.e.sub (
        exactly "gen-aspects.instancesFor: g.sub needs user, which no reader supplies. Supply user at every reader first."
      );
      test-missing-env = thrown (f.run { body.sub = { env, ... }: f.text env.name; }).e.sub (
        exactly "gen-aspects.instancesFor: g.sub needs env, which no reader supplies. Supply env at every reader first."
      );
      test-authored-class =
        thrown
          (builtins.head
            (f.run {
              body.sub.includes = [
                {
                  writtenAtClassKey = "classOne";
                  fn = { user, ... }: { marks = [ user.tag ]; };
                }
              ];
            }).e.sub.includes
          )
          (
            exactly "gen-aspects.instancesFor: g.sub.classOne needs user from different suppliers. Write the function at g.classOne for per-reader class delivery."
          );
      test-inside-listed-function =
        let
          nested = f.run { body.includes = [ ({ host, ... }: { sub = f.user; }) ]; };
        in
        error (builtins.head nested.e.includes).sub "g.includes.0.sub needs user from different suppliers";
      test-inside-inline = error (builtins.head f.inline.e.includes).sub "g.includes.0.sub needs user from different suppliers";
      test-local-list = error (builtins.head f.list.e.sub.includes) "g.sub.includes.0 needs user from different suppliers";
      test-optional = thrown (f.optional { bob = "cotton"; }) (
        exactly "gen-aspects.instancesFor: g.sub needs env from different suppliers. Supply env at every reader first."
      );
      test-list-element-child =
        error
          (builtins.head
            (f.run {
              body.sub.includes = [
                ({ host, ... }: { deep = f.user; })
                (f.text "second")
              ];
              second.sub.description = "other";
            }).e.sub.includes
          ).deep.description
          "g.sub.includes.0.deep needs user from different suppliers";
    };

  # A PRESENT LIMIT, not a rule: the graph opens a `description` that is a set, so it asks each one whether it is.
  # One that recurses without end or aborts stops the graph today although nobody reads it, since `tryEval` does not
  # catch it. nixpkgs and the earlier main serve it. Beside them, what is served and must stay so: one function's
  # `description` built from a plain text.
  flake.testsError.what-the-graph-opens =
    let
      cnf.keySemantics.nixos.category = "class";
      two = [
        (
          { config, ... }:
          {
            description = "x-${config.sub.description}";
            nixos = { };
          }
        )
        ({ config, ... }: { sub.description = "y-${config.description}"; })
      ];
    in
    let
      nodes =
        defs:
        (aspects.graphFacts cnf
          (mkSchemaEval (cnf // { modules = map (d: { aspects.ed = d; }) defs; })).config.aspects
        ).nodes;
    in
    {
      # Nothing that `tryEval` catches stands in either: a text that nobody reads is not opened.
      test-two-functions-that-build-a-description-from-each-other = {
        expr = nodes two;
        expected = [
          "ed"
          "ed/sub"
        ];
      };
      test-a-description-that-aborts = {
        expr = nodes [
          { nixos = { }; }
          ({ lib, ... }: { description = abort "a description that aborts"; })
        ];
        expected = [ "ed" ];
      };
      # LIMITS: only the value of an undeclared key can say whether a nested aspect stands there, and nothing catches these.
      test-present-limit-an-undeclared-key-that-aborts = {
        expr = nodes [
          { nixos = { }; }
          ({ lib, ... }: { sub = abort "a key that aborts"; })
        ];
        expectedError.msg = "a key that aborts";
      };
      test-present-limit-an-undeclared-key-that-misses-an-attribute = {
        expr = nodes [
          { nixos = { }; }
          ({ lib, ... }: { sub = { }.nope; })
        ];
        expectedError.msg = "attribute 'nope' missing";
      };
      # the way out: inside a class of it
      test-such-a-value-inside-a-class-is-not-opened = {
        expr = nodes [
          { nixos = { }; }
          ({ lib, ... }: { sub.nixos.marks = [ { }.nope ]; })
        ];
        expected = [
          "ed"
          "ed/sub"
        ];
      };
      test-one-function-builds-its-description-from-a-plain-text = {
        expr = nodes [
          (builtins.head two)
          ({ lib, ... }: { sub.description = "s"; })
        ];
        expected = [
          "ed"
          "ed/sub"
        ];
      };
      test-nixpkgs-serves-the-plain-twin-while-nobody-reads-it = {
        expr =
          (lib.evalModules {
            modules = [
              {
                options.a = lib.mkOption { type = lib.types.str; };
                options.b = lib.mkOption { type = lib.types.str; };
                options.marks = lib.mkOption { type = lib.types.listOf lib.types.str; };
              }
              (
                { config, ... }:
                {
                  a = "x-${config.b}";
                  marks = [ "served" ];
                }
              )
              ({ config, ... }: { b = "y-${config.a}"; })
            ];
          }).config.marks;
        expected = [ "served" ];
      };
    };

  # `id_hash` is the type's to write. A module function that writes it is refused by name.
  flake.testsError.a-written-id-hash =
    let
      cnf.keySemantics.nixos.category = "class";
    in
    {
      test-by-a-module-function = {
        expr =
          (aspects.graphFacts cnf
            (mkSchemaEval (
              cnf
              // {
                modules = [
                  { aspects.ed.nixos = { }; }
                  { aspects.ed = { lib, ... }: { id_hash = "x"; }; }
                ];
              }
            )).config.aspects
          ).nodes;
        expectedError.msg = "written by the aspect type; remove the definition";
      };
    };

  # What one guard writes is refused with the text that two guards of the aspect have.
  flake.testsError.one-guard-laws =
    let
      fired =
        bodies:
        gv.applyGuard { } (
          (genMerge.evalModuleTree { } (
            [ { options.aspects = (aspects.mkAspectSchema { }).mkAspectOption { }; } ]
            ++ map (body: { config.aspects.ed = gv.vocab.always body; }) bodies
          )).config.aspects.ed
        );
      both = name: body: get: msg: {
        "test-${name}-one" = {
          expr = get (fired [ body ]);
          expectedError.msg = msg;
        };
        "test-${name}-two" = {
          expr = get (fired [
            body
            { }
          ]);
          expectedError.msg = msg;
        };
      };
      written =
        at: exactly "gen-aspects: the option `${at}' is written by the aspect type; remove the definition.";
      from = msg: "^" + lib.escapeRegex msg;
    in
    both "key" { key = "other"; } (x: x.key) (written "ed.key")
    // both "forced-id-hash" { id_hash = genMerge.mkForce "other"; } (x: x.id_hash) (
      written "ed.id_hash"
    )
    // both "nested-key" { sub.low.key = "ed"; } (x: x.sub.low.key) (written "ed.sub.low.key")
    // both "string-of-another-type" { description = 3; } (x: x.description) (
      from "gen-merge: a definition for option `ed.description' is not of the expected type"
    )
    // both "string-of-two-values" {
      description = genMerge.mkMerge [
        "x"
        "y"
      ];
    } (x: x.description) (from "gen-merge: the option `ed.description' has conflicting definitions:");
}
