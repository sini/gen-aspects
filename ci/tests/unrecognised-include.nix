# AN INCLUDE ELEMENT IS ADMITTED EXACTLY WHEN A BRANCH RECOGNISES IT (den-hoag-a2fqb).
#
# `resolve` (lib/facts.nix) read a record at a content arm as content whatever its keys held, and any
# other value as `sealed`, so a record gen-aspects does not recognise (a framework's policy record, a
# misspelt guard tag, a conditional include written as data) vanished without an error at a static
# position and in a fired body alike. A record is content only when every top-level key is declared at
# the position (structural, keySemantics, or an option of the aspect type), holds a nested aspect, or
# holds null or a function (the orphan leaf's judgement); an `id` is judged by its own refusal; any other is refused by name at its site (`unrecognisedIncludeRecordRefusal`; its text
# is pinned on the real path on the error plane, ci/tests-error.nix `unrecognised-include`, and on the
# renderer below).
#
# Each cell carries the arm that discriminates it: the `RED` comment names the edit that turns it. A
# refusal cell reads its own aspect or its own relation: one refused element in a reached fired body
# refuses that whole instance relation when read (`instancesFor` forces every reached site's kind).
{
  lib,
  mkSchemaEval,
  aspects,
  genIdentity,
  genAlgebra,
  genMerge,
  factsInternals,
  ...
}:
let
  tryValue =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "REFUSED";
  inherit (aspects) guard pred;
  t = (genAlgebra.term genIdentity.hashIdentity).term;
  entity = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
  marked = m: { T.marks = [ m ]; };
  cnf.keySemantics.T.category = "class";
  # An aspect type declaring one extension option, `ext` (gate C1: the position's declared names).
  cnfE = cnf // {
    aspectModules = [
      {
        options.ext = genMerge.mkOption {
          type = genMerge.types.str;
          default = "";
        };
      }
    ];
  };
  treeOf =
    c: defs:
    (mkSchemaEval (
      removeAttrs c [ "keySemantics" ]
      // {
        fixtureKeySemantics = c.keySemantics;
        modules = [ { config.aspects = defs; } ];
      }
    )).config.aspects;
  # A static aspect's include-site kinds.
  kindsAt =
    c: defs: n:
    let
      f = aspects.graphFacts c (treeOf c defs);
    in
    tryValue (map (s: s.kind) f.includeSitesOf.${f.nodeIdOf.${aspects.pathKey [ n ]}});
  # The include-site kinds of the one instance guard `g` has at host `igloo`, under its own relation.
  firedKinds =
    c: defs: ctx: g:
    let
      as = treeOf c defs;
      rel =
        aspects.instancesFor c as
          {
            suppliers.${entity "igloo"} = ctx;
            containment = { };
          }
          {
            igloo = {
              members = [ g ];
              sources = builtins.mapAttrs (_: _: entity "igloo") ctx;
            };
          };
    in
    tryValue (
      map (iid: map (s: s.kind) (aspects.includeSitesOfInstance c as rel iid)) rel.reaches.igloo.${g}
    );
  # Den v1's policy record, with the tag spelt right and misspelt; gen-aspects' own guard tag misspelt; the
  # conditional include of the hasAspect vocabulary paper, its target a key and a value.
  polRec = tag: {
    ${tag} = true;
    name = "pCl";
    fn = { host, ... }: host;
  };
  shapes = {
    pol = polRec "__isPolicy";
    polX = polRec "__isPolicyX";
    gx = {
      __gaurd = true;
      condition = pred.has "host";
      body = marked "gx";
    };
    condS = {
      include = "c";
      when = pred.has "host";
    };
    condV = {
      include = marked "v";
      when = pred.has "host";
    };
  };
  # A guard firing the context value at `k` as an include element (the element exists only in the fired body).
  fired =
    k:
    guard (pred.all [
      (pred.has "host")
      (pred.has k)
    ]) { includes = [ (t.readCtx k [ ]) ]; };
  ctxOf =
    extra:
    {
      host = {
        name = "igloo";
      };
    }
    // extra;
in
{
  # S1-S5. Each shape alone at a static `includes`. RED (41ad3ef): `[ "content" ]` each, an anonymous node
  # nothing reads; plant P-static (the keyed branch admits again): the same.
  flake.tests.unrecognised-include.test-static-unrecognised-records-refuse = {
    expr = builtins.mapAttrs (
      n: e:
      kindsAt cnf {
        x.includes = [ e ];
        c = marked "c";
      } "x"
    ) shapes;
    expected = builtins.mapAttrs (_: _: "REFUSED") shapes;
  };

  # S0. The recognised shapes beside them stay: a key, a placed guard, inline content. RED: a check that
  # refuses every keyed literal reads REFUSED at `content`.
  flake.tests.unrecognised-include.test-static-recognised-elements-stay = {
    expr = kindsAt cnf {
      x.includes = [
        "c"
        (guard (pred.has "host") (marked "g"))
        (marked "lit")
      ];
      c = marked "c";
    } "x";
    expected = [
      "local"
      "local"
      "content"
    ];
  };

  # S6 (gate C2). A module FUNCTION at a static include position is judged as the record it MERGES to:
  # writing `__isPolicy` it refuses, writing class content it is content. RED (41ad3ef): `[ "content" ]`;
  # a judgement over the raw definitions (which hold a function) admits it.
  flake.tests.unrecognised-include.test-a-module-function-element-is-judged-merged = {
    expr = {
      refused = kindsAt cnf { x.includes = [ ({ config, ... }: { __isPolicy = true; }) ]; } "x";
      content = kindsAt cnf { x.includes = [ ({ config, ... }: marked "f") ]; } "x";
    };
    expected = {
      refused = "REFUSED";
      content = [ "content" ];
    };
  };

  # D1-D6. Each shape, and a primitive, as the element of a guard's FIRED body. RED (41ad3ef): `content`
  # each and `sealed` for 42; plant P-raw (the key-less arm admits again and the last arm seals every
  # value): the same.
  flake.tests.unrecognised-include.test-fired-unrecognised-elements-refuse = {
    expr =
      builtins.mapAttrs
        (
          k: v:
          firedKinds cnf {
            g = fired k;
            c = marked "c";
          } (ctxOf { ${k} = v; }) "g"
        )
        (
          shapes
          // {
            prim = 42;
          }
        );
    expected = builtins.mapAttrs (_: _: "REFUSED") (shapes // { prim = 42; });
  };

  # D7. The conditional include written literally in a guard body: refused where the instance fires, and
  # the declaration's sites are unchanged (`deferred` for the member reading a term). RED (41ad3ef):
  # instance `[ [ "content" "content" ] ]`.
  flake.tests.unrecognised-include.test-a-literal-in-a-guard-body-refuses-at-firing = {
    expr = {
      instance = firedKinds cnf {
        g3 = guard (pred.has "host") {
          includes = [
            shapes.condS
            (marked "parm3")
          ];
        };
        c = marked "c";
      } (ctxOf { }) "g3";
      declaration = kindsAt cnf {
        g3 = guard (pred.has "host") {
          includes = [
            shapes.condS
            (marked "parm3")
          ];
        };
        c = marked "c";
      } "g3";
    };
    expected = {
      instance = "REFUSED";
      declaration = [
        "deferred"
        "content"
      ];
    };
  };

  # D0. A fired body of recognised elements: a key, a named guard, content. RED: a check refusing every
  # key-less record reads REFUSED.
  flake.tests.unrecognised-include.test-fired-recognised-elements-stay = {
    expr = firedKinds cnf {
      gOK = guard (pred.has "host") {
        includes = [
          "c"
          "g2"
          (marked "parmOK")
        ];
      };
      g2 = guard (pred.has "host") (marked "g2");
      c = marked "c";
    } (ctxOf { }) "gOK";
    expected = [
      [
        "local"
        "local"
        "content"
      ]
    ];
  };

  # N. A refused record is no anonymous node: the node set agrees with the sites. Five aspects, each
  # including one recognised literal and one record gen-aspects does not recognise, read under `tryEval`
  # per node. RED (41ad3ef): 16 nodes (each refused record is a node); a node predicate without the
  # judgement: 16.
  flake.tests.unrecognised-include.test-refused-records-are-no-nodes = {
    expr = tryValue (
      builtins.length
        (aspects.graphFacts cnf (
          treeOf cnf (
            builtins.mapAttrs (n: e: {
              includes = [
                (marked "ok-${n}")
                e
              ];
            }) shapes
          )
        )).nodes
    );
    expected = 10;
  };

  # E and E' (gate C1). An option the aspect type declares (`ext`, an extension) is content at a static
  # position and in a fired body; `extX`, declared nowhere, refuses under the same cnf (the live control).
  # RED: plant P-decl (the position's declared names are not read, `keyVocab cnf null`'s view) refuses E
  # and E'.
  flake.tests.unrecognised-include.test-a-declared-extension-key-is-content = {
    expr = {
      E = kindsAt cnfE { x.includes = [ { ext = "x"; } ]; } "x";
      EX = kindsAt cnfE { x.includes = [ { extX = "x"; } ]; } "x";
      Ep = firedKinds cnfE {
        g = fired "ev";
      } (ctxOf { ev.ext = "x"; }) "g";
      EpX = firedKinds cnfE {
        g = fired "evX";
      } (ctxOf { evX.extX = "x"; }) "g";
    };
    expected = {
      E = [ "content" ];
      EX = "REFUSED";
      Ep = [ [ "content" ] ];
      EpX = "REFUSED";
    };
  };

  # STRICTNESS (the judgement's cost, stated). To tell a record from a primitive the judgement needs each
  # undeclared key's value at WHNF (SPEC.md §2 "The rule"; amendment B r3 B3 and Q5), where main left it lazy: a
  # value that throws there now surfaces at the include site, merged (the kind fold reads its definition) and
  # raw (the by-value read) alike, instead of staying silent. RED (main 28fe58d0): `[ "content" ]` and
  # `[ [ "content" ] ]`; the slot writing no record: the static arm reads content; the raw read admitting
  # without forcing: the fired arm reads content.
  flake.tests.unrecognised-include.test-an-undeclared-value-that-throws-surfaces-at-the-site = {
    expr = {
      static = kindsAt cnf { x.includes = [ { foo = throw "authored"; } ]; } "x";
      fired = firedKinds cnf {
        g = fired "tv";
        c = marked "c";
      } (ctxOf { tv.foo = throw "authored"; }) "g";
    };
    expected = {
      static = "REFUSED";
      fired = "REFUSED";
    };
  };

  # M2's consequence, pinned as current behaviour. A fired body is judged under `keyVocab cnf null` (SPEC.md §2
  # M2): structural keys and keySemantics only, so an extension option there is an UNDECLARED key, and its value
  # is forced at WHNF to tell a record from a primitive; a value that throws surfaces. The static twin merged at
  # the position, where the option is declared, so it is never forced. RED: the raw path skipping the position's
  # declared names before forcing: the fired arm reads content.
  flake.tests.unrecognised-include.test-a-declared-extension-key-is-forced-fired-not-static = {
    expr = {
      static = kindsAt cnfE { x.includes = [ { ext = throw "authored"; } ]; } "x";
      fired = firedKinds cnfE {
        g = fired "tv";
      } (ctxOf { tv.ext = throw "authored"; }) "g";
    };
    expected = {
      static = [ "content" ];
      fired = "REFUSED";
    };
  };

  # M. The renderer names the aspect, the position, each unrecognised key with its value's type, the
  # correct mechanism, and the orphan leaf's remedy for the vocabulary (extensible or not); without keys
  # it names the value's type. RED: a renderer naming no key, or the closed remedy under an extensible
  # vocabulary.
  flake.tests.unrecognised-include.test-the-renderer-names-key-position-and-remedy =
    let
      r = factsInternals.unrecognisedIncludeRecordRefusal;
      shapes = ". An include element is a reference (a key string, a keyRef, an aspect by value), inline aspect content, or a guard (`gen-aspects.guard`). A framework's own record is lifted by the framework before gen-aspects reads the list. ";
    in
    {
      expr = {
        keyed = r false "a" "1.0" [
          {
            name = "__isPolicyX";
            type = "bool";
          }
          {
            name = "when";
            type = "term";
          }
        ] null;
        bare = r true "a" 2 [ ] "int";
      };
      expected = {
        keyed =
          "gen-aspects: aspect 'a', include position 1.0: the element is not an include gen-aspects recognises: its key(s) `__isPolicyX' (a value of type bool), `when' (a value of type term) are neither declared (a structural key, or a keySemantics class, channel or facet) nor a nested aspect"
          + shapes
          + "Declare the key as a keySemantics class/channel/facet (this aspect type reads no schema extension; `mkAspectModule` threads them), or correct its spelling.";
        bare =
          "gen-aspects: aspect 'a', include position 2: the element is not an include gen-aspects recognises (a value of type int)"
          + shapes
          + "Declare the key — a keySemantics class/channel/facet, or a schema extension `schema.aspect.options.<key>` — or correct its spelling.";
      };
    };
}
