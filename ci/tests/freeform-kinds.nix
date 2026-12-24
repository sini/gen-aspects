# THE FREEFORM SLOT RECORDS EACH KEY'S KIND, AND THE INCLUDE JUDGEMENT READS THE RECORD (den-hoag-a2fqb).
#
# An include element the aspect type merged (static content, a typed copy, a module function, a `config`
# module) carries `meta.freeformKinds`: for each freeform key, the kind the type's dispatch decides over
# its DISCHARGED definitions (`types.nix` `freeformArm` / `freeformKind`, `kindRecorded`). The judgement
# (`facts.nix`) reads that record and never the merged values, so a merged element is never forced by
# it; a raw element (a fired body's literal) is judged by value, as in `unrecognised-include.nix`.
#
# Each cell carries the arm that discriminates it: the `RED` comment names the edit that turns it.
{
  lib,
  mkSchemaEval,
  aspects,
  genMerge,
  ...
}:
let
  tryValue =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "REFUSED";
  marked = m: { T.marks = [ m ]; };
  cnf.keySemantics.T.category = "class";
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
  evalWith =
    c: modules:
    (mkSchemaEval (
      removeAttrs c [ "keySemantics" ]
      // {
        fixtureKeySemantics = c.keySemantics;
        inherit modules;
      }
    )).config.aspects;
  treeOf = c: defs: evalWith c [ { config.aspects = defs; } ];
  kindsIn =
    c: as: n:
    let
      f = aspects.graphFacts c as;
    in
    tryValue (map (s: s.kind) f.includeSitesOf.${f.nodeIdOf.${aspects.pathKey [ n ]}});
  kindsAt =
    c: defs: n:
    kindsIn c (treeOf c defs) n;
  recordOf = e: tryValue (e.meta.freeformKinds or "NONE");

  # The element forms the judgement must cover, each holding `v` at the freeform key `foo`.
  forms = {
    named = v: {
      name = "nm";
      foo = v;
    };
    unnamed = v: { foo = v; };
    moduleFunction = v: { config, ... }: { foo = v; };
    configModule = v: { config.foo = v; };
    optionsModule = v: {
      options = { };
      config.foo = v;
    };
  };
  # The shapes the dispatch refuses or discharges (gate C2), and the two it admits.
  shapes = {
    force42 = genMerge.mkForce 42;
    if42 = genMerge.mkIf true 42;
    ifClosure = genMerge.mkIf true (x: x);
    functorClosure = {
      __functor = self: x: x;
    };
    functorModule = {
      __functor = self: { config, ... }: { };
      __functionArgs = {
        config = false;
      };
    };
    refusalShape = {
      left = [ { message = "m"; } ];
    };
  };
  controls = {
    nestedAspect = marked "n";
    null = null;
  };
  matrix =
    ss:
    builtins.mapAttrs (
      f: mk: builtins.mapAttrs (s: v: kindsAt cnf { x.includes = [ (mk v) ]; } "x") ss
    ) forms;
  # A typed COPY: an element written at `src` placed by value at `x`, so the type re-declares it there
  # (`types.nix` `restampCopy`). The copy's site alone is read.
  copied =
    c: elem: edit:
    kindsIn c (evalWith c [
      (
        { config, ... }:
        {
          config.aspects = {
            src.includes = [ elem ];
            x.includes = [ (edit (builtins.head config.aspects.src.includes)) ];
          };
        }
      )
    ]) "x";
  copiedElem =
    c: elem: edit:
    builtins.head
      (evalWith c [
        (
          { config, ... }:
          {
            config.aspects = {
              src.includes = [ elem ];
              x.includes = [ (edit (builtins.head config.aspects.src.includes)) ];
            };
          }
        )
      ]).x.includes;
  firstElem = c: defs: builtins.head (treeOf c defs).x.includes;
in
{
  # P1 (presence). A merged include element carries the record, one kind per freeform key, on every form;
  # an element with no freeform key carries none (and is read as an empty record). RED: the slot writes
  # no record (plant (a)): `NONE` on every form.
  flake.tests.freeform-kinds.test-a-merged-include-element-carries-the-record = {
    expr = {
      forms = builtins.mapAttrs (
        _: mk:
        recordOf (
          firstElem cnf {
            x.includes = [
              (mk (marked "n"))
            ];
          }
        )
      ) forms;
      noFreeformKey = recordOf (firstElem cnf { x.includes = [ (marked "m") ]; });
      extension = recordOf (firstElem cnfE { x.includes = [ { extX = "x"; } ]; });
    };
    expected = {
      forms = builtins.mapAttrs (_: _: { foo = "aspect"; }) forms;
      noFreeformKey = "NONE";
      extension = {
        extX = "string";
      };
    };
  };

  # C2. Each shape at `foo` refuses at the site on every form, as each is a value the dispatch refuses or
  # a scalar once discharged; the controls are content. RED: kinds taken from the authored values, the
  # fold bypassed (plant (b)): the `mkForce` / `mkIf` rows read `content`; `"closure"` recorded as
  # `"aspect"` (plant (c)): the two closure rows; the dispatch without `isFunctorClosureDef`: the functor
  # closure row.
  flake.tests.freeform-kinds.test-the-dispatch-refusals-refuse-at-the-site-on-every-form = {
    expr = matrix shapes;
    expected = builtins.mapAttrs (_: _: builtins.mapAttrs (_: _: "REFUSED") shapes) forms;
  };
  flake.tests.freeform-kinds.test-the-dispatch-controls-are-content-on-every-form = {
    expr = matrix controls;
    expected = builtins.mapAttrs (_: _: builtins.mapAttrs (_: _: [ "content" ]) controls) forms;
  };

  # A typed copy is judged by its own record: a copy of content is content, and a copy edited to hold a
  # scalar at a key the source recorded as an aspect refuses. RED: `restampCopy` keeping the source's
  # record (P3): the declared `meta` keeps the source's `"aspect"` over the copy's own kind, and the edited
  # copy reads `content`.
  flake.tests.freeform-kinds.test-a-typed-copy-carries-its-own-record = {
    expr = {
      copy = copied cnf { foo = marked "n"; } (e: e);
      edited = copied cnf { foo = marked "n"; } (e: e // { foo = 42; });
      record = recordOf (copiedElem cnf { foo = marked "n"; } (e: e // { foo = 42; }));
    };
    expected = {
      copy = [ "content" ];
      edited = "REFUSED";
      record = {
        foo = "int";
      };
    };
  };

  # L-C1. Under `closedKeys` the kind takes the gate's decision first: an undeclared nested aspect the gate
  # refuses is recorded `"refused"` and refuses at the site, named and unnamed; a key listed in
  # `freeformKeys` is an aspect. RED: the kind fold skipping the gate: the refused rows read `content`.
  flake.tests.freeform-kinds.test-under-closed-keys-the-gate-decides-first = {
    expr =
      let
        cc = cnf // {
          closedKeys = true;
          freeformKeys = [ "open" ];
        };
      in
      {
        named = kindsAt cc {
          x.includes = [
            {
              name = "nm";
              nest = marked "n";
            }
          ];
        } "x";
        unnamed = kindsAt cc { x.includes = [ { nest = marked "n"; } ]; } "x";
        record = recordOf (firstElem cc { x.includes = [ { nest = marked "n"; } ]; });
        listed = kindsAt cc { x.includes = [ { open = marked "n"; } ]; } "x";
      };
    expected = {
      named = "REFUSED";
      unnamed = "REFUSED";
      record = {
        nest = "refused";
      };
      listed = [ "content" ];
    };
  };

  # L-C3. A merged element is one carrying the type's `meta.loc`, and its verdict on a key declared where
  # it merged does not depend on a sibling freeform key. `ext` is declared at the stamping cnf and not at
  # the reading one: alone (no freeform key, no record) and beside a nested aspect (a record) it is
  # content. RED: "merged" detected by the record's presence: the lone element takes the by-value path,
  # which does not find `ext` declared, and refuses.
  flake.tests.freeform-kinds.test-a-declared-key-is-content-whatever-its-siblings = {
    expr = {
      alone = kindsIn cnf (treeOf cnfE { x.includes = [ { ext = "x"; } ]; }) "x";
      withSibling = kindsIn cnf (treeOf cnfE {
        x.includes = [
          {
            ext = "x";
            nest = marked "n";
          }
        ];
      }) "x";
    };
    expected = {
      alone = [ "content" ];
      withSibling = [ "content" ];
    };
  };

  # Plant (d). The declared test runs before any kind is read: a key the READING position declares is
  # skipped, so a throwing value there (undeclared where the element merged, so recorded) is never
  # classified. RED: the kinds read before the skips: the cell reads REFUSED.
  flake.tests.freeform-kinds.test-the-declared-test-runs-before-the-kind = {
    expr = kindsIn (cnf // { keySemantics.U.category = "class"; }) (treeOf cnf {
      x.includes = [ { U = throw "classified"; } ];
    }) "x";
    expected = [ "content" ];
  };

  # The never-forced witness. A nested aspect at an undeclared key whose merge throws when forced (a
  # module function that throws on application) is content: the judgement reads its kind, never its
  # value. RED: the judgement reading `elem.${k}` of a record-carrying element: REFUSED.
  flake.tests.freeform-kinds.test-a-merged-element-is-never-forced-by-the-judgement = {
    expr = {
      unnamed = kindsAt cnf { x.includes = [ { nest = { config, ... }: throw "forced"; } ]; } "x";
      named = kindsAt cnf {
        x.includes = [
          {
            name = "nm";
            nest = { config, ... }: throw "forced";
          }
        ];
      } "x";
    };
    expected = {
      unnamed = [ "content" ];
      named = [ "content" ];
    };
  };

  # P4. The record is the type's: an authored `meta.freeformKinds` refuses by name, named and unnamed, as an
  # authored `meta.loc` does. RED: the stamps not listing it: `content`.
  flake.tests.freeform-kinds.test-an-authored-record-refuses = {
    expr = {
      named = kindsAt cnf {
        x.includes = [
          {
            name = "nm";
            meta.freeformKinds = { };
          }
        ];
      } "x";
      unnamed = kindsAt cnf { x.includes = [ { meta.freeformKinds = { }; } ]; } "x";
    };
    expected = {
      named = "REFUSED";
      unnamed = "REFUSED";
    };
  };

  # L-C2. `dispatch` is a case over the one decision `freeformArm`, and every predicate that decision reads
  # over a key's definitions is read inside it and nowhere else in the type, nor in the include judgement.
  # Read off the source text, so the property survives tomorrow's edit. RED: a predicate restated outside
  # `freeformArm` (a second if-chain beside the case): its count outside reads 1.
  flake.tests.freeform-kinds.test-the-dispatch-predicates-are-read-once =
    let
      types = builtins.readFile ../../lib/types.nix;
      facts = builtins.readFile ../../lib/facts.nix;
      count = needle: text: builtins.length (builtins.split (lib.escapeRegex needle) text) / 2;
      block =
        let
          after = builtins.elemAt (builtins.split (lib.escapeRegex "      freeformArm =\n") types) 2;
        in
        builtins.head (builtins.split (lib.escapeRegex "      dispatchOf = {\n") after);
      predicates = [
        "builtins.any isFunctorModuleDef defs"
        "builtins.any isFunctorClosureDef defs"
        "builtins.any isClosureDef defs"
        "builtins.any (d: refusalOf d.value != null) defs"
        "builtins.any isGuardRecordDef defs"
        "if isCarrierValue v then"
        "else if isTypedAspect v then"
      ];
    in
    {
      expr = {
        inside = map (p: count p block) predicates;
        outside = map (p: count p types - count p block) predicates;
        inFacts = map (p: count p facts) predicates;
        dispatchIsACase = count "dispatch = loc: defs: dispatchOf.\${freeformArm loc defs} loc defs;" types;
      };
      expected = {
        inside = map (_: 1) predicates;
        outside = map (_: 0) predicates;
        inFacts = map (_: 0) predicates;
        dispatchIsACase = 1;
      };
    };
}
