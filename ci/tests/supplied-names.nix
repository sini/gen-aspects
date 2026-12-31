# The declared set derived from the suppliers (lib/instance.nix `suppliedNames`, lib/guard-term.nix
# `suppliedEnv`). Under the open world (`cnf.nodeKinds = null`) the instance relation reads the names its
# `suppliers` hold: a tested coordinate that is absent and supplied somewhere is FALSE, and a condition
# testing a name nobody supplies stays undecided (no edge and not declined), so a reader refuses it.
#
# One host `h` with users `tux` and `pingu`; `greeting` is bound on `tux`. Nobody supplies `hots`.
# RED, per cell: `open` is the refusal of every absent coordinate (no set derived), `short` a condition
# judged at the first absent name alone, `own` the names `class` and `tags` counted as supplied.
{
  aspects,
  genAlgebra,
  genIdentity,
  mkSchemaEval,
  ...
}:
let
  inherit (aspects) guard;
  inherit (aspects.pred)
    all
    always
    any
    eq
    has
    not
    ;
  t = (genAlgebra.term genIdentity.hashIdentity).term;
  # A door registration that reads `user` alone.
  registration =
    ((genAlgebra.term genIdentity.hashIdentity).refId {
      declared = {
        site = "returns-a-guard";
        reads = [ "user" ];
      };
    }).right;
  entity = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
  binding = n: genIdentity.hashIdentity "argument-binding" [ "name" ] (_: n);
  # The hand-declared set the derived one is compared with.
  byHand = {
    nodeKinds = {
      host = true;
      user = true;
      greeting = false;
    };
  };
  suppliers = {
    ${entity "h"}.host = "h";
    ${entity "tux"}.user = "tux";
    ${entity "pingu"}.user = "pingu";
    ${binding "g"}.greeting = "hi";
  };
  rec0 = parent: key: x: bindings: {
    inherit parent key bindings;
    identity = entity x;
    marked = false;
  };
  containment = {
    h = rec0 null "host" "h" { };
    tux = rec0 "h" "user" "tux" { greeting = binding "g"; };
    pingu = rec0 "h" "user" "pingu" { };
  };
  user = x: {
    host = entity "h";
    user = entity x;
  };
  sources = {
    h.host = entity "h";
    tux = user "tux" // {
      greeting = binding "g";
    };
    pingu = user "pingu";
  };
  # One definition per list element, so an aspect of two definitions is written as two elements.
  relOf =
    {
      defs,
      member ? "a",
      cnf ? { },
      suppliers' ? suppliers,
      containment' ? containment,
      sources' ? sources,
    }:
    let
      values =
        (mkSchemaEval ({ modules = map (d: { config.aspects = d; }) defs; } // cnf)).config.aspects;
    in
    aspects.instancesFor (cnf // { keySemantics = keySemantics; }) values
      {
        suppliers = suppliers';
        containment = containment';
        cuts = { };
      }
      (
        builtins.mapAttrs (_: s: {
          members = [ member ];
          sources = s;
        }) sources'
      );
  keySemantics = {
    classOne.category = "class";
    classTwo.category = "class";
  };
  # The answer at one node: the marks delivered, "declined" (decided FALSE), or "undecided" (in neither
  # set, or a relation or entry that refuses).
  safe =
    x:
    let
      r = builtins.tryEval (builtins.deepSeq x x);
    in
    if r.success then r.value else "undecided";
  answerAt =
    r: n:
    safe (
      if r.reaches.${n} ? a then
        map (i: r.vertices.${i}.entry.description) r.reaches.${n}.a
      else if builtins.elem "a" r.declined.reaches.${n} then
        "declined"
      else
        "undecided"
    );
  answers =
    args:
    let
      r = relOf args;
    in
    builtins.mapAttrs (n: _: answerAt r n) (args.sources' or sources);
  one = cond: { defs = [ { a = guard cond { description = "a"; }; } ]; };
  atPingu = cond: (answers (one cond)).pingu;
  # An `If` in the body, read at `pingu`: the branch, or that the field refuses.
  branch =
    cond:
    (answers {
      defs = [
        { a = guard (has "host") { description = t.ifThenElse cond (t.lit "then") (t.lit "else"); }; }
      ];
    }).pingu;
  supplied = {
    has = one (has "greeting");
    hasNot = one (not (has "greeting"));
    anyAbsentFirst = one (any [
      (has "greeting")
      always
    ]);
    allPresentFirst = one (all [
      (has "host")
      (has "greeting")
    ]);
    eqHead = one (eq [ "greeting" ] "hi");
    eqBesideHas = one (any [
      (has "greeting")
      (eq [ "hots" ] "x")
      (has "host")
    ]);
    twoDefinitions.defs = [
      { a = guard (has "host") { description = "a"; }; }
      { a = guard (has "greeting") { classOne.marks = [ "g" ]; }; }
    ];
  };
in
{
  flake.tests.supplied-names = {
    # An absent coordinate some supplier supplies is FALSE, and `not` of it TRUE. RED (`open`): undecided
    # at `h` and `pingu` in every row but `eqHead`.
    test-an-absent-supplied-name-is-false = {
      expr = builtins.mapAttrs (_: answers) (removeAttrs supplied [ "twoDefinitions" ]);
      expected =
        let
          off = {
            h = "declined";
            pingu = "declined";
            tux = [ "a" ];
          };
          on = {
            h = [ "a" ];
            pingu = [ "a" ];
            tux = [ "a" ];
          };
        in
        {
          has = off;
          hasNot = {
            h = [ "a" ];
            pingu = [ "a" ];
            tux = "declined";
          };
          anyAbsentFirst = on;
          allPresentFirst = off;
          eqHead = off;
          eqBesideHas = on;
        };
    };
    # Each definition is decided for itself: `host`'s at every node, `greeting`'s at `tux` alone. RED
    # (`open`): the instance at `h` refuses.
    test-two-definitions-are-decided-alone =
      let
        r = relOf supplied.twoDefinitions;
        marks = n: map (i: (r.vertices.${i}.entry.classOne or null) != null) r.reaches.${n}.a;
      in
      {
        expr = safe {
          h = marks "h";
          tux = marks "tux";
        };
        expected = {
          h = [ false ];
          tux = [ true ];
        };
      };
    # An include below an instance is decided at the meet, and declined there. RED (`open`): `[ ]`.
    test-an-include-below-an-instance-is-declined =
      let
        r = relOf {
          defs = [
            {
              a = guard (has "host") {
                description = "a";
                includes = [ "b" ];
              };
              b = guard (has "greeting") { description = "b"; };
            }
          ];
        };
        nested = n: builtins.head (builtins.attrValues r.declined.nestedAt.${n});
      in
      {
        expr = {
          pingu = nested "pingu";
          tux = nested "tux";
        };
        expected = {
          pingu = [ "b" ];
          tux = [ ];
        };
      };
    # The derived set answers what the same names declared by hand answer, with equal instance ids.
    test-equal-to-the-hand-declared-set = {
      expr = builtins.mapAttrs (
        _: x:
        let
          open = relOf x;
          closed = relOf (x // { cnf = byHand; });
        in
        open.reaches == closed.reaches
        && open.declined == closed.declined
        && builtins.attrNames open.vertices == builtins.attrNames closed.vertices
      ) (removeAttrs supplied [ "eqBesideHas" ]);
      expected = {
        has = true;
        hasNot = true;
        anyAbsentFirst = true;
        allPresentFirst = true;
        eqHead = true;
        twoDefinitions = true;
      };
    };
    # A condition testing a name nobody supplies is undecided wherever the name stands, beside a supplied
    # name or not. RED (`short`): `greeting` first answers "declined", its negation `[ "a" ]`, and
    # `anyGreetingAlwaysHots` `[ "a" ]`.
    test-a-name-nobody-supplies-is-undecided = {
      expr = builtins.mapAttrs (_: atPingu) {
        alone = has "hots";
        negated = not (has "hots");
        greetingFirst = all [
          (has "greeting")
          (has "hots")
        ];
        hotsFirst = all [
          (has "hots")
          (has "greeting")
        ];
        negatedAll = not (all [
          (has "greeting")
          (has "hots")
        ]);
        anyGreetingAlwaysHots = any [
          (has "greeting")
          always
          (has "hots")
        ];
      };
      expected = {
        alone = "undecided";
        negated = "undecided";
        greetingFirst = "undecided";
        hotsFirst = "undecided";
        negatedAll = "undecided";
        anyGreetingAlwaysHots = "undecided";
      };
    };
    # The same for one of several definitions: the instance they share refuses at its content. RED (`short`):
    # `[ "a" ]`, the `host` definition served and the other dropped without a word.
    test-a-name-nobody-supplies-in-one-definition-refuses = {
      expr =
        (answers {
          defs = [
            { a = guard (has "host") { description = "a"; }; }
            {
              a = guard (all [
                (has "greeting")
                (has "hots")
              ]) { classOne.marks = [ "g" ]; };
            }
          ];
        }).pingu;
      expected = "undecided";
    };
    # `class` and `tags` are names like any other: no supplier supplies them here. RED (`own`):
    # "declined", and `[ "a" ]` negated. An `eq` over one still answers.
    test-class-and-tags-are-not-supplied = {
      expr = builtins.mapAttrs (_: atPingu) {
        class = has "class";
        tags = has "tags";
        classNegated = not (has "class");
        classTest = aspects.pred.class "nixos";
      };
      expected = {
        class = "undecided";
        tags = "undecided";
        classNegated = "undecided";
        classTest = "declined";
      };
    };
    # A body's `If`: the supplied name takes the else branch; a condition testing a name nobody supplies
    # refuses the field, in either order. RED (`open`): the first refuses. RED (`short`): `greetingFirst`
    # answers "else".
    test-an-if-in-a-body = {
      expr = builtins.mapAttrs (_: branch) {
        greeting = has "greeting";
        hots = has "hots";
        greetingFirst = all [
          (has "greeting")
          (has "hots")
        ];
        class = has "class";
      };
      expected = {
        greeting = [ "else" ];
        hots = "undecided";
        greetingFirst = "undecided";
        class = "undecided";
      };
    };
    # A framework states a name no scope supplies as an entry nobody uses as a source; its value is never
    # read. Unstated, the test is refused.
    test-a-name-is-stated-by-an-unused-entry =
      let
        fleet =
          extra:
          (answers (
            one (has "user")
            // {
              suppliers' = {
                ${entity "h"}.host = "h";
              }
              // extra;
              containment'.h = containment.h;
              sources' = { inherit (sources) h; };
            }
          )).h;
      in
      {
        expr = {
          unstated = fleet { };
          stated = fleet { "the kinds".user = throw "never read"; };
        };
        expected = {
          unstated = "undecided";
          stated = "declined";
        };
      };
    # What the caller owes, its second half unmet at ONE scope. Every name is in `suppliers`, and `tux`'s
    # handed `sources` leave out what its own containment record binds: the value reads FALSE there, and a
    # negated guard turns on. The relation cannot tell this from a scope without the value.
    test-a-scope-handed-without-its-binding-reads-false =
      let
        omitted = sources // {
          tux = user "tux";
        };
        at = cond: (answers (one cond // { sources' = omitted; })).tux;
      in
      {
        expr = {
          has = at (has "greeting");
          hasNot = at (not (has "greeting"));
          handedWhole = answerAt (relOf (one (has "greeting"))) "tux";
        };
        expected = {
          has = "declined";
          hasNot = [ "a" ];
          handedWhole = [ "a" ];
        };
      };
    # The same half unmet in TIME. The relation is built before a binding is made on `pingu`: it answers
    # for what it was handed, and a relation built after the binding answers otherwise. A binding made from
    # the first answer contradicts it, so a relation is built when its scopes hold everything bound on them.
    test-a-relation-built-before-a-binding-reads-false =
      let
        rule = one (not (has "greeting"));
        first = answers rule;
        bound = first.pingu == [ "a" ];
        second = answers (
          rule
          // {
            suppliers' = suppliers // (if bound then { ${binding "late"}.greeting = "late"; } else { });
            sources' =
              sources
              // (
                if bound then
                  {
                    pingu = sources.pingu // {
                      greeting = binding "late";
                    };
                  }
                else
                  { }
              );
          }
        );
      in
      {
        expr = {
          before = first.pingu;
          after = second.pingu;
        };
        expected = {
          before = [ "a" ];
          after = "declined";
        };
      };
    # A later stage's names go to the later relation: `first` decides whether a value is bound on `late`,
    # and each relation is handed the suppliers its own stage knows. One `suppliers` for both, whose entry
    # names depend on `first`'s answer, recurses: the names of every entry are read.
    test-a-later-names-go-to-the-later-relation =
      let
        defs = [
          {
            a = guard (has "greeting") { description = "a"; };
            p = guard (has "host") { description = "p"; };
          }
        ];
        stage = suppliers': sources': {
          inherit defs suppliers' sources';
          containment'.h = containment.h;
        };
        known = {
          ${entity "h"}.host = "h";
          "the vocabulary".greeting = null;
        };
        first = relOf (stage known { inherit (sources) h; } // { member = "p"; });
        firstA = answers (stage known { inherit (sources) h; });
        second = answers (
          stage (known // (if first.reaches.h ? p then { ${binding "late"}.greeting = "late"; } else { })) {
            inherit (sources) h;
            late = {
              host = entity "h";
              greeting = binding "late";
            };
          }
        );
      in
      {
        expr = { inherit firstA second; };
        expected = {
          firstA.h = "declined";
          second = {
            h = "declined";
            late = [ "a" ];
          };
        };
      };
    # No entry is forced to its names while every tested coordinate is present, or under a declared set.
    # Control: the same entry is read, and refuses, once a tested coordinate is absent.
    test-entries-are-read-only-for-an-absent-coordinate =
      let
        extra = {
          suppliers' = suppliers // {
            "the unread" = throw "read";
          };
        };
      in
      {
        expr = {
          present = (answers (one (has "host") // extra)).pingu;
          declared = (answers (one (has "greeting") // extra // { cnf = byHand; })).pingu;
          absent = (answers (one (has "greeting") // extra)).pingu;
        };
        expected = {
          present = [ "a" ];
          declared = "declined";
          absent = "undecided";
        };
      };
    # A guard whose condition the supplied names decide takes the coordinates it was written with, so what its
    # door returns may read `host`, which only the condition names. RED (the formals read off the decided
    # condition): `returned-reads-not-taken`, so "undecided".
    test-a-decided-guard-keeps-its-formals = {
      expr =
        (answers {
          defs = [
            {
              a = guard (any [
                (has "greeting")
                (has "host")
              ]) (t.ref registration);
            }
          ];
          cnf.ref = _: {
            right = {
              output = guard (has "host") { description = "a"; };
              scope = { };
            };
          };
        }).pingu;
      expected = [ "a" ];
    };
    # The set does not depend on which scopes are handed: one handed scope answers as its slice of three.
    test-one-scope-answers-as-its-slice = {
      expr = builtins.mapAttrs (
        _: x:
        (relOf (x // { sources' = { inherit (sources) pingu; }; })).reaches.pingu == (relOf x).reaches.pingu
      ) supplied;
      expected = builtins.mapAttrs (_: _: true) supplied;
    };
    # The mint and the vocabulary hold no suppliers, so they keep the open world's refusal.
    test-the-mint-holds-no-suppliers =
      let
        a = (one (has "greeting")).defs;
        g = (builtins.head a).a;
        refuses = x: !(builtins.tryEval (builtins.deepSeq x x)).success;
        mint =
          context: src:
          (aspects.instanceOf { } { } {
            aspect = aspects.aspectId [ ] { name = "a"; };
            inherit context;
            sources = src;
          } g).entry.description;
      in
      {
        expr = {
          mint = refuses (mint { host = "h"; } { host = entity "h"; });
          fired = refuses ((aspects.mkGuardVocab { }).applyGuard { host = "h"; } g);
          supplied = mint { greeting = "hi"; } { greeting = binding "g"; };
        };
        expected = {
          mint = true;
          fired = true;
          supplied = "a";
        };
      };
  };
}
