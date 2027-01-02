# WHAT THE REFUSALS OF ci/tests/refusals-by-every-road.nix SAY: the aspect, the key and the remedy, the same by each road in
# `roadsThatSaySo`. On the error plane for the reason that ci/tests-error.nix gives. A road is added here once it refuses.
{ lib, ... }@args:
let
  inherit (import ./fixtures/refusals-by-every-road.nix args) roads programs reading;
  exactly = msg: "^" + lib.escapeRegex msg + "$";
  roadsThatSaySo = [
    "plain"
    "copy"
    "copy-beside-a-guard"
    "set-beside-a-guard"
    "function-beside-a-guard"
  ];

  closed =
    at: key:
    "gen-aspects: aspect `${at}`: undeclared aspect key '${key}' (closed-key gate on; declare it in keySemantics or list it in freeformKeys)";
  recursive =
    at: key:
    "gen-aspects: aspect `${at}`: undeclared aspect key '${key}' (value is not a nested aspect — a closed aspect vocabulary admits an undeclared key only as a namespace attrset that recurses to a declared class/channel/facet; a primitive/function/list value here is a typo or misplaced content). Declare it in keySemantics, or nest it under a declared key.";
  orphan =
    type: below: key:
    "gen-aspects: aspect `x`: orphan leaf at `x.${below}.${key}` (a value of type ${type} below the undeclared key path `${below}` is neither class content nor an aspect). Declare the key — a keySemantics class/channel/facet, or a schema extension `schema.aspect.options.<key>` — or correct its spelling. Declared class keys: T, U.";
  closure =
    at: key:
    "gen-aspects: aspect `${at}`: a context closure reached a gen-aspects-typed position. gen-aspects holds first-order guards only; a closure crosses the gen-rules door. Declare the aspect through the framework's surface, so that gen-rules' lowering turns the closure into a door node, or write it as a guard term (`guard (pred.has <coordinate>) <body>`). If the closure sits in the result of a module function written at an aspect position (`{ config, ... }: { includes = [ ({ thimble, ... }: …) ]; }`), the lowering reaches it only where the framework mounts gen-rules' registration table inside the aspect submodule (`cnf.aspectModules`); without that mount the closure arrives here unlowered. A closure that reads none of the module function's arguments can also be written beside the function instead of inside it. If `${key}` is an undeclared class key holding a module function, declare `${key}` in the aspect schema (`cnf.keySemantics.${key}.category = \"class\"`).";
  functor = "gen-aspects: aspect `x.foo`: an attrset whose `__functor` yields a context closure reached an aspect position. A submodule reads an attrset definition as config, so nothing would be delivered, and gen-rules' lowering does not lower a functor at an aspect position. Write it as a lambda closure (`{ thimble, ... }: { ... }`), or have the framework lower its own form first.";
  refusalValue = "gen-aspects: aspect `x.foo`: a refusal value reached an aspect position: an Either refusal (`{ left = { code; witness; }; }`, gen-algebra / gen-rules) with code `c`, not an aspect. A call that returns its refusals as values refused, and its result was placed here unread; read the refusal where it was returned. A context closure crosses the gen-rules door: declare the aspect through the framework's surface, so that gen-rules' lowering turns the closure into a door node, or write it as a guard term.";

  # Beside a guard by a set, a derivation is carried whole, so it is named at its `type`, and a refusal value is a set as any other.
  says = {
    open = {
      class = orphan "list" "X" "marks";
      class-forced = says.open.class;
      class-if = says.open.class;
      class-below = orphan "list" "foo.X" "marks";
      context-function = closure "x.foo" "foo";
      context-function-below = closure "x.foo.bar" "bar";
      derivation = orphan "string" "foo" "drvPath";
      derivation-below = orphan "string" "foo.bar" "drvPath";
      inherit functor;
      leaf = orphan "int" "foo" "bar";
      leaf-deep = orphan "string" "foo.bar" "baz";
      module-function-typo = says.open.class-below;
      nested-guard-typo = says.open.class-below;
      refusal-value = refusalValue;
    };
    recursive = {
      class = recursive "x.X" "marks";
      class-forced = says.recursive.class;
      class-if = says.recursive.class;
      class-below = recursive "x.foo.X" "marks";
      context-function = recursive "x" "foo";
      context-function-below = recursive "x.foo" "bar";
      derivation = recursive "x.foo" "drvPath";
      derivation-below = recursive "x.foo.bar" "drvPath";
      fields-of-a-guard = recursive "x" "condition";
      inherit functor;
      includes-misspelt = recursive "x" "include";
      leaf = recursive "x.foo" "bar";
      leaf-deep = recursive "x.foo.bar" "baz";
      leaf-null = says.recursive.leaf;
      list = recursive "x" "foo";
      module-function = recursive "x" "foo";
      module-function-typo = recursive "x" "foo";
      nested-guard-typo = says.recursive.class-below;
      null = recursive "x" "foo";
      number = recursive "x" "foo";
      refusal-value = refusalValue;
      string = recursive "x" "foo";
      underscored = recursive "x" "__foo";
    };
    # the gate names the first key, whatever stands there
    closed =
      lib.genAttrs [
        "class"
        "class-forced"
        "class-if"
        "class-if-not"
      ] (_: closed "x" "X")
      // lib.genAttrs [
        "class-below"
        "context-function"
        "context-function-below"
        "derivation"
        "derivation-below"
        "functor"
        "good-nested"
        "leaf"
        "leaf-deep"
        "leaf-null"
        "list"
        "module-function"
        "module-function-typo"
        "nested-description"
        "nested-guard"
        "nested-guard-typo"
        "nested-includes"
        "null"
        "number"
        "refusal-value"
        "string"
      ] (_: closed "x" "foo")
      // {
        fields-of-a-guard = closed "x" "condition";
        includes-misspelt = closed "x" "include";
        underscored = closed "x" "__foo";
      };
  };
  aSet = {
    open = {
      derivation = orphan "string" "foo" "type";
      derivation-below = orphan "string" "foo.bar" "type";
      refusal-value = orphan "string" "foo.left" "code";
    };
    recursive = {
      derivation = recursive "x.foo" "type";
      derivation-below = recursive "x.foo.bar" "type";
      refusal-value = recursive "x.foo.left" "code";
    };
    closed = { };
  };
  # silent there today (ci/tests/refusals-by-every-road.nix `setBesideAGuard`)
  silent = lib.genAttrs [ "copy" "copy-beside-a-guard" "set-beside-a-guard" ] (_: {
    open = [ "module-function-typo" ];
  });
in
{
  flake.testsError.an-order-around-a-set-in-a-function =
    let
      inherit (args.genMerge) mkBefore;
      beside =
        gate: v:
        (reading gate roads.function-with-config-beside-a-guard (
          roads.function-with-config-beside-a-guard.write v
        )).said
          "d";
      refused = gate: {
        expr = beside gate (mkBefore {
          T.marks = [ "r" ];
        });
        expectedError.msg = exactly "gen-aspects: aspect `x`: a module function of this aspect puts mkOrder, mkBefore or mkAfter around a whole set of definitions. An order places the elements of a list: write it around the list, as in `includes = mkBefore [ … ]`.";
      };
    in
    {
      test-open = refused "open";
      test-closed = refused "closed";
      test-recursive = refused "recursive";
      # the way out that the text names
      test-around-the-list = {
        expr = beside "closed" {
          T.marks = [ "r" ];
          includes = mkBefore [ "y" ];
        };
        expected = [
          "G"
          "r"
        ];
      };
    };
  flake.testsError.refusals-by-every-road = lib.listToAttrs (
    lib.concatMap (
      road:
      lib.concatMap (
        gate:
        lib.mapAttrsToList
          (p: msg: {
            name = "test-${gate}-${road}-${p}";
            value = {
              expr = (reading gate roads.${road} (roads.${road}.write programs.${p})).said "d";
              expectedError.msg = exactly msg;
            };
          })
          (
            removeAttrs (
              says.${gate}
              // (
                if road == "set-beside-a-guard" then
                  aSet.${gate}
                else if road == "copy-beside-a-guard" then
                  # a derivation that an edit wrote is a set as any other
                  removeAttrs aSet.${gate} [
                    "derivation"
                    "derivation-below"
                  ]
                else
                  { }
              )
            ) (silent.${road}.${gate} or [ ])
          )
      ) (lib.attrNames says)
    ) roadsThatSaySo
  );
}
