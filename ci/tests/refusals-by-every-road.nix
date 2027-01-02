# WHAT A PLAIN DEFINITION REFUSES IS REFUSED BY EVERY ROAD INTO THE ASPECT, or is named here. Programs, roads and how to add
# one: ci/fixtures/refusals-by-every-road.nix. What each refusal says: ci/tests-error-roads.nix.
#
# `silent`: the twin refuses the program, and on this road the desk is given the good content without a word. `refused`: the
# twin is served and this road refuses. `other`: both are served and the content differs. Nothing is left out: a program in
# none of the three answers as its twin. `silent` is a debt, except for `ofDeclaredKeys`.
args:
let
  inherit (import ../fixtures/refusals-by-every-road.nix args)
    gates
    roads
    programs
    reading
    caught
    sort
    ;
  inherit (builtins)
    attrNames
    concatMap
    filter
    listToAttrs
    mapAttrs
    ;
  names = attrNames programs;
  # every answer once: what desk `d` has, and whether anybody else is refused
  answers = mapAttrs (
    gate: _:
    mapAttrs (
      _: road:
      mapAttrs (
        _: w:
        let
          at = reading gate road;
          r = at (road.write w);
          others = caught (r.said "o") != [ "y" ] || caught r.graph == "refused";
        in
        {
          inherit others;
          got = caught (r.said "d");
          ${if road ? twin then "twin" else null} = caught ((at (road.twin w)).said "d");
        }
      ) programs
    ) roads
  ) gates;
  twinOf =
    gate: road: p:
    answers.${gate}.${road}.${p}.twin or answers.${gate}.plain.${p}.got;
  row =
    gate: road:
    let
      those = f: filter (p: f (twinOf gate road p) answers.${gate}.${road}.${p}.got) names;
      right = twin: sort (twin ++ roads.${road}.also or [ ]);
    in
    {
      silent = those (twin: got: twin == "refused" && got != "refused");
      refused = those (twin: got: twin != "refused" && got == "refused");
      other = those (twin: got: twin != "refused" && got != "refused" && got != right twin);
    };
  # the programs for which somebody is refused who does not use the aspect: the other desk, or the graph
  others = gate: road: filter (p: answers.${gate}.${road}.${p}.others) names;

  # A declared key with a wrong value is refused where that key is read, which delivering a class does not.
  ofDeclaredKeys = [
    "id"
    "key"
    "meta"
    "name"
    "option"
  ];
  # what a module function says beside a guard is judged by nobody
  besideAGuard = rec {
    open = ofDeclaredKeys ++ [
      "class"
      "class-below"
      "class-forced"
      "class-if"
      "context-function"
      "context-function-below"
      "derivation"
      "derivation-below"
      "functor"
      "leaf"
      "leaf-deep"
      "module-function-typo"
      "nested-guard-typo"
      "nested-includes"
      "refusal-value"
    ];
    recursive = open ++ [
      "fields-of-a-guard"
      "includes-misspelt"
      "leaf-null"
      "list"
      "module-function"
      "null"
      "number"
      "string"
      "underscored"
    ];
    closed = recursive ++ [
      "class-if-not"
      "good-nested"
      "nested-description"
      "nested-guard"
    ];
  };
  nestedBesideAGuard = rec {
    # below the listed key `kid` the gate `closedKeys` is off, and a number or a list is an orphan leaf
    open = besideAGuard.open ++ [
      "fields-of-a-guard"
      "includes-misspelt"
      "list"
      "number"
      "string"
      "underscored"
    ];
    closed = open;
    inherit (besideAGuard) recursive;
  };
  # A set beside a guard: two are older than any function there. The module function at an undeclared key, and the list of a
  # nested aspect that is no list.
  setBesideAGuard = {
    open = ofDeclaredKeys ++ [
      "module-function-typo"
      "nested-includes"
    ];
    closed = ofDeclaredKeys;
    recursive = ofDeclaredKeys ++ [ "nested-includes" ];
  };
  # A guard by hand takes its body as data, so it refuses at a class and in a list what a definition may say there, and it
  # judges no value that stands under a property.
  byHand = {
    open = {
      silent = ofDeclaredKeys ++ [
        "class-forced"
        "class-if"
        "module-function-typo"
        "nested-includes"
      ];
      refused = dataAlone ++ [ "list-derivation" ];
    };
    closed = {
      silent = ofDeclaredKeys ++ [ "list-function-typo" ];
      refused = dataAlone;
    };
    recursive = {
      silent = ofDeclaredKeys ++ [
        "class-forced"
        "class-if"
        "nested-includes"
      ];
      refused = dataAlone ++ [ "list-derivation" ];
    };
  };
  dataAlone = [
    "channel-function"
    "class-context-function"
    "class-list"
    "class-null"
    "class-number"
    "class-string"
    "list-if"
  ];
  silent = by: mapAttrs (_: silent: { inherit silent; }) by;
  expected = {
    plain = silent (mapAttrs (_: _: [ ]) gates);
    guard = byHand;
    # `key` is a word of the module that the function returns
    function = silent (mapAttrs (_: _: [ "key" ]) gates);
    function-beside-a-set = expected.function;
    set-beside-a-guard = silent setBesideAGuard;
    nested-set-beside-a-guard = silent {
      inherit (setBesideAGuard) open recursive;
      closed = setBesideAGuard.open;
    };
    nested-function-beside-a-guard = silent nestedBesideAGuard;
    function-beside-a-guard = silent besideAGuard;
    function-beside-a-guard-that-is-off = silent besideAGuard;
    two-functions-beside-a-guard = silent besideAGuard;
    function-and-set-beside-a-guard = silent besideAGuard;
    function-of-config-beside-a-guard = silent besideAGuard;
    function-with-properties-beside-a-guard = silent besideAGuard;
    function-with-config-beside-a-guard = silent besideAGuard;
    function-with-an-import-beside-a-guard = silent besideAGuard;
  };
  besides = filter (r: builtins.match ".*beside-a-guard.*" r != null) (attrNames roads);
  atEach = l: value: listToAttrs (map (name: { inherit name value; }) l);
  rows = concatMap (
    gate:
    map (road: {
      name = "test-${gate}-${road}";
      value = {
        expr = row gate road;
        expected = mapAttrs (_: sort) (
          {
            silent = [ ];
            refused = [ ];
            other = [ ];
          }
          // expected.${road}.${gate}
        );
      };
    }) (attrNames roads)
  ) (attrNames gates);
  readers = map (gate: {
    name = "test-${gate}-only-who-uses-it-is-refused";
    value = {
      expr = {
        beside = mapAttrs (r: _: others gate r) (atEach besides null);
        # the same question where the tree itself is refused, so everybody is
        plain = builtins.elem "class" (others gate "plain");
      };
      expected = {
        beside = atEach besides [ ];
        plain = true;
      };
    };
  }) (attrNames gates);
  always = [
    "class-conflict"
    "cut-number"
    "cut-unknown"
    "list-context-function"
    "list-guard-typo"
    "list-set"
    "list-string"
    "list-unknown"
  ];
in
{
  flake.tests.refusals-by-every-road = listToAttrs (rows ++ readers) // {
    # what the twins rest on
    test-what-a-plain-definition-refuses = {
      expr = mapAttrs (gate: _: filter (p: twinOf gate "plain" p == "refused") names) gates;
      expected = mapAttrs (_: sort) {
        open = always ++ besideAGuard.open;
        recursive = always ++ besideAGuard.recursive;
        closed =
          always
          ++ besideAGuard.closed
          ++ [
            "list-derivation"
            "list-function-typo"
            "list-number-at-key"
            "list-typo"
          ];
      };
    };
  };
}
