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

  # A declared key with a wrong value is refused where that key is read, which delivering a class does not. So a wrong `name`
  # or option of a plain definition is its reader's too, and only what an identity is made of refuses who uses the aspect.
  ofDeclaredKeys = [
    "id"
    "key"
    "meta"
  ];
  # the undeclared keys that a plain definition refuses
  undeclared = rec {
    open = [
      "class"
      "class-below"
      "class-forced"
      "class-if"
      "context-function"
      "context-function-below"
      "derivation"
      "derivation-below"
      "function-throws"
      "functor"
      "leaf"
      "leaf-deep"
      "module-function-typo"
      "nested-guard-typo"
      "nested-includes"
      "refusal-value"
      "set-if-odd"
      "throws"
      "throws-below"
      "throws-beside-a-leaf"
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
  # What a module function says beside a guard is judged where it is applied (lib/module-fold.nix `judged`). A nested aspect whose
  # value throws is no mistake of a name and nobody reads it, so it stays unread, where a set there is refused with what it
  # throws. A list of a nested aspect that is no list is served as in a set beside a guard.
  besideAGuard = {
    open = unread ++ [
      "function-throws"
      "nested-includes"
    ];
    recursive = unread ++ [ "nested-includes" ];
    closed = ofDeclaredKeys;
  };
  unread = ofDeclaredKeys ++ [
    "throws"
    "throws-below"
  ];
  # A set beside a guard: two are older than any function there. The module function at an undeclared key, and the list of a
  # nested aspect that is no list.
  setBesideAGuard = {
    open = ofDeclaredKeys ++ [
      "function-throws"
      "module-function-typo"
      "nested-includes"
    ];
    closed = ofDeclaredKeys;
    recursive = ofDeclaredKeys ++ [ "nested-includes" ];
  };
  # A copy is not merged again, so what an edit says at a declared key is as raw as beside a guard. A wrong list is refused by who
  # follows it (gen-delivery), which this table does not ask. Nothing applies a module function below a copy.
  onACopy =
    let
      lists = [
        "list-context-function"
        "list-guard-typo"
      ];
    in
    {
      open = setBesideAGuard.open ++ lists;
      closed = setBesideAGuard.closed ++ lists ++ [ "list-function-typo" ];
      recursive = setBesideAGuard.recursive ++ lists ++ [ "list-function-typo" ];
    };
  # A guard by hand takes its body as data, so it refuses at a class and in a list what a definition may say there.
  byHand = {
    open = {
      silent = ofDeclaredKeys ++ [
        "function-throws"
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
        "list-function-typo"
        "nested-includes"
      ];
      refused = dataAlone;
    };
  };
  dataAlone = [
    "set-if-not"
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
    function = silent (mapAttrs (_: _: [ "key" ]) gates) // {
      # the gate refuses a name that a function says under a false condition too
      closed = {
        silent = [ "key" ];
        refused = [ "set-if-not" ];
      };
    };
    function-beside-a-set = expected.function;
    copy = mapAttrs (_: silent: {
      inherit silent;
      refused = [ "list-if" ];
    }) onACopy;
    copy-forced = expected.copy;
    copy-of-a-copy = expected.copy;
    copy-beside-a-guard = silent setBesideAGuard;
    copy-and-function-beside-a-guard = silent setBesideAGuard;
    set-beside-a-guard = silent setBesideAGuard;
    nested-set-beside-a-guard = silent {
      inherit (setBesideAGuard) open recursive;
      closed = setBesideAGuard.open;
    };
    # below the listed key `kid` the gate `closedKeys` is off
    nested-function-beside-a-guard = silent (besideAGuard // { closed = besideAGuard.open; });
    function-beside-a-guard = silent besideAGuard;
    function-beside-a-guard-that-is-off = silent besideAGuard;
    function-beside-a-guard-for-those-below = silent besideAGuard;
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
          // expected.${road}.${gate} or { }
        );
      };
    }) (attrNames roads)
  ) (attrNames gates);
  readers = map (gate: {
    name = "test-${gate}-only-who-uses-it-is-refused";
    value = {
      expr = {
        beside = mapAttrs (r: _: others gate r) (atEach besides null);
        # the same question of a plain definition: a gate that is closed refuses the name to everybody
        plain = builtins.elem "class" (others gate "plain");
      };
      expected = {
        # A set under such a condition is no definition for anybody. Below the aspect it is a key that does not open, which
        # is for who uses the aspect, unless a gate asks for its name.
        beside =
          atEach besides [ ]
          // atEach (

            [
              "copy-and-function-beside-a-guard"
              "copy-beside-a-guard"
              "set-beside-a-guard"
            ]
            ++ (if gate == "open" then [ ] else [ "nested-set-beside-a-guard" ])
          ) [ "set-if-odd" ];
        plain = gate != "open";
      };
    };
  }) (attrNames gates);
  # Words at `foo` that reach the aspect another way than in a set that a function returns, beside a function that says something
  # right at the same key, or says it under a false condition. `right`: the same ways with right words.
  m = x: { T.marks = [ x ]; };
  f = v: { lib, ... }: v;
  on = args.aspects.guard (args.aspects.pred.has "desk");
  ways =
    { file, words }:
    {
      a-file = f { imports = [ file ]; };
      a-path-in-a-string = f { imports = [ (toString file) ]; };
      a-set-in-imports = f { imports = [ words ]; };
      beside-imports = f (words // { imports = [ ]; });
      beside-a-config = f {
        config = m "r";
        imports = [ file ];
      };
      required = f { require = [ words ]; };
      required-function = f { require = [ (f words) ]; };
    };
  lost.foo.X.marks = [ "lost" ];
  good.foo = m "k";
  groupOf = a: builtins.groupBy (x: if x == "refused" then x else "served") (builtins.attrValues a);
  saidBy =
    gate: first: ways:
    mapAttrs (
      _: w:
      caught (
        (reading gate roads.plain [
          (on (m "G"))
          (f first)
          w
        ]).said
          "d"
      )
    ) ways;
  said = {
    beside-right-words = mapAttrs (
      gate: _:
      saidBy gate (m "r" // good) (
        ways {
          file = ../fixtures/said/misspelt.nix;
          words = lost;
        }
        // {
          a-file-that-is-a-function = f { imports = [ ../fixtures/said/misspelt-function.nix ]; };
        }
      )
    ) gates;
    beside-words-under-a-false-condition = mapAttrs (
      gate: _:
      saidBy gate
        (args.genMerge.mkMerge [
          (m "r")
          (args.genMerge.mkIf false good)
        ])
        (ways {
          file = ../fixtures/said/misspelt.nix;
          words = lost;
        })
    ) gates;
    right = mapAttrs (
      gate: _:
      saidBy gate (m "r" // good) (ways {
        file = ../fixtures/said/right.nix;
        words = good;
      })
    ) (removeAttrs gates [ "closed" ]);
  };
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
    # A misspelling under a property in a guard by hand is its user's alone. What throws there is met where the guard is checked, so
    # it stops the tree for everybody, as a value that throws with no property round it does. A set beside a guard stops its user.
    test-who-is-stopped-by-a-property-in-a-guard = {
      expr =
        let
          inherit (args.genMerge) mkForce mkIf;
          who =
            write: X:
            let
              r = reading "open" roads.plain (write (m "r" // { inherit X; }));
            in
            {
              user = caught (r.said "d") == "refused";
              others = caught (r.said "o") == "refused";
            };
          each =
            write:
            mapAttrs (_: who write) {
              misspelt = mkForce lost.foo.X;
              no-boolean = mkIf "s" lost.foo.X;
              condition-throws = mkIf (throw "c") lost.foo.X;
              forced-throws = mkForce (throw "v");
            };
        in
        {
          guard = each (w: [ (on w) ]);
          beside = each (w: [
            (on (m "G"))
            w
          ]);
        };
      expected =
        let
          one = {
            user = true;
            others = false;
          };
          everybody = {
            user = true;
            others = true;
          };
        in
        {
          guard = {
            misspelt = one;
            no-boolean = one;
            condition-throws = everybody;
            forced-throws = everybody;
          };
          beside = {
            misspelt = one;
            no-boolean = one;
            condition-throws = one;
            forced-throws = one;
          };
        };
    };
    test-words-that-come-another-way = {
      expr = mapAttrs (_: mapAttrs (_: answersOf: attrNames (groupOf answersOf))) said;
      expected = {
        beside-right-words = mapAttrs (_: _: [ "refused" ]) gates;
        beside-words-under-a-false-condition = mapAttrs (_: _: [ "refused" ]) gates;
        right = mapAttrs (_: _: [ "served" ]) (removeAttrs gates [ "closed" ]);
      };
    };
    # A plain aspect of this kind has no end, for the graph either, so it is no program of the table.
    test-a-value-that-holds-itself = {
      expr = mapAttrs (
        gate: _:
        let
          kid = m "k" // {
            again = kid;
          };
          has =
            x:
            caught (
              (reading gate roads.plain [
                (on (m "G"))
                x
              ]).said
                "d"
            );
        in
        {
          set = has (m "r" // { foo = kid; });
          function = has (f (m "r" // { foo = kid; }));
        }
      ) gates;
      expected = mapAttrs (_: _: {
        set = "refused";
        function = "refused";
      }) gates;
    };
    # what the twins rest on
    test-what-a-plain-definition-refuses = {
      expr = mapAttrs (gate: _: filter (p: twinOf gate "plain" p == "refused") names) gates;
      expected = mapAttrs (_: sort) {
        open = always ++ ofDeclaredKeys ++ undeclared.open;
        recursive =
          always
          ++ ofDeclaredKeys
          ++ undeclared.recursive
          ++ [
            "list-derivation"
            "list-function-typo"
            "list-number-at-key"
            "list-typo"
          ];
        closed =
          always
          ++ ofDeclaredKeys
          ++ undeclared.closed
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
