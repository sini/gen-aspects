# A key whose reading throws stops whoever asks for it, or reaches an aspect above it, with its own error,
# and the walk stops nobody else (`lib/walk.nix` `walkSkipping`). A condition the author wrote, and this
# library's own refusals, throw alike there. An aspect whose `includes` throws, or a nested one whose content
# throws, is contained the same way where the facts read every aspect (`lib/facts.nix` `eachContained`).
{
  lib,
  mkSchemaEval,
  aspects,
  ...
}:
let
  cnf.keySemantics.nixos.category = "class";
  boom = throw "ed's condition fired";
  factsOf = factsWith { };
  factsWith =
    closed: tree:
    aspects.graphFacts (cnf // closed)
      (mkSchemaEval (
        closed
        // {
          fixtureKeySemantics = cnf.keySemantics;
          modules = map (t: { config.aspects = t; }) [
            {
              e.nixos = { };
              ed.nixos = { };
              igloo.includes = [ "e" ];
              asks.includes = [
                "e"
                "ed/kid"
              ];
              below.includes = [ "ed/kid/low" ];
              byRef.includes = [
                (aspects.keyRef {
                  origin = [ ];
                  path = [
                    "ed"
                    "kid"
                  ];
                })
              ];
            }
            tree
          ];
        }
      )).config.aspects;
  read =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "REFUSED";
  others = facts: {
    igloo = read facts.includesOf.igloo;
    ed = read facts.includesOf.ed;
    id = read facts.nodeIdOf.e;
    dead = read facts.deadNested;
  };
  served = {
    igloo = [ "e" ];
    ed = [ ];
    id = "e";
    dead = [ ];
  };
  # Forms of `kid` where a condition throws.
  forms = {
    condition = lib.mkIf boom { };
    besideFunction = lib.mkMerge [
      ({ config, ... }: { nixos = { }; })
      (lib.mkIf boom { })
    ];
    under = lib.mkIf boom (lib.mkForce { });
    behind = lib.mkIf true (lib.mkIf boom { nixos = { }; });
    data = lib.mkIf boom "text";
    merged = lib.mkMerge [
      { nixos = { }; }
      (lib.mkIf boom { })
    ];
    guard = lib.mkIf boom ({ host, ... }: { nixos = { }; });
  };
  broken = factsOf { ed.kid = forms.condition; };
  relations = [
    "deliversOf"
    "foreignIncludesOf"
    "includeDigestsOf"
    "includeSitesOf"
    "includesOf"
    "nodeData"
    "nodeIdOf"
    "registry"
    "treeEdgesOf"
    "unresolvedIncludesOf"
  ];
in
{
  flake.tests.undecided-key = {
    test-a-throwing-condition-refuses-only-the-aspect-holding-it = {
      expr = builtins.mapAttrs (
        _: kid:
        others (factsOf {
          ed.kid = kid;
        })
      ) forms;
      expected = builtins.mapAttrs (_: _: served // { ed = "REFUSED"; }) forms;
    };

    # Gen's own refusals, and any other throw: `e` answers, `ed` is refused and not served without them.
    test-any-other-throw-refuses-the-aspect-holding-it = {
      expr =
        let
          of = closed: tree: others (factsWith closed tree);
          port = 80;
        in
        {
          misspeltClass = of { } { ed.nixoss.port = port; };
          misspeltBesideCondition = of { } {
            ed.nixoss = lib.mkMerge [
              { inherit port; }
              (lib.mkIf boom { })
            ];
          };
          closedKey = of { closedKeys = true; } { ed.nixoss = { }; };
          closedKeyUnderCondition = of { closedKeys = true; } { ed.nixoss = lib.mkIf boom { }; };
          bareClosure = of { } { ed.kid = { host, ... }: { nixos = { }; }; };
          value = of { } { ed.kid = boom; };
          valueBesideCondition = of { } {
            ed.kid = lib.mkMerge [
              boom
              (lib.mkIf boom { })
            ];
          };
          notABoolean = of { } { ed.kid = lib.mkIf "no" { }; };
          writtenKey = of { } { ed.key = "x"; };
          writtenId = of { } { ed.id_hash = "x"; };
          writtenChain = of { } { ed.meta.aspect-chain = [ "e" ]; };
          writtenChainBelow = of { } { ed.sub.meta.aspect-chain = [ "e" ]; };
          subKey = of { } { ed.sub.key = "x"; };
          subName = of { } { ed.sub.name = 80; };
          subLowKey = of { } { ed.sub.low.key = "x"; };
          besideKey = of { } {
            ed.kid = lib.mkMerge [
              { key = "x"; }
              (lib.mkIf boom { })
            ];
          };
          besideId = of { } {
            ed.kid = lib.mkMerge [
              { id_hash = "x"; }
              (lib.mkIf boom { })
            ];
          };
          besideDescription = of { } {
            ed.kid = lib.mkMerge [
              { description = 80; }
              (lib.mkIf boom { })
            ];
          };
          besideChain = of { } {
            ed.kid = lib.mkMerge [
              { meta.aspect-chain = [ "e" ]; }
              (lib.mkIf boom { })
            ];
          };
          besideLowKey = of { } {
            ed.kid = lib.mkMerge [
              { low.key = "x"; }
              (lib.mkIf boom { })
            ];
          };
          offBeside = of { } {
            ed.kid = lib.mkMerge [
              (lib.mkIf false { })
              (lib.mkIf boom { })
            ];
          };
          assertion = of { } {
            ed.kid =
              assert false;
              { };
          };
        };
      expected = builtins.mapAttrs (_: _: served // { ed = "REFUSED"; }) {
        misspeltClass = null;
        misspeltBesideCondition = null;
        closedKey = null;
        closedKeyUnderCondition = null;
        bareClosure = null;
        value = null;
        valueBesideCondition = null;
        notABoolean = null;
        assertion = null;
        subKey = null;
        subName = null;
        subLowKey = null;
        besideKey = null;
        besideId = null;
        besideDescription = null;
        besideChain = null;
        besideLowKey = null;
        offBeside = null;

        writtenKey = null;
        writtenId = null;
        writtenChain = null;
        writtenChainBelow = null;
      };
    };

    # A description is no key the walk has to decide: nobody who doesn't read it is refused for it, as in nixpkgs. The reader still is.
    # RED where the walk opens it: `ed` refused in each.
    test-a-description-nobody-reads-refuses-nobody = {
      expr =
        let
          of =
            tree:
            let
              facts = factsWith { } tree;
              read = v: (builtins.tryEval (builtins.deepSeq v v)).success;
            in
            {
              served = (others facts).ed != "REFUSED";
              read = read facts.nodeData.ed.description && read (facts.nodeData.${"ed/sub"}.description or "");
            };
        in
        {
          throws = of { ed.description = boom; };
          noString = of { ed.description = 80; };
          below = of { ed.sub.description = 80; };
          written = of { ed.description = "d"; };
        };
      expected =
        let
          lost = {
            served = true;
            read = false;
          };
        in
        {
          throws = lost;
          noString = lost;
          below = lost;
          written = {
            served = true;
            read = true;
          };
        };
    };

    # The value keeps throwing: a program that looks into it gets no made-up answer.
    test-looking-into-the-value-is-refused = {
      expr =
        let
          v =
            (mkSchemaEval {
              fixtureKeySemantics = cnf.keySemantics;
              modules = [ { config.aspects.ed.kid = lib.mkIf boom { low = { }; }; } ];
            }).config.aspects.ed.kid;
        in
        map read [
          (v ? low)
          (v.low or "none")
          (builtins.attrNames v)
          (builtins.isAttrs v)
        ];
      expected = [
        "REFUSED"
        "REFUSED"
        "REFUSED"
        "REFUSED"
      ];
    };

    # "ABSENT" would be the silent wrong answer.
    test-every-relation-refuses-the-undecided-name = {
      expr = {
        relations = lib.genAttrs relations (n: read (broken.${n}."ed/kid" or "ABSENT"));
        node = read (builtins.elem "ed/kid" broken.nodes);
        parent = read (broken.parentOf."ed/kid" or "ABSENT");
        asks = read broken.includesOf.asks;
        below = read broken.includesOf.below;
        byRef = read broken.includesOf.byRef;
        # The kind of a reference is known; only where it points is not.
        kinds = read (map (s: s.kind) broken.includeSitesOf.asks);
      };
      expected = {
        relations = lib.genAttrs relations (_: "REFUSED");
        node = true;
        parent = "ed";
        asks = "REFUSED";
        below = "REFUSED";
        byRef = "REFUSED";
        kinds = [
          "local"
          "local"
        ];
      };
    };

    # The key can be read, and something inside `ed/kid` throws: `ed` does not deliver it and is served, whoever
    # reaches `ed/kid` meets the error, and no view that reads every aspect says "absent" or "dead".
    test-throwing-content-refuses-only-who-reaches-it = {
      expr =
        let
          row =
            kid:
            let
              f = factsOf { ed.kid = kid; };
            in
            others f
            // {
              kid = read f.includesOf."ed/kid";
              delivers = read f.deliversOf."ed/kid";
              listed = read (builtins.elem "ed/kid" f.nodes);
              whoIncludesE = read (
                builtins.filter (n: builtins.elem "e" f.includesOf.${n}) [
                  "ed"
                  "ed/kid"
                  "igloo"
                ]
              );
            };
          own = factsOf { ed.includes = boom; };
        in
        {
          includes = row { includes = boom; };
          includesUnderCondition = row { includes = lib.mkIf boom [ "e" ]; };
          includesOfContent = row { includes = [ { includes = boom; } ]; };
          moduleConfig = row ({ config, ... }: { config = lib.mkIf boom { nixos = { }; }; });
          class = row { nixos = boom; };
          own = others own // {
            digests = read (own.includeDigestsOf.ed or "ABSENT");
          };
        };
      expected =
        let
          unread = served // {
            kid = "REFUSED";
            delivers = "REFUSED";
            listed = true;
            whoIncludesE = "REFUSED";
          };
        in
        {
          includes = unread;
          includesUnderCondition = unread;
          # A non-empty list delivers, whatever its element holds.
          includesOfContent = unread // {
            delivers = true;
          };
          # Its class content throws, its include list does not.
          moduleConfig = unread // {
            kid = [ ];
            whoIncludesE = [ "igloo" ];
          };
          class = unread // {
            kid = [ ];
            whoIncludesE = [ "igloo" ];
          };
          own = served // {
            ed = "REFUSED";
            digests = "REFUSED";
          };
        };
    };

    # The README's recipe: a missing name is "no such aspect" only if every name above it answers.
    test-a-name-below-is-asked-from-above = {
      expr =
        let
          idOrNull =
            facts: key:
            let
              path = aspects.parsePath key;
              above = n: aspects.pathKey (builtins.genList (builtins.elemAt path) (n + 1));
            in
            if
              builtins.all (n: builtins.seq (facts.nodeIdOf.${above n} or null) true) (
                builtins.genList (n: n) (builtins.length path - 1)
              )
            then
              facts.nodeIdOf.${key} or null
            else
              null;
        in
        {
          below = read (idOrNull broken "ed/kid/low");
          itself = read (idOrNull broken "ed/kid");
          absent = read (idOrNull broken "ed/none/low");
          present = read (idOrNull broken "ed");
          bare = broken.nodeIdOf ? "ed/kid/low";
        };
      expected = {
        below = "REFUSED";
        itself = "REFUSED";
        absent = null;
        present = "ed";
        # A set has no way to say "unknown".
        bare = false;
      };
    };

    # Whether an aspect above an undecided key delivers is unknown, and it is not called dead.
    test-an-aspect-above-is-not-called-dead = {
      expr =
        let
          facts = factsOf { ed.sub.low.kid = forms.condition; };
        in
        {
          dead = read facts.deadNested;
          delivers = read facts.deliversOf."ed/sub";
          sub = read facts.includesOf."ed/sub";
          sibling =
            read
              (factsOf {
                ed.sub.low.kid = forms.condition;
                ed.fine = { };
              }).includesOf."ed/fine";
        };
      expected = {
        dead = [ ];
        delivers = "REFUSED";
        sub = "REFUSED";
        sibling = [ ];
      };
    };

    # A string key is never a nested aspect, so a refused one makes nothing undecided.
    test-a-refused-string-key-is-no-node = {
      expr = read (factsOf { ed.description = boom; }).nodes;
      expected = [
        "asks"
        "below"
        "byRef"
        "e"
        "ed"
        "igloo"
      ];
    };
  };
}
