# A KEY OF AN ASPECT THAT DOES NOT OPEN: an undeclared key whose value the type refuses, or that throws. It may be a
# nested aspect or a misspelt class, so the aspect is refused to who uses it, with the key's own error
# (`../tests-error.nix` holds the texts). Who does not use the aspect is served.
{
  aspects,
  genMerge,
  mkSchemaEval,
  ...
}:
let
  inherit
    (import ../fixtures/unopened-keys.nix {
      inherit aspects genMerge mkSchemaEval;
    })
    bare
    boom
    breaks
    fleet
    guard
    m
    mended
    pred
    ;
  served = {
    h2 = [ "other" ];
    h3 = [ "ed/good" ];
  };
  refusedTo = served // {
    h1 = "refused";
  };
  servedTo =
    h1:
    served
    // {
      inherit h1;
    };
  everyBreak = f: builtins.mapAttrs (_: bad: (fleet (f // { inherit bad; })).answers) breaks;
  alike = v: builtins.mapAttrs (_: _: v) breaks;
  us = include: {
    beside = a: {
      us = m "us" // {
        includes = [ (include a) ];
      };
    };
  };
  onHost = guard (pred.has "host");
  # `ed` comes to h1 in each way there is
  ways = {
    listed.at.h1 = [ "ed" ];
    byName = us (_: "ed");
    byRef = us (_: aspects.keyRef { path = "ed"; });
    byValue = us (a: a.ed);
    byAnother = {
      beside = _: {
        us = m "us" // {
          includes = [ "mid" ];
        };
        mid = m "mid" // {
          includes = [ "ed" ];
        };
      };
    };
    edited = us (a: a.ed // m "new");
    copied = us (a: bare a.ed);
    renamed = us (a: m "in" // { includes = [ (bare a.ed // { name = "another"; }) ]; });
    inContent = us (_: m "in" // { includes = [ "ed" ]; });
    asAlias = {
      beside = a: {
        us = m "us" // {
          alias = a.ed;
        };
      };
      at.h1 = [ "us/alias" ];
    };
    ownerOfTheAlias.beside = a: {
      us = m "us" // {
        alias = a.ed;
      };
    };
    guarded.beside = _: { us = onHost (m "us" // { includes = [ "ed" ]; }); };
    guardInPlace = us (_: onHost { includes = [ "ed" ]; });
    byModuleFunction.beside = _: {
      us = { lib, ... }: m "us" // { includes = [ "ed" ]; };
    };
  };
  # a tree whose one fault is in `deep/mid`, or below it
  deep =
    mid: include:
    (fleet {
      beside = a: {
        deep = m "deep" // mid;
        us = m "us" // {
          includes = [ (include a) ];
        };
      };
    }).answers;
  broken = m "mid" // breaks.typo;
  inPlace = m "in" // {
    Tz.marks = [ "x" ];
  };
  withInPlace =
    o:
    (fleet (
      {
        beside = _: {
          us = m "us" // {
            includes = [ inPlace ];
          };
        };
      }
      // o
    )).answers;
  tier.aspectModules = [
    {
      options.tier = genMerge.mkOption {
        type = genMerge.types.str;
        default = "e";
      };
    }
  ];
  nodesOr =
    o:
    let
      inherit ((fleet o).facts) nodes;
      r = builtins.tryEval (builtins.deepSeq nodes nodes);
    in
    if r.success then r.value else "refused";
  rowOpens =
    without:
    builtins.mapAttrs (
      _: bad:
      let
        row =
          (fleet {
            inherit bad;
            over.keySemantics.without.category = "cut";
            beside = _: {
              us = m "us" // {
                includes = [ "ed" ];
                inherit without;
              };
            };
          }).relation.byNode.h1;
      in
      !(refuses [
        row.reaches
        row.sites
      ])
    ) breaks;
  # a derivation holds itself
  endless = {
    type = "derivation";
    name = "hello";
    out = endless;
    all = [ endless ];
  };
  refuses = v: !(builtins.tryEval (builtins.deepSeq v null)).success;
in
{
  flake.tests.a-key-that-does-not-open = {
    test-it-is-refused-to-who-uses-the-aspect = {
      expr = builtins.mapAttrs (_: everyBreak) ways;
      expected = builtins.mapAttrs (_: _: alike refusedTo) ways;
    };
    test-an-aspect-with-no-class-of-its-own-is-no-exception = {
      expr = builtins.mapAttrs (
        _: bad:
        (fleet {
          beside = _: {
            bag = {
              includes = [ "other" ];
            }
            // bad;
          };
          at.h1 = [ "bag" ];
        }).answers
      ) breaks;
      expected = alike refusedTo;
    };
    test-who-uses-only-a-sound-part-is-served = {
      expr = {
        otherGuard = everyBreak {
          beside = _: { us = guard (pred.has "user") (m "us" // { includes = [ "ed" ]; }); };
        };
        # a copy from which the broken key was taken, with its identity or without
        mended = everyBreak (us (a: mended a.ed));
        mendedCopy = everyBreak (us (a: mended (bare a.ed)));
        # an include that is cut, and the same one that is not
        cut = rowOpens [ "ed" ];
        uncut = rowOpens [ ];
      };
      expected = {
        otherGuard = alike (servedTo [ ]);
        mended = alike (servedTo [
          "us"
          "ed"
        ]);
        mendedCopy = alike (servedTo [
          "us"
          "content"
        ]);
        cut = alike true;
        uncut = alike false;
      };
    };
    # A guard has no fields, so what an edit puts on one is lost. The edit is refused by its own name, for who uses it
    # (`edited-copies.nix`), and a broken key that it brings along is refused as the key. Beside a broken aspect the two do
    # not meet, whichever name comes first.
    test-an-edit-of-a-guard-beside-a-broken-aspect = {
      expr =
        let
          with' =
            edit: at:
            everyBreak {
              beside = a: {
                gd = onHost (m "gd");
                # before and after `ed`
                aa = a.gd // edit a;
                zz = a.gd // edit a;
              };
              inherit at;
            };
          on = name: { h1 = [ name ]; };
          key = a: a.ed.Tt or a.ed.kid;
        in
        {
          before = with' (_: m "new") (on "aa");
          after = with' (_: m "new") (on "zz");
          broken = with' (_: m "new") (on "ed");
          unused = with' (_: m "new") (on "gd");
          brought = with' (a: { Tt = key a; }) (on "zz");
          underAnotherName = with' (a: { other = key a; }) (on "aa");
        };
      expected = {
        before = alike refusedTo;
        after = alike refusedTo;
        broken = alike refusedTo;
        unused = alike (servedTo [ "gd" ]);
        brought = alike refusedTo;
        underAnotherName = alike refusedTo;
      };
    };
    test-a-broken-key-on-a-guard-in-place = {
      expr = everyBreak (us (a: onHost (m "gd") // { other = a.ed.Tt or a.ed.kid; }));
      expected = alike refusedTo;
    };
    test-a-host-and-its-user-are-asked-apart = {
      expr = everyBreak {
        at = {
          h1 = [ "ed" ];
          "h1/ann" = [ "other" ];
          "h2/bob" = [ "ed" ];
        };
      };
      expected = alike (
        refusedTo
        // {
          "h1/ann" = [ "other" ];
          "h2/bob" = "refused";
        }
      );
    };
    # Nothing says what a copy is a copy of, so in such a tree an element written in place is asked for its own keys.
    test-a-copy-of-an-aspect-below-is-refused = {
      expr = {
        nested = deep { mid = broken; } (a: bare a.deep.mid);
        inContent = deep { mid = broken; } (a: m "in" // { includes = [ (bare a.deep.mid) ]; });
        secondFault = deep {
          aaa.x.low = [ 1 ];
          mid = broken;
        } (a: bare a.deep.mid);
        underAnotherName = deep { mid = broken; } (
          a: mended (bare a.deep.mid) // { other = a.deep.mid.Tt; }
        );
        broughtIntoAnother = deep { mid = broken; } (a: a.other // { zz = a.deep.mid.Tt; });
      };
      expected = {
        nested = refusedTo;
        inContent = refusedTo;
        secondFault = refusedTo;
        underAnotherName = refusedTo;
        broughtIntoAnother = refusedTo;
      };
    };
    # THE PRICE OF THAT: a misspelt key of an element written in place is silent in a sound tree without the closed-key
    # gate, and refused to who uses it where some aspect has a key that does not open. A value that nobody reads for an
    # option, `name` or `description` is no such key.
    test-an-element-in-place-answers-for-its-own-key-beside-a-fault = {
      expr = {
        beside = everyBreak {
          beside = _: {
            us = m "us" // {
              includes = [ inPlace ];
            };
          };
        };
        sound = withInPlace { };
        description = withInPlace {
          defs = [
            { us.description = "a"; }
            { us.description = "b"; }
          ];
        };
        descriptionFromAFunction = withInPlace {
          defs = [
            { us.description = "a"; }
            { us = { lib, ... }: { description = "b"; }; }
          ];
        };
        name = withInPlace {
          defs = [
            { us.name = "a"; }
            { us.name = "b"; }
          ];
        };
        option = withInPlace {
          over = tier;
          defs = [ { us.tier = boom; } ];
        };
      };
      expected =
        let
          v = servedTo [
            "us"
            "content"
          ];
        in
        {
          beside = alike refusedTo;
          sound = v;
          description = v;
          descriptionFromAFunction = v;
          name = v;
          option = v;
        };
    };
    test-the-graph-says-that-it-is-unknown = {
      expr =
        let
          inherit
            (fleet {
              bad = breaks.throws;
              beside = _: { us.only.T = { }; };
            })
            cnf
            values
            ;
          facts = aspects.projectionFacts cnf values;
          edge = builtins.head facts.treeEdgesOf.ed;
        in
        {
          inherit (facts) nodes;
          edge = removeAttrs edge [ "target" ];
          edges = builtins.length facts.treeEdgesOf.ed;
          others = facts.treeEdgesOf.other;
          target = refuses edge.target;
          byName = refuses facts.nodeIdOf."ed/kid";
          named = facts.nodeIdOf ? "ed/kid";
          reference = refuses facts.references.registry.entries."ed/kid";
          delivers = facts.deliversOf.ed;
          parent = facts.parentOf ? "ed/kid";
        };
      expected = {
        nodes = [
          "ed"
          "ed/good"
          "other"
          "us"
          "us/only"
        ];
        edge = {
          at = "ed/kid";
          kind = "unknown";
        };
        edges = 1;
        others = [ ];
        target = true;
        byName = true;
        named = true;
        reference = true;
        delivers = true;
        parent = false;
      };
    };
    # an aspect that is known to deliver nothing is said, and one that holds an unknown key is not
    test-the-lint-says-what-is-known = {
      expr =
        let
          inherit
            ((fleet {
              defs = [
                {
                  us.empty.part = { };
                  us.maybe = {
                    low = boom;
                  };
                  ed.hollow = { };
                }
              ];
            }).facts
            )
            deadNested
            deliversOf
            ;
        in
        {
          inherit deadNested;
          us = refuses deliversOf.us;
        };
      expected = {
        deadNested = [
          "ed/hollow"
          "us/empty"
          "us/empty/part"
        ];
        us = true;
      };
    };
    # An option of the aspect type, or one that holds an aspect, is a nested aspect that stands at a declared name. What is
    # broken in it is refused as in any other.
    test-a-nested-aspect-at-a-declared-option-is-one = {
      expr =
        let
          types = {
            orNull = genMerge.types.nullOr (aspects.aspectType { keySemantics.T.category = "class"; });
            raw = genMerge.types.raw;
          };
          read =
            bad: member: include:
            builtins.mapAttrs (
              name: type:
              (fleet {
                over.aspectModules = [
                  {
                    options.sub = genMerge.mkOption {
                      inherit type;
                      default = null;
                    };
                  }
                ];
                beside = a: {
                  # `raw` gets a typed aspect of the tree
                  part.inner = m "inner" // bad;
                  holder = m "holder" // {
                    sub = if name == "raw" then a.part.inner else m "sub" // bad;
                  };
                  us = m "us" // {
                    includes = [ (include a) ];
                  };
                };
                at.h1 = [ member ];
              }).answers
            ) types;
          nothing = _: "other";
        in
        {
          listed = read breaks.typo "holder" nothing;
          copied = read breaks.typo "us" (a: bare a.holder);
          itself = read breaks.typo "us" (a: bare a.holder.sub);
          unused = read breaks.typo "other" nothing;
          sound = read { } "holder" nothing;
        };
      expected =
        let
          each = v: {
            orNull = v;
            raw = v;
          };
        in
        {
          listed = each refusedTo;
          copied = each refusedTo;
          itself = each refusedTo;
          unused = each (servedTo [ "other" ]);
          sound = each (servedTo [ "holder" ]);
        };
    };
    # A derivation holds itself. At a key that an edit gives an aspect or a guard it is no aspect, and is not entered.
    test-a-derivation-at-a-key-beside-a-fault-is-served = {
      expr = {
        aspect = everyBreak (us (a: a.other // { pkg = endless; }));
        guarded = everyBreak {
          beside = a: {
            gd = onHost (m "gd");
            us = a.gd // {
              pkg = endless;
            };
          };
        };
      };
      expected = {
        aspect = alike (servedTo [
          "us"
          "other"
        ]);
        guarded = alike (servedTo [ "us" ]);
      };
    };
    # An include that is cut is not followed, so what it holds is asked of nobody, however it is written.
    test-what-is-cut-is-not-asked = {
      expr =
        let
          opens =
            o:
            let
              row = (fleet ({ bad = breaks.typo; } // o)).relation.byNode.h1;
            in
            !(refuses [
              row.reaches
              row.sites
            ]);
          read =
            names:
            builtins.mapAttrs
              (
                _: how:
                builtins.mapAttrs
                  (
                    _: include:
                    opens {
                      cuts = how.cuts or { };
                      over.keySemantics.without.category = "cut";
                      beside = a: {
                        us =
                          m "us"
                          // {
                            includes = [ (include a) ];
                          }
                          // how.own or { };
                      };
                    }
                  )
                  {
                    name = _: "ed";
                    value = a: a.ed;
                    edit = a: a.ed // m "new";
                  }
              )
              {
                byKey.cuts = names;
                byPlace.cuts.us = names;
                byTheAspect.own.without = names;
              };
        in
        {
          cut = read [ "ed" ];
          another = read [ "other" ];
        };
      expected =
        let
          by =
            v:
            let
              all = {
                name = v;
                value = v;
                edit = v;
              };
            in
            {
              byKey = all;
              byPlace = all;
              byTheAspect = all;
            };
        in
        {
          cut = by true;
          another = by false;
        };
    };
    # A LIMIT, NOT A RULE: an edited guard that is itself written into something loses what the edit put on it before there
    # is a tree, a broken key and a sound one alike. What is right here is a refusal.
    test-present-limit-an-edited-guard-inside-another-definition-loses-the-edit = {
      expr =
        let
          read =
            value:
            builtins.mapAttrs
              (
                _: f:
                (fleet {
                  bad = breaks.typo;
                  beside = a: {
                    gd = onHost (m "gd");
                    us = f a (a.gd // { zz = value a; });
                  };
                }).answers
              )
              {
                inAGuard = _: onHost;
                inAMerge =
                  _: edited:
                  genMerge.mkMerge [
                    edited
                    (m "us")
                  ];
                oneLevelDown = a: _: a.gd // { box.zz = value a; };
              };
        in
        {
          broken = read (a: a.ed.Tt);
          misspelt = read (_: {
            marks = [ "x" ];
          });
        };
      expected =
        let
          v = servedTo [ "us" ];
          each = {
            inAGuard = v;
            inAMerge = v;
            oneLevelDown = v;
          };
        in
        {
          broken = each;
          misspelt = each;
        };
    };
    # What the graph itself stands on is refused as ever, also beside a key that does not open.
    test-structural-refusals-stay = {
      expr =
        let
          ed =
            defs: over:
            nodesOr {
              bad.aaa = boom;
              inherit over;
              defs = [ { ed = defs; } ];
            };
          closed = {
            closedKeys = true;
            freeformKeys = [
              "good"
              "aaa"
              "kid"
            ];
          };
        in
        {
          closedKeysTypo = ed { zzz = m "z"; } closed;
          closedKeysUnderACondition = ed { zzz = genMerge.mkIf boom (m "z"); } closed;
          writtenKey = ed { key = "zz"; } { };
          writtenIdHash = ed { id_hash = "zz"; } { };
          writtenKeyBelow = ed {
            kid = m "k" // {
              key = "zz";
            };
          } { };
          writtenKeyBesideAThrow = ed {
            kid = m "k" // {
              aaa = boom;
              key = "zz";
            };
          } { };
          identityClash = ed { kid.meta.loc = [ "elsewhere" ]; } { };
          misplacedGuard = ed ({ lib, ... }: guard (pred.has "host") (m "g")) { };
          none = ed { } { };
        };
      expected = {
        closedKeysTypo = "refused";
        closedKeysUnderACondition = "refused";
        writtenKey = "refused";
        writtenIdHash = "refused";
        writtenKeyBelow = "refused";
        writtenKeyBesideAThrow = "refused";
        identityClash = "refused";
        misplacedGuard = "refused";
        none = [
          "ed"
          "ed/good"
          "other"
        ];
      };
    };
    # Beside a leaf that the type refuses may stand a value without an end. The walk stops at the leaf, as it ever did:
    # going on would overflow, which nothing catches.
    test-a-value-without-an-end-beside-it-is-not-entered = {
      expr =
        let
          below =
            kid:
            (fleet {
              defs = [ { ed.kid = kid; } ];
              at.h1 = [ "ed" ];
            }).answers;
        in
        {
          aDerivation = below endless;
          beside = below {
            aaa = boom;
            pkg = endless;
          };
          anOptionDeclaration = below {
            options.zed = genMerge.mkOption {
              type = genMerge.types.listOf genMerge.types.str;
            };
          };
        };
      expected = {
        aDerivation = refusedTo;
        beside = refusedTo;
        anOptionDeclaration = refusedTo;
      };
    };
  };
}
