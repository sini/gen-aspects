# AN ASPECT THAT DOES NOT OPEN ITSELF: a module of it throws, so nobody knows its keys. It is a node by its place alone.
# Who uses it is refused with its own error (`../tests-error.nix` holds the texts), who does not is served, and the whole
# graph is no answer: its facts are refused, and what is known without the aspect stands under `partial`.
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
    boom
    fleet
    guard
    m
    onHost
    pred
    us
    ways
    ;
  closed = {
    closedKeys = true;
    freeformKeys = [
      "alias"
      "good"
    ];
  };
  f = body: { lib, ... }: body;
  # each way an aspect has of not opening, as definitions beside a sound one
  faults = {
    an-import-that-throws = [ { ed = f { imports = [ boom ]; }; } ];
    an-import-that-is-no-module = [ { ed = f { imports = [ 7 ]; }; } ];
    a-function-that-throws = [ { ed = f boom; } ];
    # a function of the module arguments can't be one that a guard decides
    a-function-that-returns-a-guard = [ { ed = f (onHost (m "g")); } ];
    a-throw = [ { ed = boom; } ];
  };
  odd = [
    { ed = genMerge.mkIf "no" (m "odd"); }
    { ed = onHost (m "g"); }
  ];
  each = o: builtins.mapAttrs (_: defs: (fleet (o // { inherit defs; })).answers) faults;
  refused = {
    h1 = "refused";
    h2 = [ "other" ];
    # a nested aspect of it is not known to be there
    h3 = "refused";
  };
  alike = v: builtins.mapAttrs (_: _: v) faults;
  caught =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "refused";
  graphOf =
    o:
    let
      t = fleet o;
    in
    aspects.graphFacts t.cnf t.values;
  seen = o: {
    nodes = caught (graphOf o).nodes;
    edges = caught (graphOf o).treeEdgesOf;
    known = (graphOf o).partial.known.nodes;
    because = map (e: { inherit (e) at kind; }) (graphOf o).partial.because;
    itsError = caught (map (e: e.target) (graphOf o).partial.because);
  };
  ed = {
    nodes = "refused";
    edges = "refused";
    known = [
      "ed"
      "other"
    ];
    because = [
      {
        at = "ed";
        kind = "unknown";
      }
    ];
    itsError = "refused";
  };
in
{
  flake.tests.an-aspect-that-does-not-open = {
    test-who-uses-it-is-refused-and-nobody-else = {
      expr = builtins.mapAttrs (_: each) ways;
      expected = builtins.mapAttrs (_: _: alike refused) ways;
    };
    # Under the closed gate a key whose value does not open is refused to everybody, as ever; the aspect itself is not.
    test-under-the-closed-gate-too = {
      expr = builtins.mapAttrs (_: w: each (w // { over = closed; })) {
        inherit (ways)
          listed
          byName
          byValue
          ;
      };
      expected = {
        listed = alike refused;
        byName = alike refused;
        byValue = alike refused;
      };
    };
    test-a-guard-that-does-not-hold-and-a-cut-lead-nowhere = {
      expr = {
        otherGuard = each {
          beside = _: { us = guard (pred.has "user") (m "us" // { includes = [ "ed" ]; }); };
        };
        cut = builtins.mapAttrs (
          _: defs:
          let
            row =
              (fleet {
                inherit defs;
                over.keySemantics.without.category = "cut";
                beside = _: {
                  us = m "us" // {
                    includes = [ "ed" ];
                    without = [ "ed" ];
                  };
                };
              }).relation.byNode.h1;
          in
          caught [
            (builtins.attrNames row.reaches)
            (builtins.attrNames row.sites)
          ] != "refused"
        ) faults;
      };
      expected = {
        otherGuard = alike (refused // { h1 = [ ]; });
        cut = alike true;
      };
    };
    # beside a guard, a condition that is no boolean; alone, a guard with a closed name in its body
    test-a-guard-that-does-not-open = {
      expr = {
        condition =
          (fleet {
            defs = odd;
            at.h1 = [ "ed" ];
          }).answers;
        body =
          (fleet {
            over = closed;
            beside = _: { lone = onHost (m "g" // { zzz = m "z"; }); };
            at.h1 = [ "lone" ];
          }).answers;
      };
      expected = {
        condition = refused;
        body = refused // {
          h3 = [ "ed/good" ];
        };
      };
    };
    # The whole graph is no answer: nothing in it is valid or complete.
    test-the-graph-is-refused-and-says-what-is-known = {
      expr = builtins.mapAttrs (_: defs: seen { inherit defs; }) (faults // { inherit odd; });
      expected = alike ed // {
        odd = ed;
      };
    };
    # What it includes is unknown too, to who reads the relations that delivery reads; of the others they say what is so.
    test-what-it-includes-is-refused-and-not-empty = {
      expr = builtins.mapAttrs (
        _: defs:
        let
          inherit
            (fleet {
              inherit defs;
              beside = _: { mid.includes = [ "ed" ]; };
            })
            facts
            ;
          of = id: {
            includes = caught facts.includesOf.${id};
            foreign = caught facts.foreignIncludesOf.${id};
            unresolved = caught facts.unresolvedIncludesOf.${id};
          };
        in
        {
          ed = of "ed";
          mid = of "mid";
        }
      ) (faults // { inherit odd; });
      expected =
        let
          v = {
            ed = {
              includes = "refused";
              foreign = "refused";
              unresolved = "refused";
            };
            mid = {
              includes = [ "ed" ];
              foreign = [ ];
              unresolved = [ ];
            };
          };
        in
        alike v // { odd = v; };
    };
    test-a-graph-that-opens-has-the-same-facts-under-partial = {
      expr =
        let
          g = graphOf { };
        in
        {
          same = g.partial.known.nodes == g.nodes;
          inherit (g.partial) because;
        };
      expected = {
        same = true;
        because = [ ];
      };
    };
    # What the graph knows to be wrong it refuses to everybody, as ever, also beside such an aspect.
    test-what-is-known-to-be-wrong-stays-refused-to-all = {
      expr = {
        closedName =
          (fleet {
            over = closed;
            defs = [ { ed.zzz = m "z"; } ];
          }).answers.h2;
        writtenKeyBeside =
          (fleet {
            defs = faults.a-throw ++ [ { us.key = "zz"; } ];
          }).answers.h2;
      };
      expected = {
        closedName = "refused";
        writtenKeyBeside = "refused";
      };
    };
    # two faults at once: each is its user's
    test-beside-a-key-that-does-not-open = {
      expr =
        (fleet {
          beside = _: {
            us = m "us" // {
              kid = boom;
            };
          };
          defs = faults.an-import-that-throws;
          at = {
            h1 = [ "us" ];
            h3 = [ "ed" ];
          };
        }).answers;
      expected = refused;
    };
    # an edit names no identity of its own
    test-its-name-does-not-come-from-its-content = {
      expr =
        let
          t = fleet { defs = faults.a-throw; };
          sound = fleet { };
          part = (aspects.graphFacts t.cnf t.values).partial.known.nodeData.ed;
        in
        {
          same = part.id_hash == sound.values.ed.id_hash && part.key == sound.values.ed.key;
          class = caught part.T;
          description = caught part.description;
        };
      expected = {
        same = true;
        class = "refused";
        description = "refused";
      };
    };
  };
}
