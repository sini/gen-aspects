# A guard's identity refuses a body it cannot finish walking, instead of aborting inside it. A placed
# guard's identity is the term mint (den-hoag-lwbb1): its lift refuses a cyclic or over-deep body by
# name (`guard-depth`, `maxLiftDepth`). A guard carrier's identity is the same mint over its fragments
# (den-hoag-47cn), so a cyclic plain fragment is refused by the mint's own bound.
#
# Measured on the shipped definition before any guard existed, each arm its own `nix eval` with the
# exit read unpiped: a cyclic attrset, a list containing itself, and a derivation value ALL reached
# `stack overflow; max-call-depth exceeded` through `aspects.guardKey`. An abort is not a `tryEval`
# failure, so not one of the three was catchable: the library detonated at a position whose whole job
# is to return a key.
#
# ★ EVERY REFUSAL CELL CARRIES ITS CONTROL IN THE SAME EXPRESSION, so no cell can go green by
# refusing everything: a body of the same shape that the walk can finish keys beside each refusal.
#
# ★ WHAT THESE CELLS DO NOT COVER, stated rather than left silent: a value whose own thunk is a black
# hole (`l = [ 1 ] ++ l`) aborts when it is FORCED — a bare `builtins.isList l`, with no walk alive at
# all, aborts identically — so no cell here can hold one. That divergence is in the value, not in the
# walk over it, and nothing below claims otherwise.
{
  aspects,
  guardTermInternals,
  mkSchemaEval,
  lib,
  ...
}:
let
  inherit (guardTermInternals) maxLiftDepth;
  # A guard placed at an aspect position, where it meets its cnf and is checked.
  # `data` is a channel, the declared home of the first-order payloads below.
  placed =
    g:
    (mkSchemaEval {
      keySemantics.data.category = "channel";
      modules = [ { config.aspects.g = g; } ];
    }).config.aspects.g;

  # REFUSED = forcing it fails CATCHABLY. The distinction this whole file exists for is invisible to a
  # cell that only reads a value: an abort takes the runner with it, a refusal returns `false` here.
  refuses = e: !(builtins.tryEval (builtins.seq e null)).success;

  # `chainTo leaf n` = n nested attrsets over `leaf`. The only payload whose DEPTH is exactly known,
  # which is what a cell straddling a depth bound needs on both sides of it.
  chainTo = leaf: n: builtins.foldl' (acc: _: { n = acc; }) leaf (builtins.genList (i: i) n);
  chain = chainTo { leaf = "bottom"; };

  inertPayload = {
    a = "s";
    b = {
      c = 1;
      d = [
        1
        2
        { e = "deep"; }
      ];
    };
    deep = chain 40;
  };
  lambdaPayload = {
    a = "s";
    nested = {
      f = x: x;
    };
  };

  cyclic = {
    a = "s";
    self = cyclic;
  };
  selfRefList = [
    1
    selfRefList
  ];
  drv = builtins.derivation {
    name = "probe";
    system = "x86_64-linux";
    builder = "/bin/sh";
  };

  # `chainOfGuards leaf n` = n guards nested around `leaf`, each wrapping the next — the GUARD-CHAIN
  # analogue of `chainTo` above, whose depth is exactly known for straddling `maxLiftDepth`.
  chainOfGuards =
    leaf: n:
    builtins.foldl' (acc: _: aspects.guard aspects.pred.always acc) leaf (builtins.genList (i: i) n);

  # A guard record whose body IS itself: a cyclic body in its most direct shape (a length-1 cycle,
  # not merely a deep finite chain).
  selfLoopGuard = aspects.guard aspects.pred.always selfLoopGuard;
in
{

  # den-hoag-lwbb1: a guard's identity is the mint over (condition, body), defined once the guard is
  # checked against its cnf, and the lift that builds its body term spends ONE depth budget
  # (`maxLiftDepth`) across attrsets, lists and nested guards. A cyclic body is unbounded depth by
  # construction, so it is REFUSED by name (`guard-depth`), catchably, where base keyed it by source
  # position (the `guard-loc:` fallback, retired). THE CONSUMER-VISIBLE PROPERTY, on the public path
  # the defect was found through, with the bodies it CAN answer for beside it.
  flake.tests.has-fn-guard.test-guard-key-survives-a-cyclic-body = {
    expr = {
      cyclicRefused = refuses (aspects.guardKey (placed (aspects.guard aspects.pred.always cyclic)));
      inertIsStillContentAddressed = lib.hasPrefix "guard:" (
        aspects.guardKey (placed (aspects.guard aspects.pred.always { data = inertPayload; }))
      );
      # A function outside a module slot is refused by name (`term-function`), never keyed by site.
      lambdaBodyRefused = refuses (
        aspects.guardKey (placed (aspects.guard aspects.pred.always lambdaPayload))
      );
      # A derivation outside a class key is refused by name (`lit-payload-derivation`), catchably:
      # the lift hands it to `lit` before any descent into its self-referential `out`.
      drvBodyRefused = refuses (aspects.guardKey (placed (aspects.guard aspects.pred.always drv)));
    };
    expected = {
      cyclicRefused = true;
      inertIsStillContentAddressed = true;
      lambdaBodyRefused = true;
      drvBodyRefused = true;
    };
  };

  # The cycle one level up: a guard whose body IS itself. Refused by the same budget, catchably,
  # beside a finite chain of the SAME shape (nested guards) that keys, so the refusal is the cycle's
  # and not guard records' as such.
  flake.tests.has-fn-guard.test-guard-chain-cycle-refused-with-live-controls = {
    expr = {
      selfLoopRefused = refuses (aspects.guardKey (placed selfLoopGuard));
      finiteChainKeys = lib.hasPrefix "guard:" (
        aspects.guardKey (placed (chainOfGuards { data = inertPayload; } 10))
      );
    };
    expected = {
      selfLoopRefused = true;
      finiteChainKeys = true;
    };
  };

  # The SAME chain shape on both sides of `maxLiftDepth`, read from the library rather than restated.
  # Each guard in the chain spends one level, and so does each attrset level of the leaf, so the
  # within-budget chain carries a flat leaf.
  flake.tests.has-fn-guard.test-guard-chain-depth-budget-refuses-at-its-bound = {
    expr = {
      overBudget = refuses (aspects.guardKey (placed (chainOfGuards "leaf" (maxLiftDepth + 8))));
      withinBudget = lib.hasPrefix "guard:" (
        aspects.guardKey (placed (chainOfGuards "leaf" (maxLiftDepth - 8)))
      );
    };
    expected = {
      overBudget = true;
      withinBudget = true;
    };
  };

  flake.tests.has-fn-guard.test-guard-key-survives-a-self-referential-guard = {
    # THE CONSUMER-VISIBLE PROPERTY in the same run: a guard whose body IS itself is refused by name,
    # catchably (it used to abort, then to fall back to a source position), beside a deep-but-finite
    # guard chain that still mints a real content hash.
    expr = {
      selfLoopRefused = refuses (aspects.guardKey (placed selfLoopGuard));
      deepFiniteChainIsContentAddressed = lib.hasPrefix "guard:" (
        aspects.guardKey (placed (chainOfGuards "leaf" (maxLiftDepth - 8)))
      );
    };
    expected = {
      selfLoopRefused = true;
      deepFiniteChainIsContentAddressed = true;
    };
  };

  # den-hoag-47cn: a carrier's plain fragment that holds itself is refused by the mint's own bound,
  # catchably, beside a finite list of the same nesting shape that keys. RED (gen-aspects 62d2f93): the
  # structural scan refused it and the carrier keyed by source position, `guard-loc:n`.
  flake.tests.has-fn-guard.test-carrier-self-referential-fragment-refused = {
    expr =
      let
        cnf.keySemantics.classOne.category = "class";
        carrier =
          x:
          (aspects.aspectType cnf).merge
            [ "n" ]
            [
              {
                file = "<a>";
                value = x;
              }
              {
                file = "<b>";
                value = (aspects.mkGuardVocab { }).vocab.whenEq [ "host" ] "nope" { };
              }
            ];
      in
      {
        selfRefRefused = refuses (aspects.guardKey (carrier selfRefList));
        finiteListKeys = lib.hasPrefix "guard-carrier:" (
          aspects.guardKey (carrier [
            1
            [
              2
              [ 3 ]
            ]
          ])
        );
      };
    expected = {
      selfRefRefused = true;
      finiteListKeys = true;
    };
  };
}
