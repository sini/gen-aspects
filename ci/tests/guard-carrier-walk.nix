# The guard carrier's positions walk terminates on any definition value, and refuses by name a value it
# cannot place (ADR-0025 item 1). A derivation (ADR-0034's term: `outPath` present and
# `type == "derivation"`) is no aspect position at any depth, so it is carried whole; every other descent
# spends `identityDepth`, and a cyclic value is refused by name.
#
# RED (gen-aspects fc475f7, 47cn U3's tip), read on nix, Determinate and Lix from the shapes these cells
# read, not from the cells: a derivation or a cyclic value beside a guard aborted `stack overflow;
# max-call-depth exceeded`, uncatchably; the chain eight levels past the budget (`overBudget`) was served,
# not refused; the `override` carrier read 3 fragments and fired `override` as a position, not a function.
#
# ★ EVERY REFUSAL CELL CARRIES ITS CONTROL IN THE SAME EXPRESSION (has-fn-guard's rule).
# ★ NEVER deepSeq a fired derivation: its `out` is cyclic. Every read is a key or a scalar projection.
{
  aspects,
  typesInternals,
  lib,
  ...
}:
let
  inherit (typesInternals) identityDepth;
  cnf.keySemantics.classOne.category = "class";
  gv = aspects.mkGuardVocab { };
  def = file: value: { inherit file value; };
  # plain definitions beside one guard that does not fire at `host = "x"`
  carrierOf =
    vs:
    (aspects.aspectType cnf).merge [ "n" ] (
      map (def "<a>") vs ++ [ (def "<b>" (gv.vocab.whenEq [ "host" ] "nope" { description = "b"; })) ]
    );
  carrier = v: carrierOf [ v ];
  fire = gv.applyGuard { host = "x"; };
  refuses = e: !(builtins.tryEval (builtins.deepSeq e null)).success;
  frags = c: builtins.length c.fragments;
  prim = builtins.derivation {
    name = "probe";
    system = "x86_64-linux";
    builder = "/bin/sh";
  };
  drv3 = {
    type = "derivation";
    drvPath = "/nix/store/00000000000000000000000000000000-probe.drv";
    outPath = "/nix/store/00000000000000000000000000000000-probe";
  };
  cyclic =
    let
      s = {
        a = s;
      };
    in
    s;
  # `chain n` = n nested aspect positions over an `includes` list
  chain =
    n: builtins.foldl' (acc: _: { m = acc; }) { includes = [ "q" ]; } (builtins.genList (i: i) n);
  at = n: v: builtins.foldl' (acc: _: acc.m) v (builtins.genList (i: i) n);
in
{
  flake.tests.guard-carrier-walk.test-a-derivation-beside-a-guard-is-carried-whole = {
    expr = {
      nestedFragments = frags (carrier {
        pkg = prim;
      });
      nestedFired =
        (fire (carrier {
          pkg = prim;
        })).pkg.name;
      nestedKeyRefused = refuses (
        aspects.guardKey (carrier {
          pkg = prim;
        })
      );
      deepKeyRefused = refuses (
        aspects.guardKey (carrier {
          x.y.pkg = prim;
        })
      );
      topFired = (fire (carrier prim)).name;
      topKeyRefused = refuses (aspects.guardKey (carrier prim));
      plainControlKeys = lib.hasPrefix "guard-carrier:" (
        aspects.guardKey (carrier {
          pkg.a = 1;
        })
      );
    };
    expected = {
      nestedFragments = 2;
      nestedFired = "probe";
      nestedKeyRefused = true;
      deepKeyRefused = true;
      topFired = "probe";
      topKeyRefused = true;
      plainControlKeys = true;
    };
  };

  # The cell that tells the derivation arm from a budget-only repair (spec gate C1): under a budget
  # alone, `override` becomes an `includes` element of a typed fragment (3 fragments) and fires as a
  # position, not as the function written.
  flake.tests.guard-carrier-walk.test-a-derivation-keeps-its-function-attributes =
    let
      c = carrier {
        pkg = drv3 // {
          override = _: null;
        };
      };
    in
    {
      expr = {
        fragments = frags c;
        overrideIsFunction = builtins.isFunction (fire c).pkg.override;
      };
      expected = {
        fragments = 2;
        overrideIsFunction = true;
      };
    };

  flake.tests.guard-carrier-walk.test-a-cyclic-value-is-refused-catchably = {
    expr = {
      keyRefused = refuses (
        aspects.guardKey (carrier {
          k = cyclic;
        })
      );
      fireRefused = refuses (
        builtins.attrNames (
          fire (carrier {
            k = cyclic;
          })
        )
      );
      finiteChainFragments = frags (carrier (chain 40));
    };
    expected = {
      keyRefused = true;
      fireRefused = true;
      finiteChainFragments = 3;
    };
  };

  # The same chain on both sides of the budget, read from the library rather than restated: a depth
  # refusal, not a shape refusal, and the fire route serves the deepest chain the budget admits.
  flake.tests.guard-carrier-walk.test-the-positions-budget-refuses-at-its-bound = {
    expr = {
      overBudget = refuses (frags (carrier (chain (identityDepth + 8))));
      withinBudgetFragments = frags (carrier (chain (identityDepth - 8)));
      withinBudgetFired =
        builtins.length
          (at (identityDepth - 8) (fire (carrier (chain (identityDepth - 8))))).includes;
    };
    expected = {
      overBudget = true;
      withinBudgetFragments = 3;
      withinBudgetFired = 1;
    };
  };

  # w10: the carrier's test for a typed position stops at the first positioned definition, so the cyclic one is not walked at
  # fragment construction. The key is refused by the mint's own depth bound (a no-delta reading against
  # U3's tip); the fire, which folds every plain definition's positions, is refused by the budget.
  flake.tests.guard-carrier-walk.test-a-cyclic-definition-after-a-positioned-one =
    let
      c = carrierOf [
        { includes = [ "q" ]; }
        { k = cyclic; }
      ];
      control = carrierOf [
        { includes = [ "q" ]; }
        { k.a = 1; }
      ];
    in
    {
      expr = {
        keyRefused = refuses (aspects.guardKey c);
        fireRefused = refuses (builtins.attrNames (fire c));
        controlFires = builtins.length (fire control).includes;
      };
      expected = {
        keyRefused = true;
        fireRefused = true;
        controlFires = 1;
      };
    };
}
