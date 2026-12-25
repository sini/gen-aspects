# AN UNKNOWN KEY IN A GUARD INSIDE A GUARD is judged as the same definitions are without guards: `guarded` beside `plain`.
#
# RED: the guard judged by the key list alone (lib/guard.nix `nestedGuard`): both cells.
{
  aspects,
  genMerge,
  mkSchemaEval,
  ...
}:
let
  list = genMerge.mkOption {
    type = genMerge.types.listOf genMerge.types.str;
    default = [ ];
  };
  # `ed.sub` read where `sub` holds `body` beside a guard on `ed` that writes `sub` too
  read =
    gate: body:
    let
      cnf = {
        keySemantics.li = {
          category = "channel";
          option = list;
        };
      }
      // gate;
      gv = aspects.mkGuardVocab cnf;
      fire = v: if v.__guard or false then gv.applyGuard { } v else v;
      at =
        g:
        let
          sub =
            (fire
              (mkSchemaEval (
                cnf
                // {
                  fixtureKeySemantics = { };
                  modules = [
                    { config.aspects.ed.sub = g body; }
                    { config.aspects.ed = g { sub = g { li = [ "k" ]; }; }; }
                  ];
                }
              )).config.aspects.ed
            ).sub;
          a = fire sub;
          r = builtins.tryEval (
            builtins.deepSeq [
              (a.zork.name or a.zork or null)
              a.li
            ] a.li
          );
        in
        if r.success then r.value else "refused";
    in
    {
      guarded = at gv.vocab.always;
      plain = at (x: x);
    };
  same = v: {
    guarded = v;
    plain = v;
  };
in
{
  flake.tests.nested-guard-keys = {
    # a listed freeform key opens everything below it, also with the closed-key gate on
    test-below-a-listed-freeform-key-nothing-is-gated = {
      expr = read {
        closedKeys = true;
        freeformKeys = [ "sub" ];
      } { zork = { }; };
      expected = same [ "k" ];
    };
    # CONTROL inside: the gate itself, where the key is not listed
    test-a-value-below-an-undeclared-key-is-an-orphan-leaf = {
      expr = {
        scalar = read { } { zork = "x"; };
        list = read { } { zork = [ "x" ]; };
        known = read { } { li = [ "a" ]; };
      };
      expected = {
        scalar = same "refused";
        list = same "refused";
        known = same [
          "k"
          "a"
        ];
      };
    };
  };
}
