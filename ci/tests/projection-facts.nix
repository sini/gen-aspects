{
  aspects,
  mkSchemaEval,
  genMerge,
  ...
}:
let
  cnf.keySemantics.src.category = "class";
  registry =
    src:
    (mkSchemaEval {
      fixtureKeySemantics = cnf.keySemantics;
      modules = [ { config.aspects.other.deep.src = src; } ];
    }).config.aspects;
  check =
    src:
    let
      tree = registry src;
      projected = aspects.projectionFacts cnf tree;
      inspected = aspects.graphFacts cnf tree;
    in
    {
      same = projected.nodes == inspected.nodes && projected.deadNested == inspected.deadNested;
      dead = inspected.deadNested;
    };
  empty = {
    same = true;
    dead = [ "other/deep" ];
  };
in
{
  flake.tests.projection-facts = {
    test-explicit-lint-retains-the-content-distinction = {
      expr = map check [
        null
        (genMerge.mkIf false { })
        { }
      ];
      expected = [
        empty
        empty
        {
          same = true;
          dead = [ ];
        }
      ];
    };
    # The lint reads every nested definition. One that throws is not said to be dead, and it stops no other
    # answer: only a reader asking whether that aspect delivers meets the error.
    test-explicit-lint-leaves-a-throwing-nested-definition-undecided = {
      expr =
        let
          facts = aspects.graphFacts cnf (registry (throw "nested class forced"));
        in
        {
          dead = facts.deadNested;
          decided = (builtins.tryEval facts.deliversOf."other/deep").success;
        };
      expected = {
        dead = [ ];
        decided = false;
      };
    };
    # The node set does not demand the dead-nested lint, so an unreached nested definition stays unforced.
    test-projection-facts-leaves-an-unreached-nested-definition-unforced = {
      expr =
        (builtins.tryEval (
          builtins.deepSeq (aspects.projectionFacts cnf (registry (throw "nested class forced"))).nodes true
        )).success;
      expected = true;
    };
  };
}
