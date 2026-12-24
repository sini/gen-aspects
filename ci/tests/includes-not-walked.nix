# The walk behind `graphFacts` and `projectionFacts` never opens an aspect's `includes`.
#
# `includes` is a list, so it holds no nested aspect, and opening it to look for one forced it: one
# aspect whose list throws then refused `nodeIdOf` and `registry` for every other aspect. Building the
# node set still reads every list (an inline element is a node of its own), so `nodes`, `nodeData` and
# `includeSitesOf` refuse as before; no cell here claims otherwise.
#
# The skip is by key BELOW the top level only: the registry's own keys are aspect names, so an aspect
# called `includes` is a node and is walked like any other.
{
  lib,
  mkSchemaEval,
  aspects,
  ...
}:
let
  cnf.keySemantics.nixos.category = "class";
  evalOf =
    tree:
    (mkSchemaEval {
      fixtureKeySemantics = cnf.keySemantics;
      modules = [ { config.aspects = tree; } ];
    }).config.aspects;
  succeeds = v: (builtins.tryEval (builtins.deepSeq v true)).success;
  sorted = lib.sort (a: b: a < b);

  # `iceberg` holds the include list under test; every lookup is of another aspect.
  lookup =
    includes:
    let
      tree = evalOf {
        base.nixos = { };
        igloo = {
          includes = [ "base" ];
          porch.nixos = { };
        };
        iceberg = { inherit includes; };
      };
      facts = aspects.projectionFacts cnf tree;
      read = {
        ids = map (k: facts.nodeIdOf.${k}) [
          "igloo"
          "igloo/porch"
        ];
        entry = facts.registry."igloo/porch".name;
        keys = sorted (builtins.attrNames facts.registry);
      };
    in
    {
      read = if succeeds read then read else "REFUSED";
      # The control: the list under test does throw where it is read.
      listReads = succeeds (map builtins.isAttrs tree.iceberg.includes);
      sitesRead = succeeds facts.includeSitesOf.iceberg;
    };
  answer = {
    ids = [
      "igloo"
      "igloo/porch"
    ];
    entry = "porch";
    keys = [
      "base"
      "iceberg"
      "igloo"
      "igloo/porch"
    ];
  };
in
{
  flake.tests.includes-not-walked = {
    test-a-name-lookup-answers-while-another-aspects-includes-throws = {
      expr = {
        list = lookup (throw "iceberg's include list fired");
        element = lookup [ (throw "iceberg's include element fired") ];
        healthy = lookup [ "base" ];
      };
      expected = {
        list = {
          read = answer;
          listReads = false;
          sitesRead = false;
        };
        element = {
          read = answer;
          listReads = false;
          sitesRead = false;
        };
        healthy = {
          read = answer;
          listReads = true;
          sitesRead = true;
        };
      };
    };

    test-an-aspect-named-includes-keeps-its-nested-aspects = {
      expr =
        let
          facts = aspects.projectionFacts cnf (evalOf {
            base.nixos = { };
            includes = {
              includes = [ "base" ];
              porch.nixos = { };
              porch.step.nixos = { };
            };
          });
        in
        {
          nodes = sorted facts.nodes;
          registry = sorted (builtins.attrNames facts.registry);
          included = facts.includesOf.includes or "no such node";
        };
      expected =
        let
          members = [
            "base"
            "includes"
            "includes/porch"
            "includes/porch/step"
          ];
        in
        {
          nodes = members;
          registry = members;
          included = [ "base" ];
        };
    };
  };
}
