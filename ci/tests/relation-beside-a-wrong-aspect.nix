# BESIDE AN ASPECT THAT IS REFUSED the relation still says who leads where: the fields that ask every receiver are served, for
# their names and for everybody else. Who reads the aspect's entry is refused, by every way to it. A function and a set say the
# same. Programs: ci/fixtures/relation-beside-a-wrong-aspect.nix. A missing attribute ends the evaluation of who reads the
# entry: ci/tests-process.nix, `beside-a-missing-attribute`.
args:
let
  f = import ../fixtures/relation-beside-a-wrong-aspect.nix args;
  inherit (builtins) listToAttrs mapAttrs;
  each =
    names: g:
    listToAttrs (
      map (name: {
        inherit name;
        value = g name;
      }) names
    );
  all = answer: each f.ways (_: answer);
  sets = builtins.filter (w: builtins.substring 0 3 w == "set" || w == "both") f.ways;
  asked = tree: mapAttrs (_: f.caught) (f.readers tree);
  refused = mapAttrs (_: _: "refused") (asked (f.tree { } "function" "none"));
  served = mapAttrs (_: _: "served") refused;
  mistakes = [
    "typo"
    "typo-below"
  ];
in
{
  flake.tests.relation-beside-a-wrong-aspect = {
    # the readers answer where nothing is wrong, or their refusals below would say nothing
    test-control-every-reader-answers = {
      expr = each f.ways (how: asked (f.tree { } how "none"));
      expected = all served;
    };
    test-every-reader-of-the-entry-is-refused = {
      expr = each mistakes (what: each f.ways (how: asked (f.tree { } how what)));
      expected = each mistakes (_: all refused);
    };
    # the same where the aspect is reached through another one, and where the desk does not visit a neighbour of it
    test-every-reader-is-refused-through-an-include = {
      expr = each f.ways (how: asked (f.tree { through = true; } how "typo"));
      expected = all refused;
    };
    test-every-reader-is-refused-beside-a-cut = {
      expr = each f.ways (
        how:
        asked (
          f.tree {
            through = true;
            cuts.d = [ "z" ];
          } how "typo"
        )
      );
      expected = all refused;
    };
    # an aspect that the desk does not visit is nobody's mistake
    test-an-aspect-that-is-cut-is-not-asked = {
      expr = each f.ways (
        how:
        f.caught (
          f.content-of "d" (
            f.tree {
              through = true;
              cuts.d = [ "x" ];
            } how "typo"
          )
        )
      );
      expected = all "served";
    };
    # names, and what they say of the other desk: as where nothing is wrong
    test-the-fields-of-the-fleet-are-served = {
      expr = each mistakes (what: each f.ways (how: f.fields (f.tree { } how what)));
      expected = each mistakes (_: each f.ways (how: f.fields (f.tree { } how "none")));
    };
    # A value that throws in a nested aspect: a function's stays unread. A set's is opened where the type finds the lists and
    # functions in it (lib/types.nix `positionsOf`), so it stops the five fields too. That is another place, and a debt.
    test-a-throw-that-nobody-reads = {
      expr = each f.ways (how: f.caught (f.fields (f.tree { } how "throws")));
      expected = all "served" // each sets (_: "refused");
    };
    # `formals`, `scope` and `parts` stand beside an entry and say nothing of whether it stands
    test-what-stands-beside-an-entry-is-served = {
      expr = each f.ways (how: f.beside (f.tree { } how "typo"));
      expected = each f.ways (how: f.beside (f.tree { } how "none"));
    };
  };
}
