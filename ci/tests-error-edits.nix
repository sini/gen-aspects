# WHAT THE REFUSAL OF AN EDITED GUARD SAYS: the aspect, what would be lost and what to write instead, by where the guard was put.
# Each remedy is run in its place by ci/tests/edited-guards.nix. Programs: ci/fixtures/what-an-edit-says.nix.
{ lib, ... }@args:
let
  f = import ./fixtures/what-an-edit-says.nix args;
  exactly = msg: "^" + lib.escapeRegex msg + "$";
  lost =
    at: what: "gen-aspects: aspect `${at}`: it is an edited guard, and its ${what} would be lost. ";
  beside = source: "Write what it adds as a definition beside it, `mkMerge [ ${source} { … } ]`.";
  refused = place: edit: msg: {
    expr =
      (f.tree {
        a = f.sources.lone;
        b = (f.places // f.lonePlaces).${place} f.edits.${edit};
        c = a: f.edits.${edit} a.a;
      }).said;
    expectedError.msg = exactly msg;
  };
in
{
  flake.testsError.edited-guards = {
    test-second-name = refused "second-name" "class" (lost "b" "`T`" + beside "config.aspects.a");
    test-two-fields = refused "second-name" "two" (lost "b" "`T`, `X`" + beside "config.aspects.a");
    test-name-of-a-name = refused "name-of-a-name" "description" (
      lost "b" "`description`" + beside "config.aspects.c"
    );
    test-beside-a-set = refused "beside-a-set" "misspelt-class" (
      lost "b" "`X`" + beside "config.aspects.a"
    );
    test-body-of-a-guard = refused "body-of-a-guard" "class" (
      lost "b" "`T`"
      + "Write what it adds as a guard of its own beside this one, `mkMerge [ (guard <condition> config.aspects.a) (guard <condition> { … }) ]`."
    );
    test-written-there = refused "written-there" "misspelt-class" (lost "b" "`X`" + beside "<guard>");
    test-in-a-list = {
      inherit (refused "in-a-list" "misspelt-class" "") expr;
      expectedError.msg = "^gen-aspects: aspect `b\\.includes\\..*`: it is an edited guard, and its `X` would be lost\\. Write what it adds as an element of its own beside it, `\\[ \\(guard <condition> <body>\\) \\{ … \\} \\]`\\.$";
    };
  };
  # An edited guard below an undeclared key of a body, and an aspect whose `meta` was taken away.
  flake.testsError.what-a-type-says-of-an-aspect = {
    test-below-a-key-of-a-body = {
      expr =
        (f.tree {
          a = f.sources.lone;
          b = a: [ (f.on { kid = f.edits.misspelt-class a.a; }) ];
        }).said;
      expectedError.msg = exactly (lost "b.kid" "`X`" + beside "config.aspects.a");
    };
    test-without-its-meta = {
      expr =
        (f.tree {
          a = [
            ({ lib, ... }: {
              options.ports.http = args.genMerge.mkOption {
                type = args.genMerge.types.int;
                default = 80;
              };
            })
          ];
          b = a: [ (removeAttrs a.a [ "meta" ]) ];
        }).values.b.ports;
      expectedError.msg = "^gen-aspects: aspect `b`: orphan leaf at `b\\.ports\\.http` .* Its `meta` was taken away, for example with `removeAttrs`, and with it what this aspect declares itself\\. Keep `meta`, or declare the key for every aspect\\.$";
    };
  };
}
