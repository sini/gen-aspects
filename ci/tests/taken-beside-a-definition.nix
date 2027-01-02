{ aspects, genMerge, ... }:
let
  className = "nixos";
  cnf.keySemantics.${className}.category = "class";
  schema = aspects.mkAspectSchema cnf;
  vocab = aspects.mkGuardVocab cnf;
  option = genMerge.mkOption { type = genMerge.types.listOf genMerge.types.str; };
  evaluate = under { };
  under =
    gate: xs: rhs: extra:
    (genMerge.evalModuleTree { } (
      [ { options.aspects = (aspects.mkAspectSchema (cnf // gate)).mkAspectOption { }; } ]
      ++ map (x: { aspects.x = x; }) xs
      ++ [
        ({ config, ... }: { aspects.ed = rhs config.aspects.x; })
        { aspects.ed = extra; }
      ]
    )).config.aspects;
  mark = markName: { nixos.marks = [ markName ]; };
  marks =
    value:
    builtins.sort builtins.lessThan
      (genMerge.evalModuleTree { } [
        { options.marks = option; }
        value.nixos
      ]).config.marks;
  two =
    let
      as =
        (genMerge.evalModuleTree { } [
          { options.aspects = schema.mkAspectOption { }; }
          { aspects.x = mark "u"; }
          { aspects.y = mark "v"; }
          ({ config, ... }: { aspects.ed = config.aspects.x; })
          ({ config, ... }: { aspects.ed = config.aspects.y; })
        ]).config.aspects;
    in
    marks as.ed;
  one =
    xs: rhs: extra:
    let
      a = evaluate xs rhs extra;
    in
    {
      source = a.x.meta.loc;
      place = a.ed.meta.loc;
      inherit (a.ed) key description;
      marks = marks a.ed;
    };
  check = x: ed: expected: {
    expr = (evaluate [ x ] (x: x) ed).ed.description;
    inherit expected;
  };
in
{
  flake.tests.taken-beside-a-definition = {
    test-address-and-edit = {
      expr = one [ (mark "u") ] (x: x // mark "edit") (mark "w");
      expected = {
        source = [ "x" ];
        place = [ "ed" ];
        key = "ed";
        description = "Aspect ed";
        marks = [
          "edit"
          "w"
        ];
      };
    };
    test-two-takes = {
      expr = two;
      expected = [
        "u"
        "v"
      ];
    };
    test-generated = check (mark "u") (mark "w") "Aspect ed";
    test-equal-text-is-generated = check (
      (mark "u") // { description = "Aspect x"; }
    ) (mark "w") "Aspect ed";
    test-authored = check ((mark "u") // { description = "source text"; }) (mark "w") "source text";
    test-two-authored-conflict = {
      expr =
        (builtins.tryEval
          (evaluate [ { description = "source text"; } ] (x: x) { description = "receiving text"; })
          .ed.description
        ).success;
      expected = false;
    };
    test-losing-description-is-unread = check { description = throw "losing description"; } {
      description = genMerge.mkForce "receiving text";
    } "receiving text";
    test-authored-metadata = {
      expr = (evaluate [ { meta.tag = "author"; } ] (x: x) { }).ed.meta.tag;
      expected = "author";
    };
    # An edit of the source's `meta` leaves its place out; the value is the same aspect.
    test-edited-metadata = {
      expr = (evaluate [ (mark "u") ] (x: x // { meta.tag = "edit"; }) (mark "w")).ed.meta;
      expected = {
        aspect-chain = [ ];
        loc = [ "ed" ];
        tag = "edit";
      };
    };
    test-a-name-that-was-written = {
      expr = (evaluate [ (mark "u") ] (x: x // { name = "written"; }) (mark "w")).ed.name;
      expected = "written";
    };
    # A class that the source does not give is not written by it.
    test-an-absent-class-says-nothing = {
      expr = marks (evaluate [ { description = "no class"; } ] (x: x) (mark "w")).ed;
      expected = [ "w" ];
    };
    # A limit: in the value a `null` that somebody wrote is the one that nobody did. Two plain definitions are refused here.
    test-a-written-null-is-not-seen = {
      expr = {
        taken = marks (evaluate [ { ${className} = null; } ] (x: x) (mark "w")).ed;
        plain =
          (builtins.tryEval
            (evaluate [
              (mark "w")
              { ${className} = null; }
            ] (x: x) { }).x.${className}
          ).success;
      };
      expected = {
        taken = [ "w" ];
        plain = false;
      };
    };
    # Alone the value is the reference that it was.
    test-alone-it-keeps-its-place = {
      expr =
        ((genMerge.evalModuleTree { } [
          { options.aspects = schema.mkAspectOption { }; }
          { aspects.x = mark "u"; }
          ({ config, ... }: { aspects.ed = config.aspects.x; })
        ]).config.aspects
        ).ed.key;
      expected = "x";
    };
    # A nested aspect that the source alone has stands at its place here.
    test-nested-address-of-one = {
      expr =
        let
          nested = (evaluate [ { sub = mark "u"; } ] (x: x) (mark "w")).ed.sub;
        in
        {
          inherit (nested) key description;
          marks = marks nested;
        };
      expected = {
        key = "ed/sub";
        description = "Aspect sub";
        marks = [ "u" ];
      };
    };
    test-beside-a-function = {
      expr = marks (evaluate [ (mark "u") ] (x: x) ({ lib, ... }: mark "w")).ed;
      expected = [
        "u"
        "w"
      ];
    };
    # What is wrong is refused as it is in two plain definitions: a field that the type writes, and a misspelt key.
    test-what-is-wrong-is-refused = {
      expr =
        let
          refused = v: !(builtins.tryEval (builtins.deepSeq v v)).success;
          take = edit: (evaluate [ (mark "u") ] edit (mark "w")).ed;
          closed = edit: (under { closedKeys = true; } [ (mark "u") ] edit (mark "w")).ed;
          recursive =
            edit:
            (under {
              closedKeys = true;
              recursiveClosed = true;
              freeformKeys = [ "sub" ];
            } [ (mark "u") ] edit (mark "w")).ed;
          element = under { closedKeys = true; } [ { includes = [ { nixso.marks = [ "e" ]; } ]; } ] (x: x) (
            mark "w"
          );
        in
        {
          key = refused (take (x: x // { key = "other"; })).key;
          id = refused (take (x: x // { id_hash = "other"; })).id_hash;
          place = refused (take (x: x // { meta.loc = [ "other" ]; })).key;
          chain =
            refused
              (take (
                x:
                x
                // {
                  meta = x.meta // {
                    aspect-chain = [ "other" ];
                  };
                }
              )).key;
          name = refused (take (x: x // { name = 3; })).name;
          description = refused (take (x: x // { description = 3; })).description;
          misspelt = refused (closed (x: x // { nixso.marks = [ "e" ]; })).nixso;
          misspelt-below = refused (recursive (x: x // { sub.nixso.marks = [ "e" ]; })).sub.nixso;
          misspelt-in-a-list = refused (map (e: e.nixos) element.ed.includes);
          orphan = refused (take (x: x // { sub.low = 3; })).sub.low;
          right = refused (marks (closed (x: x)));
        };
      expected = {
        key = true;
        id = true;
        place = true;
        chain = true;
        name = true;
        description = true;
        misspelt = true;
        misspelt-below = true;
        misspelt-in-a-list = true;
        orphan = true;
        right = false;
      };
    };
    # Today's answer, and not the wanted one: beside a definition an edit of an aspect with a guard is lost, and nothing says so.
    test-an-edit-of-a-guarded-source-is-lost-today = {
      expr =
        let
          ed =
            (evaluate [
              (mark "u")
              (aspects.guard (aspects.pred.has "host") (mark "g"))
            ] (x: x // mark "edit") (mark "w")).ed;
        in
        marks (vocab.applyGuard { host = "h"; } ed);
      expected = [
        "g"
        "u"
        "w"
      ];
    };
    test-nested-address = {
      expr =
        let
          nested = (evaluate [ { sub = mark "u"; } ] (x: x) { sub = mark "w"; }).ed.sub;
        in
        {
          inherit (nested.meta) loc;
          marks = marks nested;
        };
      expected = {
        loc = [
          "ed"
          "sub"
        ];
        marks = [
          "u"
          "w"
        ];
      };
    };
  };
}
