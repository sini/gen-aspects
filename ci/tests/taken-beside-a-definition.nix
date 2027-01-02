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
  classes = {
    never-written = {
      __absent = true;
    };
    written-null = null;
    forced-null = genMerge.mkForce null;
    default-null = genMerge.mkDefault null;
    conditional-null = genMerge.mkIf true null;
    forced-content = genMerge.mkForce { marks = [ "u" ]; };
  };
  # x with one of them, beside w: taken by its value, and included by its name
  beside =
    class:
    let
      as = evaluate [ (if class ? __absent then { } else { nixos = class; }) ] (x: x) (mark "w");
      named = evaluate [ (if class ? __absent then { } else { nixos = class; }) ] (_: { }) (
        mark "w" // { includes = [ "x" ]; }
      );
    in
    {
      taken = marks as.ed;
      named =
        builtins.sort builtins.lessThan
          (genMerge.evalModuleTree { } (
            [ { options.marks = option; } ]
            ++ builtins.filter (m: m != null) [
              named.ed.nixos
              named.x.nixos
            ]
          )).config.marks;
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
        # what its own type says of it (lib/typed-with.nix), and not what was said of the source
        __typed = {
          names = [ "nixos" ];
          left = { };
          top = true;
        };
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
    # A priority on a whole class ends at its aspect: what x says of the class is settled in x, and a `null` is that x gives
    # nothing. So the value taken says what an include of x by name does.
    test-a-class-says-what-its-include-says = {
      expr = builtins.mapAttrs (_: class: (beside class).taken) classes;
      expected = builtins.mapAttrs (_: class: (beside class).named) classes;
    };
    test-what-they-say = {
      expr = builtins.mapAttrs (_: class: (beside class).taken) classes;
      expected = {
        never-written = [ "w" ];
        written-null = [ "w" ];
        forced-null = [ "w" ];
        default-null = [ "w" ];
        conditional-null = [ "w" ];
        forced-content = [
          "u"
          "w"
        ];
      };
    };
    test-what-they-say-below = {
      expr = builtins.mapAttrs (
        _: class: marks (evaluate [ { sub.nixos = class; } ] (x: x) { sub = mark "w"; }).ed.sub
      ) (removeAttrs classes [ "never-written" ]);
      expected = {
        written-null = [ "w" ];
        forced-null = [ "w" ];
        default-null = [ "w" ];
        conditional-null = [ "w" ];
        forced-content = [
          "u"
          "w"
        ];
      };
    };
    # To empty the class in ed, say it in ed, or in the edit of what it takes.
    test-a-forced-null-in-the-receiver-empties-it = {
      expr = {
        written = (evaluate [ (mark "u") ] (x: x) { nixos = genMerge.mkForce null; }).ed.nixos;
        edited = (evaluate [ (mark "u") ] (x: x // { nixos = genMerge.mkForce null; }) (mark "w")).ed.nixos;
      };
      expected = {
        written = null;
        edited = null;
      };
    };
    # A function at a class key of x stands in its list and is part of its class: whoever forces the class takes it away, and
    # whoever forces the list leaves it. `class` and `list`: what the function says, and x's other include, where ed writes so.
    test-a-force-reaches-the-class-functions-of-its-class = {
      expr =
        let
          function = aspects.guard (aspects.pred.has "host") (mark "function") // {
            writtenAtClassKey = "nixos";
          };
          under' =
            extra:
            builtins.concatMap
              (
                e:
                if builtins.isString e then
                  [ e ]
                else if e ? writtenAtClassKey then
                  marks (vocab.applyGuard { host = "h"; } e)
                else
                  [ ]
              )
              (evaluate [
                {
                  includes = [
                    "y"
                    function
                  ];
                }
              ] (x: x) extra).ed.includes;
          force = genMerge.mkForce;
          sort = builtins.sort builtins.lessThan;
          both = property: {
            class = sort (under' {
              nixos = property { marks = [ "w" ]; };
            });
            list = sort (under' {
              includes = property [ "z" ];
            });
          };
        in
        {
          forced = both force;
          conditional = both (v: genMerge.mkIf true (force v));
          off = both (v: genMerge.mkIf false (force v));
          merged = both (v: genMerge.mkMerge [ (force v) ]);
          ordinary = both (genMerge.mkOverride 100);
          stronger-than-ordinary = both (genMerge.mkOverride 99);
          default = both genMerge.mkDefault;
        };
      expected =
        let
          forced = {
            class = [ "y" ];
            list = [
              "function"
              "z"
            ];
          };
          whole = [
            "function"
            "y"
          ];
        in
        {
          inherit forced;
          conditional = forced;
          merged = forced;
          stronger-than-ordinary = forced;
          off = {
            class = whole;
            list = whole;
          };
          default = {
            class = whole;
            list = whole;
          };
          ordinary = {
            class = whole;
            list = [
              "function"
              "y"
              "z"
            ];
          };
        };
    };
    # A class that is broken is refused where it is read, and nothing else of the aspect with it, in both orders of the definitions.
    test-a-broken-class-is-refused-alone = {
      expr =
        let
          read =
            x: own: order:
            let
              definitions = [
                ({ config, ... }: { aspects.ed = config.aspects.x; })
                { aspects.ed = mark "w"; }
              ]
              ++ map (d: { aspects.ed = d; }) own;
              as =
                (genMerge.evalModuleTree { } (
                  [
                    {
                      options.aspects =
                        (aspects.mkAspectSchema {
                          keySemantics = {
                            nixos.category = "class";
                            home.category = "class";
                          };
                        }).mkAspectOption
                          { };
                    }
                    { aspects = { inherit x; }; }
                  ]
                  ++ order definitions
                )).config.aspects;
            in
            {
              nixos = marks as.ed;
              includes = builtins.length as.ed.includes;
              home = (builtins.tryEval (builtins.seq as.ed.home true)).success;
            };
          reverse = builtins.foldl' (acc: d: [ d ] ++ acc) [ ];
          both = x: own: [
            (read x own (ds: ds))
            (read x own reverse)
          ];
          broken = throw "a broken class";
          forced.home = genMerge.mkForce { };
        in
        {
          type = both (mark "u" // { home = 3; }) [ ];
          source = both (mark "u" // { home = broken; }) [ ];
          receiver = both (mark "u") [ { home = broken; } ];
          outranked = both (mark "u" // { home = broken; }) [ forced ];
        };
      expected =
        let
          served = home: {
            nixos = [
              "u"
              "w"
            ];
            includes = 0;
            inherit home;
          };
          twice = x: [
            x
            x
          ];
        in
        {
          type = twice (served false);
          source = twice (served false);
          receiver = twice (served false);
          outranked = twice (served true);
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
    # main gave what the source says, without the edit
    test-an-edit-of-a-guarded-source-is-refused = {
      expr =
        let
          ed =
            (evaluate [
              (mark "u")
              (aspects.guard (aspects.pred.has "host") (mark "g"))
            ] (x: x // mark "edit") (mark "w")).ed;
        in
        builtins.tryEval (marks (vocab.applyGuard { host = "h"; } ed));
      expected = {
        success = false;
        value = false;
      };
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
