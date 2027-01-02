# UNDER A CLOSED GATE AN UNDECLARED KEY IN A LIST IS REFUSED BY WHO VISITS THE ELEMENT, also where an edit wrote it on a copy:
# the type judged the aspect and not what `//` put beside that. With no gate an element's undeclared key is nobody's (ADR-0025
# item 1). The same copies as definitions: ci/tests/refusals-by-every-road.nix. Programs: ci/fixtures/what-an-edit-says.nix.
args:
let
  f = import ../fixtures/what-an-edit-says.nix args;
  inherit (builtins) mapAttrs;
  inherit (f) m on listing;
  ways = {
    # the twin: the words of an edit in an element that is written in place
    in-place = w: _: [ (listing [ (m "e" // w) ]) ];
    below-an-element = w: _: [ (listing [ (m "e" // listing [ (m "i" // w) ]) ]) ];
    copy = w: a: [ (listing [ (a.a // w) ]) ];
    copy-with-a-class = w: a: [ (listing [ (a.a // m "n" // w) ]) ];
    copy-below-an-element = w: a: [ (listing [ (m "i" // listing [ (a.a // w) ]) ]) ];
    element-of-a-copy = w: a: [ (listing [ (a.a // listing (map (e: e // w) a.a.includes)) ]) ];
    element-of-a-second-name = w: a: [ (a.a // listing (map (e: e // w) a.a.includes)) ];
    new-element-of-a-second-name = w: a: [ (a.a // listing [ (m "n" // w) ]) ];
    element-beside-a-guard = w: a: [
      (on (m "G"))
      (a.a // listing (map (e: e // w) a.a.includes))
    ];
    element-beside-a-guard-and-a-function = w: a: [
      (on (m "G"))
      ({ lib, ... }: m "f")
      (a.a // listing (map (e: e // w) a.a.includes))
    ];
  };
  words = {
    misspelt.X.marks = [ "lost" ];
    misspelt-below.foo.X.marks = [ "lost" ];
    number.foo = 3;
    forced.X = args.genMerge.mkForce { marks = [ "lost" ]; };
  };
  read =
    gate: way: w:
    let
      t = f.tree {
        inherit gate;
        a = [ (m "a" // listing [ (m "e") ]) ];
        b = way w;
      };
    in
    {
      # the list as it is written, and as an instance has it
      it = f.caught [
        (builtins.deepSeq t.visits true)
        t.said
        (map (v: map (e: e.key or null) (v.entry.includes or [ ])) t.instances)
      ];
      others = t.other != "refused" && t.graph != "refused";
    };
  table = g: mapAttrs (gate: _: mapAttrs (_: g gate) ways) f.gates;
  refusedIn =
    gate: way:
    builtins.filter (w: (read gate way words.${w}).it == "refused") (builtins.attrNames words);
in
{
  flake.tests.edited-copies-in-lists = {
    test-an-undeclared-key = {
      expr = table refusedIn;
      expected = mapAttrs (
        gate: _: mapAttrs (_: _: if gate == "open" then [ ] else builtins.attrNames words) ways
      ) f.gates;
    };
    # what a context function gives was never in the type's hands, so its firing asks (lib/closed-elements.nix)
    test-in-a-list-that-a-context-function-gives = {
      expr = mapAttrs (
        gate: _:
        mapAttrs (
          _: w:
          let
            t = f.tree {
              inherit gate;
              a = [ (m "a") ];
              returned = a: listing [ (a // w) ];
            };
          in
          f.caught (map (v: map (e: e.key) v.entry.includes) t.instances) == "refused"
        ) (words // { right.U.marks = [ "right" ]; })
      ) f.gates;
      expected = mapAttrs (gate: _: mapAttrs (_: _: gate != "open") words // { right = false; }) f.gates;
    };
    # AN ASPECT TAKEN AS IT IS says nothing new, wherever it is put. One from below a listed key has nested aspects that no gate
    # asked for, and keeps them (gen-demo's corpus does this). A word that an edit adds is asked for as anywhere.
    test-an-aspect-from-below-a-listed-key = {
      expr = mapAttrs (
        gate: _:
        mapAttrs
          (
            _: b:
            let
              t = f.tree {
                inherit gate;
                a = [
                  (
                    m "a"
                    // {
                      kid.part = m "t" // {
                        deep.low = m "l";
                        guarded = on (m "g");
                        # the recursive gate refuses it below a listed key too
                        ${if gate == "recursive" then null else "none"} = null;
                      };
                    }
                  )
                ];
                b = a: [ (b a) ];
              };
            in
            f.caught [
              (builtins.deepSeq t.visits true)
              t.said
              (builtins.attrNames t.values.b)
              (builtins.attrNames (t.values.b.deep or { }))
              t.graph
            ] != "refused"
          )
          {
            in-a-list = a: listing [ a.a.kid.part ];
            below-an-element = a: listing [ (m "i" // listing [ a.a.kid.part ]) ];
            second-name = a: a.a.kid.part;
            second-name-with-a-class = a: a.a.kid.part // { U.marks = [ "right" ]; };
            in-a-copy-s-list = a: a.y // listing [ a.a.kid.part ];
            the-whole = a: listing [ a.a ];
            edited = a: listing [ (a.a.kid.part // words.misspelt) ];
            edited-below = a: listing [ (a.a.kid.part // { deep = a.a.kid.part.deep // words.misspelt; }) ];
            taken-from-elsewhere = a: listing [ (a.y // { deep = a.a.kid.part.deep; }) ];
          }
      ) f.gates;
      expected = mapAttrs (gate: _: {
        in-a-list = true;
        below-an-element = true;
        second-name = true;
        second-name-with-a-class = true;
        in-a-copy-s-list = true;
        the-whole = true;
        edited = gate == "open";
        edited-below = gate == "open";
        # a key that nobody declared, where no list of the gate has it
        taken-from-elsewhere = gate != "closed";
      }) f.gates;
    };
    # A number at the top of an aspect is nobody's with no gate (ADR-0025 item 1), and putting the aspect below a key is no edit.
    test-a-number-of-a-taken-aspect = {
      expr =
        mapAttrs
          (
            _: b:
            let
              t = f.tree {
                a = [
                  (
                    m "a"
                    // {
                      size = 3;
                      part = m "t";
                    }
                  )
                ];
                b = a: [ (b a) ];
              };
            in
            f.caught [
              (builtins.attrNames t.values.b.foo)
              t.graph
            ] != "refused"
            && f.caught t.values.b.foo.size == 3
          )
          {
            taken = a: m "b" // { foo = a.a; };
            # below a key of its own it was never allowed, so there an edit wrote it
            written-below-a-key =
              a:
              m "b"
              // {
                foo = a.a.part // {
                  size = 3;
                };
              };
          };
      expected = {
        taken = true;
        written-below-a-key = false;
      };
    };
    # So it is beside a guard, where a plain definition is held until the guard is fired.
    test-a-number-of-a-taken-aspect-beside-a-guard = {
      expr =
        let
          inherit (args.genMerge) mkForce mkMerge;
          kid =
            put:
            let
              t = f.tree {
                a = [
                  (
                    m "a"
                    // {
                      size = 3;
                      part = m "t";
                    }
                  )
                ];
                b = a: [
                  (on (m "G"))
                  (put a)
                ];
              };
            in
            f.caught [
              t.said
              (builtins.concatMap (v: if v.entry ? foo then [ v.entry.foo.size ] else [ ]) t.instances)
            ];
        in
        {
          taken = kid (a: m "b" // { foo = a.a; });
          forced = kid (a: m "b" // { foo = mkForce a.a; });
          below-a-copy = kid (a: a.y // { foo = a.a; });
          written-below-a-key = kid (
            a:
            m "b"
            // {
              foo = a.a.part // {
                size = 3;
              };
            }
          );
          # the other definition is taken away, so the aspect stands alone again
          forced-over-another = kid (
            a:
            mkMerge [
              (m "b")
              { foo = m "k"; }
              { foo = mkForce a.a; }
            ]
          );
          # two definitions at one key are merged as a new aspect there
          written-twice = kid (
            a:
            mkMerge [
              { foo = a.a; }
              { foo = m "k"; }
            ]
          );
          written-plain = kid (
            _:
            m "b"
            // {
              foo = m "k" // {
                size = 3;
              };
            }
          );
        };
      expected = {
        taken = [
          [
            "G"
            "b"
          ]
          [ 3 ]
        ];
        forced = [
          [
            "G"
            "b"
          ]
          [ 3 ]
        ];
        forced-over-another = [
          [
            "G"
            "b"
          ]
          [ 3 ]
        ];
        below-a-copy = [
          [
            "G"
            "y"
          ]
          [ 3 ]
        ];
        written-below-a-key = "refused";
        written-twice = "refused";
        written-plain = "refused";
      };
    };
    # An aspect of another tree, whose own options are not known here. In the tree where they are missing the same value is an
    # orphan leaf.
    test-what-another-tree-declares = {
      expr =
        let
          tree =
            providerPrefix: declares: aspect:
            (args.mkSchemaEval {
              inherit providerPrefix;
              keySemantics.T.category = "class";
              modules = [
                { config.aspects = aspect; }
              ]
              ++ (
                if declares then
                  [
                    {
                      config.schema.aspect.options.opt = args.genMerge.mkOption {
                        type = args.genMerge.types.raw;
                        default = null;
                      };
                    }
                  ]
                else
                  [ ]
              );
            }).config.aspects;
          far =
            (tree [ "far" ] true {
              x.kid = m "k" // {
                opt.enable = true;
              };
            }).x;
        in
        {
          placed = (tree [ ] false { b = far; }).b.kid.opt.enable;
          written =
            f.caught
              (tree [ ] false {
                b.kid = m "k" // {
                  opt.enable = true;
                };
              }).b.kid.opt.enable;
        };
      expected = {
        placed = true;
        written = "refused";
      };
    };
    # An aspect that comes by a namespace brings the names that were declared for it there, and keeps them under a second name in
    # the same namespace here. What an edit adds is no such name.
    test-what-an-imported-aspect-declares = {
      expr =
        let
          inherit (args) genMerge;
          schema = args.aspects.mkAspectSchema { keySemantics.T.category = "class"; };
          run =
            from: modules:
            (genMerge.evalModuleTree { } (
              [
                { options.schema = schema.schemaOption; }
                (schema.mkAspectModule { })
                (schema.mkNamespace {
                  name = "tools";
                  inherit from;
                })
              ]
              ++ modules
            )).config.tools;
          far =
            run
              [ ]
              [
                {
                  config.schema.aspect.options.opt = genMerge.mkOption {
                    type = genMerge.types.raw;
                    default = null;
                  };
                }
                {
                  tools.web = m "W" // {
                    opt.enable = true;
                    kid = m "k" // {
                      opt.enable = true;
                    };
                  };
                }
              ];
          b = put: (run [ far ] [ ({ config, ... }: { tools.b = put config.tools.web; }) ]).b;
        in
        {
          second-name = f.caught (b (web: web)).opt.enable;
          second-name-nested = f.caught (b (web: web)).kid.opt.enable;
          with-a-class = f.caught (b (web: web // m "n")).opt.enable;
          below-a-key =
            f.caught
              (b (web: {
                foo = web;
              })).foo.opt.enable;
          misspelt = f.caught (b (web: web // words.misspelt)).X;
          misspelt-below = f.caught (b (web: web // { kid = web.kid // words.misspelt; })).kid.X;
        };
      expected = {
        second-name = true;
        second-name-nested = true;
        with-a-class = true;
        below-a-key = true;
        misspelt = "refused";
        misspelt-below = "refused";
      };
    };
    test-control-the-copies-are-served = {
      expr = table (
        gate: way:
        (read gate way { }).it != "refused" && (read gate way { U.marks = [ "right" ]; }).it != "refused"
      );
      expected = table (_: _: true);
    };
    test-nobody-else-is-refused = {
      expr = table (gate: way: (read gate way words.misspelt).others);
      expected = table (_: _: true);
    };
    # a nested aspect that the recursive gate admits is no mistake in a copy either, made there or taken from the tree
    test-a-right-nested-aspect = {
      expr = mapAttrs (
        _: w:
        map (way: (read "recursive" ways.${way} w).it != "refused") [
          "copy"
          "element-of-a-copy"
        ]
      ) { written.foo = m "k"; };
      expected.written = [
        true
        true
      ];
    };
  };
}
