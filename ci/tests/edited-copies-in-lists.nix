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
