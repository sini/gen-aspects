# WHO PUT A KEY ON AN ASPECT, ITS TYPE OR AN EDIT (lib/typed-with.nix). An aspect that is taken by its value is served with the
# options of its own, with those of the tree that it comes from and with what that tree let stand, wherever it is put; what an edit adds is
# refused as the same words in a definition are. Every road gives the same answer. Programs are read through ci/fixtures/what-an-edit-says.nix.
args:
let
  f = import ../fixtures/what-an-edit-says.nix args;
  inherit (args) aspects genMerge;
  inherit (builtins) mapAttrs;
  inherit (f) m on listing;
  inherit (genMerge) mkMerge mkOverride mkOption;
  inherit (genMerge) types;
  optional =
    default:
    mkOption {
      inherit default;
      type = types.raw;
    };
  keySemantics = {
    T.category = "class";
    U.category = "class";
  };
  own =
    { lib, ... }:
    {
      options.ports = optional { };
      config = m "o" // {
        ports.http = 80;
      };
    };
  ownUnset =
    { lib, ... }:
    {
      options.ports = optional { http = 80; };
      config = m "o";
    };
  # another tree, with no gate and a class more
  far = farAt "x";
  farAt =
    key: aspect:
    (args.mkSchemaEval {
      keySemantics = keySemantics // {
        D.category = "class";
      };
      modules = [ { config.aspects.${key} = aspect; } ];
    }).config.aspects.${key};
  # an option of the aspect type that is no registry
  held =
    aspect:
    (genMerge.evalModuleTree { } [
      {
        options.held = mkOption { type = types.attrsOf (aspects.aspectType { inherit keySemantics; }); };
      }
      { held.a = aspect; }
    ]).config.held.a;
  X.X.marks = [ "lost" ];
  # the definitions of `a`, and the value taken, made of the tree
  sources = {
    option-of-its-own = {
      a = own;
      taken = a: a.a;

    };
    option-of-its-own-unset = {
      a = ownUnset;
      taken = a: a.a;

    };
    class-of-another-tree = {
      a = m "a";
      taken = _: far (m "x" // { D.marks = [ "d" ]; });

    };
    class-of-another-tree-unset = {
      a = m "a";
      taken = _: far (m "x");

    };
    # it stands there where it stands here
    of-another-tree-at-the-same-place = {
      a = m "a";
      taken = _: farAt "b" (m "x" // { D.marks = [ "d" ]; });
    };
    number-of-another-tree = {
      a = m "a";
      taken = _: far (m "x" // { size = 3; });

    };
    held-elsewhere = {
      a = m "a";
      taken = _: held (m "h" // { size = 3; });

    };
    child-below-a-listed-key = {
      a.kid = m "k" // listing [ (m "i" // { low = m "l"; }) ];
      taken = a: a.a.kid;

    };
  };
  places = {
    second-name = v: [ v ];
    in-a-list = v: [ (listing [ v ]) ];
    beside-a-guard = v: [
      (on (m "G"))
      v
    ];
    below-a-key = v: [ { kid = v; } ];
  };
  read =
    gate: a: b:
    let
      t = f.tree { inherit gate a b; };
    in
    f.caught (
      builtins.deepSeq [
        (map (v: map (e: e.key or null) (v.entry.includes or [ ])) t.instances)
        (t.values.b.kid.T or null)
      ] t.said
    );
  # an aspect of no registry here leads nowhere from a list, so it is asked as who visits it asks
  visit =
    gate: a: b:
    f.caught (builtins.deepSeq (f.tree { inherit gate a b; }).visits [ "visited" ]);
  each =
    edit:
    mapAttrs (
      gate: _:
      mapAttrs (
        _: s:
        mapAttrs (
          place: put: (if place == "in-a-list" then visit else read) gate [ s.a ] (a: put (edit (s.taken a)))
        ) places
      ) sources
    ) f.gates;
  # the answers that are not as expected, by gate, source and place
  other =
    test: table:
    builtins.concatMap (
      gate:
      builtins.concatMap (
        s:
        map (place: "${gate} ${s} ${place}") (
          builtins.filter (place: !(test gate place table.${gate}.${s}.${place})) (builtins.attrNames places)
        )
      ) (builtins.attrNames sources)
    ) (builtins.attrNames f.gates);
  # got and twin, by gate, for a form of an edit beside the same words in a definition
  twins =
    forms:
    mapAttrs (
      _: form:
      mapAttrs (gate: _: {
        got = read gate [ (form.a or (m "a")) ] form.got;
        twin = read gate [ (m "a") ] form.twin;
      }) f.gates
    ) forms;
  disagree =
    forms:
    builtins.concatMap (
      form:
      map (gate: "${form} ${gate}") (
        builtins.filter (gate: (twins forms).${form}.${gate}.got != (twins forms).${form}.${gate}.twin) (
          builtins.attrNames f.gates
        )
      )
    ) (builtins.attrNames forms);
  G = on (m "G");
  weak.X = mkOverride 20000 X.X;
  package = {
    type = "derivation";
    name = "p";
    outPath = "/nix/store/p";
    all = [ package ];
  };
  carried = f.tree {
    a = [
      (on (m "G"))
      (on (m "H"))
    ];
    b = a: [ a.a ];
    c = a: a.a // X;
  };
  vocab = aspects.mkGuardVocab {
    nodeKinds = [ "desk" ];
    inherit keySemantics;
  };
in
{
  flake.tests.what-a-type-says-of-an-aspect = {
    test-what-was-not-edited-is-served = {
      expr = other (
        _: _: r:
        r != "refused"
      ) (each (v: v));
      # The element that stands in its list is declared anew beside the guard, under the gate of `b`, and holds a key that is not listed.
      expected = [ "closed child-below-a-listed-key beside-a-guard" ];
    };
    # not `[ ]` for a source whose words are delivered there
    test-control-its-words-arrive = {
      expr = mapAttrs (_: s: (each (v: v)).open.${s}.second-name) (mapAttrs (s: _: s) sources);
      expected = {
        option-of-its-own = [ "o" ];
        option-of-its-own-unset = [ "o" ];
        class-of-another-tree = [ "x" ];
        class-of-another-tree-unset = [ "x" ];
        of-another-tree-at-the-same-place = [ "x" ];
        number-of-another-tree = [ "x" ];
        held-elsewhere = [ "h" ];
        child-below-a-listed-key = [ "k" ];
      };
    };
    # With no gate an undeclared key of an element is nobody's (ADR-0025 item 1).
    test-what-an-edit-adds-is-refused = {
      expr = other (
        gate: place: r:
        (r == "refused") == (gate != "open" || place != "in-a-list")
      ) (each (v: v // X));
      expected = [ ];
    };
    test-what-its-type-says = {
      expr =
        mapAttrs
          (
            _: s:
            let
              t = f.tree {
                a = [ s.a ];
                b = a: [ (s.taken a) ];
              };
              said = (s.taken t.values).meta.__typed;
            in
            {
              data = builtins.filter (k: said.left.${k}) (builtins.attrNames said.left);
              inherit (said) top;
              # beside those of the tree's own classes
              more = builtins.filter (k: k == "D" || k == "ports") said.names;
            }
          )
          {
            inherit (sources)
              option-of-its-own
              class-of-another-tree
              held-elsewhere
              child-below-a-listed-key
              ;
          };
      expected = {
        option-of-its-own = {
          data = [ ];
          more = [ "ports" ];
          top = true;
        };
        class-of-another-tree = {
          data = [ ];
          more = [ "D" ];
          top = true;
        };
        held-elsewhere = {
          data = [ "size" ];
          more = [ ];
          top = true;
        };
        child-below-a-listed-key = {
          data = [ ];
          more = [ ];
          top = false;
        };
      };
    };
    # One whose `meta` was taken away is judged by the names of this tree.
    test-an-aspect-without-its-meta = {
      expr =
        let
          cut = v: removeAttrs v [ "meta" ];
          b = a: read "open" [ a ];
        in
        {
          as-it-is = b (m "a") (a: [ (cut a.a) ]);
          edited = b (m "a") (a: [ (cut a.a // X) ]);
          option-of-its-own = b own (a: [ (cut a.a) ]);
        };
      expected = {
        as-it-is = [ "a" ];
        edited = "refused";
        option-of-its-own = "refused";
      };
    };
    # At a declared position a number at an undeclared key is silent (ADR-0025 item 1), and stays so where the aspect is put below a key.
    test-a-number-that-an-edit-writes = {
      expr = mapAttrs (_: v: read "open" [ (m "a" // { low = m "l"; }) ] (a: [ { kid = v a; } ])) {
        on-an-aspect-of-the-tree = a: a.a // { size = 3; };
        on-one-held-elsewhere = _: held (m "h") // { size = 3; };
        on-a-nested-one = a: a.a.low // { size = 3; };
      };
      expected = {
        on-an-aspect-of-the-tree = [ ];
        on-one-held-elsewhere = [ ];
        on-a-nested-one = "refused";
      };
    };
    # What is said of the aspects that were taken is not said of the one they are definitions of.
    test-two-that-were-typed-apart = {
      expr =
        let
          t = f.tree {
            a = [ own ];
            b = a: [
              a.a
              (far (m "x"))
            ];
          };
        in
        builtins.filter (k: k == "D" || k == "ports") t.values.b.meta.__typed.names;
      expected = [ ];
    };
    # Below a guard or beside one an undeclared key makes no aspect, so who uses the aspect above it is told.
    test-an-edit-is-refused-as-its-words-are = {
      expr = disagree {
        guard-below-a-key-of-a-body = {
          a = G;
          got = a: [ (on { kid = a.a // X; }) ];
          twin = _: [ (on { kid = on (m "G" // X); }) ];
        };
        guard-below-two-keys-of-a-body = {
          a = G;
          got = a: [ (on { kid.low = a.a // X; }) ];
          twin = _: [ (on { kid.low = on (m "G" // X); }) ];
        };
        guard-below-a-key-beside-a-guard = {
          a = G;
          got = a: [
            (on (m "q"))
            { kid = a.a // X; }
          ];
          twin = _: [
            (on (m "q"))
            { kid = on (m "G" // X); }
          ];
        };
        weaker-than-a-default-in-a-guard = {
          got = _: [ (on (m "a" // weak)) ];
          twin = _: [ (m "a" // weak) ];
        };
        weaker-than-a-default-on-a-copy = {
          got = a: [ (a.a // weak) ];
          twin = _: [ (m "a" // weak) ];
        };
        right-guard-below-a-key-of-a-body = {
          a = G;
          got = a: [ (on (m "q" // { kid = a.a; })) ];
          twin = _: [ (on (m "q" // { kid = on (m "G"); })) ];
        };
      };
      expected = [ ];
    };
    # Nobody opens a package that stands below a listed key of an element.
    test-a-package-on-a-copy-in-a-list = {
      expr = mapAttrs (_: w: read "closed" [ (m "a") ] (a: [ (listing [ (a.a // w) ]) ])) {
        at-a-listed-key.kid = package;
        below-it.kid.p = package;
        at-another-key.other = package;
      };
      expected = {
        at-a-listed-key = [ ];
        below-it = [ ];
        at-another-key = "refused";
      };
    };
    # where the gate goes on below the key
    test-below-a-copy-in-a-list = {
      expr = mapAttrs (_: w: read "recursive" [ (m "a") ] (a: [ (listing [ (a.a // w) ]) ])) {
        guard.kid = on X;
        function.kid.__functor = _: { desk, ... }: m "k";
        right.kid = on (m "k");
      };
      expected = {
        guard = "refused";
        function = "refused";
        right = [ ];
      };
    };
    # An element that is taken with the list it stands in is declared here anew, with the options of its own.
    test-an-element-with-an-option-of-its-own = {
      expr = mapAttrs (
        gate: _:
        read gate [ (m "a" // listing [ own ]) ] (a: [
          (on (m "G"))
          a.a
        ])
      ) f.gates;
      expected = mapAttrs (_: _: [
        "G"
        "a"
      ]) f.gates;
    };
    # the same in the list of a guard's body, where a function beside the guard types it
    test-an-element-of-a-body-with-an-option-of-its-own = {
      expr = mapAttrs (
        gate: _:
        read gate [ (on (listing [ own ])) ] (a: [
          ({ lib, ... }: m "f")
          a.a
        ])
      ) f.gates;
      expected = mapAttrs (_: _: [ "f" ]) f.gates;
    };
    test-a-guard-by-itself-in-a-list = {
      expr = mapAttrs (_: w: read "open" [ (m "a") ] (_: [ (listing [ (G // w) ]) ])) {
        name.name = "E";
        meta.meta.note = "E";
        none = { };
      };
      expected = {
        name = "refused";
        meta = "refused";
        none = [ "G" ];
      };
    };
    # Applied by hand, without the walk. Main gave the guards without the edit.
    test-an-edited-aspect-of-two-guards-applied-by-hand = {
      expr = mapAttrs (_: v: f.caught (builtins.attrNames (vocab.applyGuard { desk = "d"; } v))) {
        inherit (carried.values) b c;
      };
      expected = {
        b = [ "T" ];
        c = "refused";
      };
    };
    # gen-link reads the name `__judged` of a carrier as: a plain definition is among the guards.
    test-what-is-asked-stands-where-there-is-a-question = {
      expr = {
        taken = carried.values.b ? __judged;
        edited = carried.values.c ? __judged;
        taken-beside-a-guard =
          (f.tree {
            a = [ G ];
            b = a: [
              a.a
              (on (m "q"))
            ];
          }).values.b
            ? __judged;
        beside-a-set =
          (f.tree {
            a = [ G ];
            b = a: [
              a.a
              { kid = m "k"; }
            ];
          }).values.b
            ? __judged;
      };
      expected = {
        taken = false;
        edited = true;
        taken-beside-a-guard = false;
        beside-a-set = true;
      };
    };
    # An aspect of a namespace that is put among `aspects`: the namespace is this flake's own, or another's that declares an option more.
    test-an-aspect-of-a-namespace = {
      expr =
        let
          schema = aspects.mkAspectSchema { keySemantics.T.category = "class"; };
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
            )).config;
          web = {
            tools.web = m "W" // {
              kid = m "k";
            };
          };
          far =
            (run
              [ ]
              [
                { config.schema.aspect.options.opt = optional null; }
                web
                { tools.web.opt.on = true; }
              ]
            ).tools;
          b =
            from: modules: edit:
            (run from (modules ++ [ ({ config, ... }: { aspects.b = edit config.tools.web; }) ])).aspects.b;
          edits = {
            none = v: (b v.from v.modules (w: w)).T;
            right = v: (b v.from v.modules (w: w // m "n")).T;
            misspelt = v: (b v.from v.modules (w: w // X)).X;
            misspelt-below = v: (b v.from v.modules (w: w // { kid = w.kid // X; })).kid.X;
          };
          answers = v: mapAttrs (_: e: if f.caught (e v) == "refused" then "refused" else "served") edits;
        in
        {
          this-flake = answers {
            from = [ ];
            modules = [ web ];
          };
          another = answers {
            from = [ far ];
            modules = [ ];
          };
        };
      expected =
        let
          all = {
            none = "served";
            right = "served";
            misspelt = "refused";
            misspelt-below = "refused";
          };
        in
        {
          this-flake = all;
          another = all;
        };
    };
  };
}
