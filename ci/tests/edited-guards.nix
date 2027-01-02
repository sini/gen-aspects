# AN EDIT OF A GUARD IS REFUSED BY NAME, whatever it says and wherever the edited guard is then put: a guard has no field of an
# aspect, so a right class written on it is lost as surely as a misspelt one (lib/edited-copy.nix). Who uses the aspect is
# refused, also where the guard doesn't hold; another desk, the graph and the fields that ask every receiver are served. An
# edit that says nothing is none. What the refusals say: ci/tests-error-edits.nix. Programs: ci/fixtures/what-an-edit-says.nix.
args:
let
  f = import ../fixtures/what-an-edit-says.nix args;
  inherit (builtins) attrNames listToAttrs mapAttrs;
  each =
    names: g:
    listToAttrs (
      map (name: {
        inherit name;
        value = g name;
      }) names
    );
  read =
    gate: source: place: edit:
    f.tree {
      inherit gate;
      a = f.sources.${source};
      b = (f.places // f.lonePlaces).${place} edit;
      ${if place == "below-a-copy" then "member" else null} = "b/kid";
      c = a: edit a.a;
    };
  # the places that take this source, all with no edit
  placesOf =
    source:
    attrNames f.places ++ (if source == "lone" || source == "off" then attrNames f.lonePlaces else [ ]);
  asked =
    edits: g:
    mapAttrs (
      gate: _:
      each (attrNames f.sources) (source: each (placesOf source) (place: g gate source place edits))
    ) f.gates;
  all =
    edits: g:
    asked edits (
      gate: source: place:
      mapAttrs (_: edit: g (read gate source place edit))
    );
  whole =
    value: mapAttrs (gate: _: each (attrNames f.sources) (s: each (placesOf s) (_: value))) f.gates;
  # a guard with a name is a reference in a list, which is asked by who visits that
  answer =
    place: t:
    if place == "named-in-a-list" then
      f.caught (builtins.seq (builtins.deepSeq t.sites true) "visited")
    else
      f.caught t.said;
in
{
  flake.tests.edited-guards = {
    test-every-edit-is-refused-everywhere = {
      expr = asked f.edits (
        gate: source: place: edits:
        # what is not refused, by name: nothing
        builtins.filter (e: answer place (read gate source place edits.${e}) != "refused") (attrNames edits)
      );
      expected = whole [ ];
    };
    # each answers as without the edit, and says something where the guard holds
    test-an-edit-that-says-nothing-is-none = {
      expr = asked f.quiet (
        gate: source: place: edits:
        builtins.filter (
          e:
          # a reference names a guard by all its fields, so there an empty one is an edit
          place != "named-in-a-list"
          &&
            answer place (read gate source place edits.${e}) != answer place (read gate source place edits.none)
        ) (attrNames edits)
      );
      expected = whole [ ];
    };
    test-control-the-guards-deliver = {
      expr = each (attrNames f.sources) (s: (read "open" s "beside-a-set" f.quiet.none).said);
      expected = {
        lone = [
          "G"
          "q"
        ];
        off = [ "q" ];
        beside-a-set = [
          "G"
          "p"
          "q"
        ];
        two = [
          "G"
          "H"
          "q"
        ];
      };
    };
    # nobody else is refused, and the names of the five fields are as without the edit
    test-only-who-uses-it-is-refused = {
      expr = all (removeAttrs f.edits [ "throws" ]) (t: {
        other = t.other != "refused";
        graph = t.graph != "refused";
        fleet = t.fleet != "refused";
      });
      expected = asked (removeAttrs f.edits [ "throws" ]) (
        _: _: place: edits:
        mapAttrs (_: _: {
          other = true;
          graph = true;
          # a named guard in a list is a reference, which who leads where has to resolve
          fleet = place != "named-in-a-list";
        }) edits
      );
    };
    # A guard's condition or body written over, in another guard: its checked words would stand.
    test-words-written-over-in-another-guard = {
      expr = mapAttrs (_: edit: f.caught (read "open" "lone" "body-of-a-guard" edit).said) {
        condition = a: a // { condition = (f.on { }).condition; };
        other-condition =
          a: a // { condition = (args.aspects.guard (args.aspects.pred.has "pen") { }).condition; };
        body = a: a // { body = f.m "E"; };
      };
      expected = {
        # the same condition is no edit
        condition = [ "G" ];
        other-condition = "refused";
        body = "refused";
      };
    };
    # A context function that hands an edited guard back. One that hands on a guard among other definitions is another question.
    test-what-a-context-function-returns = {
      expr = mapAttrs (
        gate: _:
        mapAttrs (
          _: edit:
          (f.caught
            (f.tree {
              inherit gate;
              a = f.sources.lone;
              returned = edit;
            }).said
          )
        ) (f.edits // f.quiet)
      ) f.gates;
      expected = mapAttrs (
        _: _: mapAttrs (_: _: "refused") f.edits // mapAttrs (_: _: [ "G" ]) f.quiet
      ) f.gates;
    };
    # An edited guard that nobody uses is not asked what it was (ci/tests/guard-copy.nix holds the same of its old place).
    test-an-edit-that-nobody-uses-stays-unread = {
      expr =
        (f.tree {
          a = f.sources.lone;
          b = _: [ (f.m "r") ];
          c = a: a.a // { X = throw "unread"; };
        }).said;
      expected = [ "r" ];
    };
    # What the refusals name instead, run in its place.
    test-what-the-refusals-name-arrives = {
      expr =
        mapAttrs
          (
            _: b:
            (f.tree {
              inherit b;
              a = f.sources.lone;
            }).said
          )
          {
            beside-it = a: [
              a.a
              { U.marks = [ "E" ]; }
            ];
            a-guard-of-its-own = a: [
              (f.on a.a)
              (f.on { U.marks = [ "E" ]; })
            ];
          };
      expected = {
        beside-it = [
          "E"
          "G"
        ];
        a-guard-of-its-own = [
          "E"
          "G"
        ];
      };
    };
  };
}
