{ aspects, mkSchemaEval, ... }:
let
  inherit (import ../fixtures/edited-copies.nix { inherit aspects mkSchemaEval; }) run;
  pos = holder: pos: { inherit holder pos; };
  supplied = holder: {
    leaf = pos "role" [ 0 ];
    role = pos holder [ 0 ];
  };
  row = fired: supplied: { inherit fired supplied; };
  alone = args: (run args).main;
in
{
  flake.tests.edited-copies = {
    test-public-reference-sites-stay-inert-on-a-cycle = {
      expr =
        let
          values =
            (mkSchemaEval {
              modules = [
                ({ config, ... }: {
                  aspects.role.includes = [ config.aspects.role ];
                  aspects.box.includes = [ config.aspects.role ];
                })
              ];
            }).config.aspects;
          site = facts: builtins.head (facts { } values).includeSitesOf.box;
        in
        map (facts: builtins.deepSeq (site facts) (site facts)) [
          aspects.graphFacts
          aspects.projectionFacts
        ];
      expected = [
        {
          kind = "local";
          target = "role";
        }
        {
          kind = "local";
          target = "role";
        }
      ];
    };
    test-written-role-wins-before-any-firing = {
      expr = map (members: alone { inherit members; }) [
        [
          "role"
          "wrap"
        ]
        [
          "wrap"
          "role"
        ]
      ];
      expected = [
        (row [ "wrap" ] { })
        (row [ "wrap" ] { })
      ];
    };
    test-leaf-member-wins-before-a-fired-copy = {
      expr = alone {
        members = [
          "leaf"
          "wrapLeaf"
        ];
      };
      expected = row [ "wrapLeaf" ] { };
    };
    test-fired-copy-holds-only-for-its-own-receiver = {
      expr = run {
        members = [ "wrap" ];
        withPeer = true;
      };
      expected = {
        main = row [ "extra" "wrap" ] (supplied "wrap");
        peer = row [ ] { };
      };
    };
    test-first-body-in-one-round-wins = {
      expr = map (members: alone { inherit members; }) [
        [
          "wrap"
          "other"
        ]
        [
          "other"
          "wrap"
        ]
      ];
      expected = [
        (row [ "extra" "other" "wrap" ] (supplied "wrap"))
        (row [ "other" "wrap" ] { role = pos "other" [ 0 ]; })
      ];
    };
    test-later-round-keeps-first-round-winner = {
      expr = alone {
        members = [
          "late"
          "wrap"
        ];
      };
      expected = row [ "extra" "late" "other" "wrap" ] (supplied "wrap");
    };
    test-direct-and-static-exits-share-round-preorder = {
      expr = map (member: alone { members = [ member ]; }) [
        "directFirst"
        "exitFirst"
      ];
      expected = [
        (row [ "directFirst" "other" "wrap" ] { role = pos "other" [ 0 ]; })
        (row [ "exitFirst" "extra" "other" "wrap" ] (supplied "wrap"))
      ];
    };
    test-supplied-positions-carry-only-inert-child-sites = {
      expr =
        let
          selected =
            (alone {
              members = [ "wrap" ];
              includeSites = true;
            }).supplied;
        in
        builtins.deepSeq selected selected;
      expected = {
        role = pos "wrap" [ 0 ] // {
          sites = [
            {
              kind = "local";
              target = "leaf";
            }
          ];
        };
        leaf = pos "role" [ 0 ] // {
          sites = [
            {
              kind = "local";
              target = "extra";
            }
          ];
        };
      };
    };
    test-supplied-position-through-fired-inline-content = {
      expr = alone { members = [ "nested" ]; };
      expected = row [ "nested" ] {
        role = pos "nested" [
          0
          0
        ];
      };
    };
    test-written-preorder-keeps-first-body = {
      expr = map (members: alone { inherit members; }) [
        [
          "left"
          "role"
        ]
        [
          "role"
          "left"
        ]
      ];
      expected = [
        (row [ ] { role = pos "left" [ 0 ]; })
        (row [ ] { })
      ];
    };
    test-a-copy-that-a-cut-stops-is-not-compared = {
      expr =
        map
          (
            change:
            alone {
              members = [ "stops" ];
              inherit change;
              cut = true;
            }
          )
          [
            "visible"
            "cuts"
            "poison"
          ];
      expected = builtins.genList (_: row [ ] { }) 3;
    };
    test-a-copy-that-its-scope-cuts-is-not-compared = {
      expr =
        map
          (
            change:
            alone {
              members = [ "box" ];
              inherit change;
              cuts.main = [ "role" ];
            }
          )
          [
            "visible"
            "poison"
          ];
      expected = [
        (row [ ] { })
        (row [ ] { })
      ];
    };
    # Where something is cut the first followed include of an aspect says whose body it has, as anywhere else.
    test-a-class-edit-where-something-is-cut-is-the-body = {
      expr = [
        (alone {
          members = [ "box" ];
          change = "class";
          cut = true;
        })
        (alone {
          members = [ "box" ];
          change = "class";
          cuts.main = [ "extra" ];
        })
        (run {
          members = [ "box" ];
          change = "class";
          cuts.peer = [ "role" ];
          withPeer = true;
        })
        (alone {
          members = [
            "left"
            "role"
          ];
          cuts.main = [ "extra" ];
        })
        (alone {
          members = [
            "role"
            "left"
          ];
          cuts.main = [ "extra" ];
        })
        (alone {
          members = [
            "wrap"
            "other"
          ];
          change = "class";
          cuts.main = [ "leaf" ];
        })
        (alone {
          members = [
            "other"
            "wrap"
          ];
          change = "class";
          cuts.main = [ "leaf" ];
        })
        (alone {
          members = [ "stops" ];
          change = "class";
          cut = true;
        })
      ];
      expected =
        let
          of = holder: { role = pos holder [ 0 ]; };
        in
        [
          (row [ ] (of "box"))
          (row [ ] (of "box"))
          {
            main = row [ ] (of "box");
            peer = row [ ] { };
          }
          (row [ ] (of "left"))
          (row [ ] { })
          (row [ "other" "wrap" ] (of "wrap"))
          (row [ "other" "wrap" ] (of "other"))
          (row [ ] { })
        ];
    };
  };
}
