{
  aspects,
  genMerge,
  lib,
  ...
}:
let
  args = { inherit aspects genMerge; };
  inherit (import ../guard-origins.nix args)
    source
    facts
    guard
    read
    site
    ;
  on = source [ "one" ] "igloo" "ONE";
  off = source [ "two" ] "iceberg" (throw "asleep");
  other = source [ "two" ] "igloo" "TWO";
  p = source [ ] "iceberg" (throw "unread");
  q = source [ ] "igloo" "Q";
  check =
    left: right:
    let
      tree = {
        p = left;
        q = right;
      };
      f = facts tree;
      valid =
        k:
        let
          id = site f k;
        in
        f.nodeData ? ${id} && f.parentOf.${id} == k && f.placedGuards ? ${id};
    in
    if valid "p" && valid "q" && site f "q" == site (facts { q = right; }) "q" then
      read tree [ "q" ]
    else
      [ "wrong parent or target" ];
  refused =
    l: r:
    let
      f = facts {
        p = l;
        q = r;
      };
    in
    !(builtins.tryEval f.parentOf.${site f "q"}).success;
in
{
  flake.tests.guard-origins = {
    test-foreign-option-mount =
      let
        mount =
          providerPrefix:
          (lib.evalModules {
            modules = [
              {
                options.aspects =
                  (aspects.mkAspectSchema {
                    keySemantics.nixos.category = "class";
                    nodeKinds = [ "host" ];
                  }).mkAspectOption
                    { inherit providerPrefix; };
              }
              { aspects.w.includes = [ (guard "igloo" "foreign") ]; }
            ];
          }).config.aspects.w;
      in
      {
        expr = check (mount [ "a/b" ]) (mount [
          "a"
          "b"
        ]);
        expected = [ "foreign" ];
      };
    test-local-address-and-tag =
      let
        at = prefix: (builtins.head (source prefix "igloo" "Y").includes).meta.loc;
        address = [
          "a:1"
          "aspects"
          "w"
          "includes"
          0
        ];
      in
      {
        expr = map at [
          [ ]
          [ "north" ]
        ];
        expected = [
          [
            "w"
            "includes"
            (builtins.toJSON address)
          ]
          [
            "w"
            "includes"
            (builtins.toJSON [
              [ "north" ]
              address
            ])
          ]
        ];
      };
    test-foreign-and-unaddressed-positions-are-not-labelled =
      let
        original = source [ ] "igloo" "Y";
        elem = builtins.head original.includes;
        copy =
          segment:
          original
          // {
            includes = [
              (
                elem
                // {
                  meta = elem.meta // {
                    loc = [
                      "w"
                      "includes"
                      segment
                    ];
                  };
                }
              )
            ];
          };
        inspect =
          segment:
          let
            w = copy segment;
            f = facts { inherit w; };
            id = site f "w";
          in
          f.nodeData ? ${id} && f.parentOf.${id} == "w" && refused w w;
      in
      {
        expr = map inspect [
          "[d0]"
          (builtins.toJSON [
            { open = [ "foreign" ]; }
            "includes"
            0
          ])
        ];
        expected = [
          true
          true
        ];
      };
    test-sleeping-guard-has-a-target =
      let
        tree = {
          p = off;
        };
        f = facts tree;
        id = site f "p";
      in
      {
        expr =
          assert f.nodeData ? ${id} && f.placedGuards ? ${id} && f.parentOf.${id} == "p";
          read tree [ "p" ];
        expected = [ ];
      };
    test-documented-imports = {
      expr = import ../guard-example.nix args;
      expected = {
        separate = [ "warm" ];
        together = [ "once" ];
      };
    };
    test-both-orders = {
      expr = [
        (check off on)
        (check on off)
        (check on other)
        (check other on)
      ];
      expected = [
        [ "ONE" ]
        [ ]
        [ "TWO" ]
        [ "ONE" ]
      ];
    };
    test-refusal-before-firing = {
      expr = [
        (refused p q)
        (refused q p)
        (refused q (source [ ] "igloo" "different"))
      ];
      expected = [
        true
        true
        true
      ];
    };
    test-labelled-alias = {
      expr =
        read
          {
            p = on;
            q = on;
          }
          [
            "p"
            "q"
          ];
      expected = [ "ONE" ];
    };
    test-unrelated = {
      expr = read {
        inherit p q;
        healthy = on;
      } [ "healthy" ];
      expected = [ "ONE" ];
    };
    test-distinct-sites =
      let
        tree.w.includes = [
          (guard "iceberg" (throw "asleep"))
          (guard "igloo" "ON")
        ];
        f = facts tree;
        ids = map (s: s.target) f.includeSitesOf.w;
      in
      {
        expr =
          assert builtins.all (id: f.parentOf.${id} == "w" && f.nodeData ? ${id}) ids;
          assert builtins.head ids != builtins.elemAt ids 1;
          read tree [ "w" ];
        expected = [ "ON" ];
      };
  };
}
