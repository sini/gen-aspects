{
  aspects,
  genIdentity,
  genAlgebra,
  mkSchemaEval,
  genMerge,
  ...
}@args:
let
  f = import ../fixtures/reader-fields.nix args;
  inherit (f)
    run
    user
    ambiguous
    absent
    inline
    list
    deep
    priority
    guarded
    select
    optional
    ;
  cell = expr: expected: { inherit expr expected; };
  refused = x: !(builtins.tryEval (builtins.deepSeq x true)).success;
  first = run { roots.ann = [ "g" ]; };
  route =
    name:
    run {
      roots = {
        ann = [ "g" ];
        bob = [ name ];
      };
    };
  held = run {
    roots = f.pair // {
      cyd = [ "g" ];
    };
  };
  common = run {
    body.sub = { env, ... }: {
      description = env.name;
      bad = env.poison;
    };
    supplies.h = "silk";
  };
  keep = wrap: (priority wrap).e.sub.description;
in
{
  flake.tests.reader-fields = {
    test-deep-carrier-force =
      cell
        (run {
          body.sub = { host, ... }: { deep = user; };
          second.sub.deep = genMerge.mkForce (f.text "win");
        }).e.sub.deep.description
        "win";
    test-deep-carrier-absent =
      cell
        (run {
          roots.ann = [ "g" ];
          body.sub = { host, ... }: { deep = { env, ... }: f.text env.name; };
          second.sub.deep = genMerge.mkForce (f.text "win");
        }).e.sub.deep.description
        "win";
    test-deep-carrier-list =
      cell
        (builtins.elemAt
          (run {
            body.sub = { host, ... }: {
              includes = [
                user
                (f.text "second")
              ];
            };
            second.sub.description = "b";
          }).e.sub.includes
          1
        ).description
        "second";
    test-three-deep-carrier =
      cell
        (run {
          body.sub = { host, ... }: { deep = { host, ... }: { sub = user; }; };
          second.sub.deep.sub = genMerge.mkForce (f.text "win");
        }).e.sub.deep.sub.description
        "win";
    test-captured-without-reader =
      let
        r =
          (run {
            open = true;
            body.includes = [
              ({ env, ... }: f.text "env")
              ({ user, ... }: { sub = f.user; })
            ];
          }).rel;
        parts = builtins.filter (v: v.entry ? sub) (builtins.attrValues r.vertices);
      in
      cell (builtins.sort builtins.lessThan (map (v: v.entry.sub.description) parts)) [
        "ann"
        "bob"
      ];
    test-returned-list-children =
      let
        check =
          lift: wrap:
          let
            contents.includes = [
              (wrap ({ host, ... }: { deep = user; }))
              (f.text "second")
            ];
            e =
              (run {
                body.sub = if lift then ({ host, ... }: contents) else contents;
                second.sub.description = "other";
              }).e;
          in
          [
            (builtins.tryEval (builtins.head e.sub.includes).deep).success
            (builtins.elemAt e.sub.includes 1).description
          ];
      in
      cell
        (map
          (
            lift:
            map (check lift) [
              (x: x)
              (genMerge.mkIf true)
            ]
          )
          [
            false
            true
          ]
        )
        (
          builtins.genList (_: [
            [
              false
              "second"
            ]
            [
              false
              "second"
            ]
          ]) 2
        );
    test-outer-capture-without-reader =
      let
        read =
          sub:
          let
            rel =
              (run {
                open = true;
                body.includes = [
                  ({ env, ... }: f.text env.name)
                  ({ user, ... }: { inherit sub; })
                ];
              }).rel;
          in
          map (v: v.entry.sub) (builtins.filter (v: v.entry ? sub) (builtins.attrValues rel.vertices));
        both = read ({ host, user, ... }: f.text (host + "-" + user.tag));
        free = read ({ env, ... }: f.text env.name);
      in
      cell
        [
          (builtins.sort builtins.lessThan (map (x: x.description) both))
          (map refused free)
        ]
        [
          [
            "h-ann"
            "h-bob"
          ]
          [
            true
            true
          ]
        ];
    test-supply-every-reader =
      let
        rel = (
          run {
            body.sub = { env, ... }: f.text env.name;
            supplies = {
              ann = "linen";
              bob = "linen";
            };
          }
        );
      in
      cell
        (map (n: (rel.vertex n).entry.sub.description) [
          "ann"
          "bob"
        ])
        [
          "linen"
          "linen"
        ];
    test-closed-body-stays-cold =
      let
        entry =
          (run {
            body.sub = { host, ... }: throw "captured body forced";
          }).e;
      in
      cell
        [ entry.description (builtins.attrNames entry) (aspects.hasClassContent entry.classOne) ]
        [
          "outer"
          [
            "classOne"
            "description"
            "sub"
          ]
          true
        ];
    test-reader-set =
      cell
        [
          (select first)
          (select (route "spare"))
          (select (route "vacant"))
          (refused (select (route "static")))
          (refused (select (route "via")))
          (refused (select (route "route")))
          (refused (
            select (run {
              roots.h = [ "via" ];
            })
          ))
        ]
        [
          "ann"
          "ann"
          "ann"
          true
          true
          true
          true
        ];
    test-separate-reader-aspect =
      let
        r =
          (run {
            extra.local = { user, ... }: { sub = f.text user.tag; };
            roots = {
              ann = [ "local" ];
              bob = [ "local" ];
            };
          }).rel;
        at = n: r.vertices.${builtins.head r.reaches.${n}.local}.entry.sub.description;
      in
      cell
        (map at [
          "ann"
          "bob"
        ])
        [
          "ann"
          "bob"
        ];
    test-independent-hosts =
      cell
        [
          (held.at "ann" == held.at "bob")
          (held.at "ann" == first.at "ann")
          (refused (held.vertex "ann").entry.sub)
          (held.vertex "cyd").entry.sub.description
        ]
        [ true true true "cyd" ];
    test-optional =
      cell
        [
          (optional { })
          (optional { h = "cotton"; })
          (refused (optional {
            ann = "linen";
          }))
          (refused (optional {
            ann = "linen";
            bob = "silk";
          }))
          (select common)
          (refused common.e.sub.bad)
        ]
        [ "default" "cotton" true true "silk" true ];
    test-demand =
      cell
        [
          guarded.e.description
          (builtins.attrNames guarded.e)
          (builtins.length (builtins.attrNames guarded.v.scope))
          (refused guarded.e.sub)
          (refused absent.e.sub)
          (refused (builtins.head inline.e.includes).sub)
          deep.e.sub.description
          (refused deep.e.sub.deep)
        ]
        [
          "outer"
          [
            "classOne"
            "description"
            "sub"
          ]
          1
          true
          true
          true
          "h"
          true
        ];
    test-local-list =
      cell
        [
          (builtins.length list.e.sub.includes)
          (refused (builtins.head list.e.sub.includes))
          (builtins.elemAt list.e.sub.includes 1).description
          (builtins.attrNames list.rel.nestedAt.ann.${list.at "ann"})
        ]
        [
          2
          true
          "kept"
          [ ]
        ];
    test-priority =
      cell
        [
          (keep (x: x))
          (keep (genMerge.mkIf true))
          (keep (x: genMerge.mkMerge [ x ]))
          (keep (genMerge.mkOverride 200))
        ]
        [ "winner" "winner" "winner" "winner" ];
    test-inline-carrier =
      let
        v =
          (run {
            body.includes = [ { sub = user; } ];
            second = { };
          }).e;
      in
      cell (builtins.tryEval (builtins.head v.includes).sub).success false;
    test-captured-deep =
      let
        body.sub = { host, ... }: {
          description = host;
          deep = { env, ... }: { description = host + "-" + env.name; };
        };
      in
      cell
        (run {
          inherit body;
          supplies.h = "silk";
        }).e.sub.deep.description
        "h-silk";
    test-per-reader-alternative =
      let
        r = (run { body.includes = [ user ]; }).rel;
        at =
          n:
          let
            parent = builtins.head r.reaches.${n}.g;
          in
          r.vertices.${builtins.head r.nestedAt.${n}.${parent}.g}.entry.description;
      in
      cell
        (map at [
          "ann"
          "bob"
        ])
        [
          "ann"
          "bob"
        ];
    test-content-key = cell (refused (run { body.content = user; }).e.content) true;
  };
}
