# A guard carrier's survivors fold by the position's DECLARED law (lib/guard.nix `contentLaw`; ADR-0039,
# Artemis 01MAGVJFBS): a class key by its declared type, `includes` by its `listOf`, any other declared
# key by `anything`, an undeclared key (a nested aspect position) by the same law one level down.
#
# ★ THE REFERENCE IS T4, RUN IN THE CELL: the same modules with no guard, through the aspect type. Each
# cell holds both sides, `carrier` and `t4`, read with one selector.
#
# GATING: a declared channel's payload is not an aspect position, whatever key names it holds (RED: the
# `builtins.elem k declared` arm removed from `contentLaw`, the payload's `classOne` folded as class
# content); depth-0 class keys reach their declared type in T4's order and with T4's files (RED: the
# `reverseList` on a class key's definitions removed).
#
# Nested class keys and `includes` take T4's order at every level (RED: the definitions turned only at a
# top-level class key), each plain definition keeping its place and the priorities written in it (RED: the
# plain definitions' `includes` joined into one list before the guards fire; one `mkMerge` branch told from
# another by nothing).
#
# KNOWN GAP, pinned as it stands so that a repair reds the cell and moves it to the gating set: a throwing
# sibling forced when a class key is read. One more is recorded beside the law in lib/guard.nix and not
# pinned here: typed channel/facet list order.
{
  lib,
  aspects,
  mkSchemaEval,
  ...
}:
let
  keySemantics.chan.category = "channel";
  gv = aspects.mkGuardVocab { };
  mod = i: body: {
    _file = "m${toString i}.nix";
    config.aspects.dup = body;
  };
  t4Of =
    bodies:
    (mkSchemaEval {
      inherit keySemantics;
      modules = lib.imap0 mod bodies;
    }).config.aspects.dup;
  carrierOf =
    bodies:
    gv.applyGuard { thimble.name = "cortex"; } (
      (mkSchemaEval {
        inherit keySemantics;
        modules = lib.imap0 (i: b: mod i (gv.vocab.always b)) bodies;
      }).config.aspects.dup
    );
  try =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "THROWS";
  cell = sel: bodies: {
    carrier = try (sel (carrierOf bodies));
    t4 = try (sel (t4Of bodies));
  };
  # a class value read by a class that declares `x` a list of ints
  classX =
    m:
    lib.evalModules {
      modules = [
        { options.x = lib.mkOption { type = lib.types.listOf lib.types.int; }; }
      ]
      ++ lib.optional (m != null) m;
    };
  xOf = at: a: (classX (lib.attrByPath at null a)).config.x;
  filesOf = at: a: (classX (lib.attrByPath at null a)).options.x.files;
  names = map (e: e.name);
  threeX = [
    { classOne.x = [ 1 ]; }
    { classOne.x = [ 2 ]; }
    { classOne.x = [ 3 ]; }
  ];
  nestX = [
    { sub.classTwo.x = [ 1 ]; }
    { sub.classTwo.x = [ 2 ]; }
  ];
in
{
  flake.tests.guard-carrier-declared-law = {
    # A declared raw channel whose payload holds a key named like a class key, beside a class fragment:
    # the payload is carried as written, as T4 carries it.
    test-a-declared-channel-payload-is-not-an-aspect-position = {
      expr = cell (a: a.chan) [
        { chan.classOne.a = 1; }
        { classOne.x = [ 1 ]; }
      ];
      expected = {
        carrier.classOne.a = 1;
        t4.classOne.a = 1;
      };
    };
    # depth-0 class keys: the class's declared list folds in T4's order, each definition with its own file
    test-depth-0-class-order-and-files-are-t4s = {
      expr = {
        order = cell (xOf [ "classOne" ]) threeX;
        files = cell (filesOf [ "classOne" ]) threeX;
      };
      expected = {
        order = {
          carrier = [
            3
            2
            1
          ];
          t4 = [
            3
            2
            1
          ];
        };
        files = {
          carrier = [
            "m2.nix, via option dup.classOne"
            "m1.nix, via option dup.classOne"
            "m0.nix, via option dup.classOne"
          ];
          t4 = [
            "m2.nix, via option dup.classOne"
            "m1.nix, via option dup.classOne"
            "m0.nix, via option dup.classOne"
          ];
        };
      };
    };
    # a class key at a nested position: T4's order, and each definition's own file
    test-nested-class-order-is-t4s = {
      expr = {
        order = cell (xOf [
          "sub"
          "classTwo"
        ]) nestX;
        files = cell (filesOf [
          "sub"
          "classTwo"
        ]) nestX;
      };
      expected = {
        order = {
          carrier = [
            1
            2
          ];
          t4 = [
            1
            2
          ];
        };
        files = {
          carrier = [
            "m0.nix, via option dup.sub.classTwo"
            "m1.nix, via option dup.sub.classTwo"
          ];
          t4 = [
            "m0.nix, via option dup.sub.classTwo"
            "m1.nix, via option dup.sub.classTwo"
          ];
        };
      };
    };
    # A plain definition between, before or after guarded ones, with the priorities it was written with. Each
    # row's answer is written once and both sides must give it.
    test-a-mix-takes-t4s-order-and-priorities =
      let
        inc = l: { includes = map (name: { inherit name; }) l; };
        els = map (name: {
          inherit name;
        });
        gd = gv.vocab.always;
        fire =
          defs:
          let
            v =
              (mkSchemaEval {
                inherit keySemantics;
                modules = lib.imap0 mod defs;
              }).config.aspects.dup;
          in
          if v.__guard or false then gv.applyGuard { } v else v;
        row = sel: want: f: {
          inherit want;
          got = {
            mix = try (sel (fire (f gd)));
            t4 = try (sel (fire (f (x: x))));
          };
        };
        top = a: names a.includes;
        sub = a: names a.sub.includes;
        rows = {
          plainBetween = row top [ "a" "b" "c" ] (w: [
            (w (inc [ "a" ]))
            (inc [ "b" ])
            (w (inc [ "c" ]))
          ]);
          guardBetween = row top [ "a" "b" "c" ] (w: [
            (inc [ "a" ])
            (w (inc [ "b" ]))
            (inc [ "c" ])
          ]);
          before = row top [ "b" "a" "c" ] (w: [
            (w (inc [ "a" ]))
            { includes = lib.mkBefore (els [ "b" ]); }
            (w (inc [ "c" ]))
          ]);
          mergeBranches = row top [ "a" "b" "c" "z" ] (w: [
            (w (inc [ "a" ]))
            {
              includes = lib.mkMerge [
                (lib.mkAfter (els [ "z" ]))
                (els [ "b" ])
              ];
            }
            (w (inc [ "c" ]))
          ]);
          nested = row sub [ "c" "b" "a" ] (w: [
            { sub = inc [ "a" ]; }
            (w { sub = inc [ "b" ]; })
            { sub = inc [ "c" ]; }
          ]);
          nestedMergeBranches = row sub [ "b" "a" "g" ] (w: [
            (w { sub = inc [ "g" ]; })
            {
              sub = lib.mkMerge [
                (inc [ "a" ])
                (inc [ "b" ])
              ];
            }
          ]);
        };
      in
      {
        expr = lib.mapAttrs (_: r: r.got) rows;
        expected = lib.mapAttrs (_: r: {
          mix = r.want;
          t4 = r.want;
        }) rows;
      };
    # `carrierPositions`, the reader gen-rules calls: plain data, nothing else of the carrier in it. An element
    # the plain definitions exclude is absent; one only the fired content outranks is present; asking for the
    # record reads no condition.
    test-carrier-positions-are-plain-data =
      let
        els = map (name: {
          inherit name;
        });
        ev =
          defs:
          (mkSchemaEval {
            inherit keySemantics;
            modules = lib.imap0 mod defs;
          }).config.aspects.dup;
        g = gv.vocab.always;
        plain = p: {
          includes = names p.includes;
          nested = lib.mapAttrs (_: plain) p.nested;
        };
        pos = defs: try (plain (aspects.carrierPositions (ev defs)));
        held = ev [
          (g { classOne.x = [ 1 ]; })
          { includes = lib.mkIf (throw "condition") (els [ "a" ]); }
        ];
      in
      {
        expr = {
          resolved = pos [
            (g { includes = lib.mkForce (els [ "fired" ]); })
            { includes = lib.mkIf false (els [ "off" ]); }
            {
              includes = lib.mkBefore (els [ "a" ]);
              sub = lib.mkForce { includes = els [ "b" ]; };
              classOne.x = [ 1 ];
              chan = 1;
            }
            { sub.includes = els [ "outranked" ]; }
          ];
          record = builtins.attrNames (aspects.carrierPositions held);
          conditionRead = try (names (aspects.carrierPositions held).includes);
          noPosition = pos [
            (g { classOne.x = [ 1 ]; })
            { classOne.x = [ 2 ]; }
          ];
          plainAspect = aspects.carrierPositions (ev [ { includes = els [ "a" ]; } ]);
          oneGuard = aspects.carrierPositions (ev [ (g { }) ]);
          notAnAspect = aspects.carrierPositions "a";
        };
        expected = {
          resolved = {
            includes = [ "a" ];
            nested.sub = {
              includes = [ "b" ];
              nested = { };
            };
          };
          record = [
            "includes"
            "nested"
            "returned"
          ];
          conditionRead = "THROWS";
          noPosition = {
            includes = [ ];
            nested = { };
          };
          plainAspect = null;
          oneGuard = null;
          notAnAspect = null;
        };
      };
    # `includes` from two guarded definitions concatenate in T4's order
    test-includes-order-across-fragments-is-t4s = {
      expr = cell (a: names a.includes) [
        { includes = [ { name = "a"; } ]; }
        { includes = [ { name = "b"; } ]; }
      ];
      expected = {
        carrier = [
          "a"
          "b"
        ];
        t4 = [
          "a"
          "b"
        ];
      };
    };
    # KNOWN GAP: reading a class key forces a sibling that throws at WHNF, at a class key or a nested
    # position alike, where T4 serves the read key.
    test-known-gap-a-throwing-sibling-is-forced = {
      expr = {
        classSibling = cell (xOf [ "classOne" ]) [
          {
            classOne.x = [ 1 ];
            classTwo = throw "sibling";
          }
          { classOne.x = [ 2 ]; }
        ];
        nestedSibling = cell (xOf [ "classOne" ]) [
          {
            classOne.x = [ 1 ];
            sub = throw "sibling";
          }
          { classOne.x = [ 2 ]; }
        ];
      };
      expected = {
        classSibling = {
          carrier = "THROWS";
          t4 = [
            2
            1
          ];
        };
        nestedSibling = {
          carrier = "THROWS";
          t4 = [
            2
            1
          ];
        };
      };
    };
  };
}
