# A channel, facet or aspect-module option whose every definition is switched off (`mkIf false`, `mkMerge [ ]`), beside a
# guard. The reference is run in the cell (`plain`): the same definitions with the guard's body written plainly, through
# the aspect type; `expected` states the value too, as nixpkgs' evalModules gives it for these options.
# RED (the `switchedOff` arm of lib/guard.nix `contentLaw` removed): every `guarded` in the first five cells refuses, "no
# definitions after priority resolution". RED (the arm answering the option's `default` as written): `applied`, `module`.
{
  aspects,
  mkSchemaEval,
  genMerge,
  ...
}:
let
  inherit (genMerge)
    mkIf
    mkMerge
    mkOption
    types
    ;
  list = types.listOf types.str;
  channel = option: {
    category = "channel";
    option = mkOption option;
  };
  cnf = {
    keySemantics = {
      bare.category = "channel";
      hold.category = "channel";
      dflt = channel {
        type = list;
        default = [ "d" ];
      };
      none = channel { type = list; };
      required = channel { type = types.str; };
      applied = channel {
        type = list;
        default = [ "d" ];
        apply = builtins.length;
      };
      module = channel {
        type = list;
        default = [ "d" ];
      };
      other = channel {
        type = list;
        default = [ ];
      };
      reads = channel {
        type = list;
        default = [ ];
      };
    };
    aspectModules = [
      (
        { name, config, ... }:
        {
          config.module = [ "m-${name}" ];
          config.reads = [ "r" ] ++ config.other;
        }
      )
    ];
  };
  keys = [
    "bare"
    "dflt"
    "none"
    "applied"
    "module"
    "reads"
    "description"
  ];
  gv = aspects.mkGuardVocab cnf;
  treeOf =
    cnf: ds:
    (mkSchemaEval (cnf // { modules = map (d: { config.aspects.main = d; }) ds; })).config.aspects.main;
  tree = treeOf cnf;
  fireWith =
    module: ds: fire (treeOf (cnf // { aspectModules = cnf.aspectModules ++ [ module ]; }) ds);
  fire = v: if v.__guard or false then gv.applyGuard { } v else v;
  try =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "THROWS";
  read =
    a:
    builtins.listToAttrs (
      map (name: {
        inherit name;
        value = try a.${name};
      }) keys
    );
  off =
    v:
    builtins.listToAttrs (
      map (name: {
        inherit name;
        value = v;
      }) keys
    );
  body.other = [ "g" ];
  # `bare` of the fired `main`, all of whose definitions are off, where `module` defines it from what it reads
  asked =
    module: ds: more:
    let
      cnf' = cnf // {
        aspectModules = cnf.aspectModules ++ [ module ];
      };
      a =
        (mkSchemaEval (
          cnf'
          // {
            modules =
              map (d: { config.aspects.main = d; }) (
                [ { bare = mkIf false 1; } ] ++ ds ++ [ (gv.vocab.always body) ]
              )
              ++ more;
          }
        )).config.aspects.main;
    in
    {
      seen = try (fire a).bare;
      fired = fire a;
    };
  # what the cells of a live key beside a switched-off definition are written with
  beside = rec {
    g = gv.vocab.always;
    fn = x: { config, ... }: x;
    no = mkIf false [ "x" ];
    v = [
      "l"
      "k"
    ];
    top = ds: try (fire (tree ds)).applied;
    sub = k: ds: try (fire (fire (tree ds)).sub).${k};
  };
  # the reader: an include's nested `sub`, or "nosub" where it finds none
  readsIncludes =
    f:
    { config, ... }:
    {
      config.bare = map f config.includes;
    };
  # `main.hold` written by `put` from another aspect, read by `f`: that aspect with a guard on its `sub`, and without
  heldAs =
    put: f:
    let
      seen =
        others: name:
        (asked ({ config, ... }: { config.bare = f config.hold; }) [ ] (
          others ++ [ ({ config, ... }: { config.aspects.main = put config.aspects.${name}; }) ]
        )).seen;
    in
    {
      guarded = seen three "three";
      plain = seen [ { config.aspects.four.sub.dflt = [ "a" ]; } ] "four";
    };
  heldWant = plain: {
    guarded = "THROWS";
    inherit plain;
  };
  # an aspect with a guard on its `sub`, evaluated on its own and placed in `main` by reference
  three = [
    { config.aspects.three.sub.dflt = [ "a" ]; }
    { config.aspects.three.sub = gv.vocab.always { dflt = [ "g" ]; }; }
  ];
  both = at: under: ds: {
    guarded = read (at (fire (tree (ds ++ [ (gv.vocab.always (under body)) ]))));
    plain = read (at (tree (ds ++ [ (under body) ])));
  };
  want = name: {
    bare = null;
    dflt = [ "d" ];
    none = [ ];
    applied = 1;
    module = [ "m-${name}" ];
    reads = [
      "r"
      "g"
    ];
    description = "Aspect ${name}";
  };
  equal = name: {
    guarded = want name;
    plain = want name;
  };
in
{
  flake.tests.channel-switched-off = {
    test-off-beside-a-guard = {
      expr = both (a: a) (x: x) [ (off (mkIf false [ "x" ])) ];
      expected = equal "main";
    };
    test-every-form-of-off = {
      expr = both (a: a) (x: x) [
        (off (mkMerge [ ]))
        (off (mkIf true (mkIf false [ "x" ])))
      ];
      expected = equal "main";
    };
    test-at-a-nested-aspect = {
      expr = both (a: a.sub) (sub: { inherit sub; }) [ { sub = off (mkIf false [ "x" ]); } ];
      expected = equal "sub";
    };
    test-off-inside-the-guard = {
      expr = read (
        fire (tree [
          (gv.vocab.always (off (mkIf false [ "x" ]) // body))
          { description = mkIf false "x"; }
        ])
      );
      expected = want "main";
    };
    test-a-throwing-sibling-is-not-read = {
      expr =
        try
          (fire (tree [
            {
              dflt = mkIf false [ ];
              applied = mkIf (throw "sibling condition") [ ];
            }
            (gv.vocab.always body)
          ])).dflt;
      expected = [ "d" ];
    };
    # Beside what an aspect module defines: the switched-off key reads its value through the option (`apply`), and a live
    # key read with it holds the module's part too. RED (every definition asked, not the author's alone): `applied` is
    # `[ "m" ]`, its `apply` not run.
    test-off-and-live-keys-an-aspect-module-defines = {
      expr =
        let
          a =
            fireWith
              {
                config.applied = [ "m" ];
              }
              [
                {
                  applied = mkIf false [ "x" ];
                  dflt = mkIf false [ "x" ];
                  module = [ "l" ];
                }
                (gv.vocab.always body)
              ];
        in
        {
          inherit (a) applied dflt module;
        };
      expected = {
        applied = 1;
        dflt = [ "d" ];
        module = [
          "m-main"
          "l"
        ];
      };
    };
    # A key only an aspect module writes, and switches off here. RED (the author's definitions asked where there are
    # none): refused.
    test-off-in-an-aspect-module-alone = {
      expr =
        try
          (fireWith { config.dflt = mkIf false [ "x" ]; } [
            { description = "p"; }
            (gv.vocab.always body)
          ]).dflt;
      expected = [ "d" ];
    };
    # At a nested aspect with a guard of its own, below another guard, the aspect module's definition answers. RED (no
    # fold where the reading is missing): refused.
    test-off-at-a-guarded-nested-aspect-a-module-defines = {
      expr =
        try
          (fire
            (fire (tree [
              { sub.module = mkIf false [ "x" ]; }
              { sub = gv.vocab.always body; }
              (gv.vocab.always { description = "g"; })
            ])).sub
          ).module;
      expected = [ "m-sub" ];
    };
    # An aspect module reads a switched-off key through its `config`: as the option gives it, `apply` run once, as a live
    # key's is. RED (`settledTag` left out): the `off` rows, "refused" or `apply` run twice.
    test-a-module-reads-a-switched-off-key-through-its-config = {
      expr =
        let
          grownCnf = cnf // {
            keySemantics = cnf.keySemantics // {
              grown = channel {
                type = list;
                default = [ "d" ];
                apply = xs: xs ++ [ "z" ];
              };
            };
            aspectModules = cnf.aspectModules ++ [
              (
                { name, config, ... }:
                {
                  config = mkIf (name == "main") { bare = { inherit (config) grown applied; }; };
                }
              )
            ];
          };
          rows = grown: applied: {
            carrier = [
              { inherit grown applied; }
              (gv.vocab.always body)
            ];
            lone = [ (gv.vocab.always { inherit grown applied; }) ];
            plain = [ { inherit grown applied; } ];
          };
          seen = ds: try (fire (treeOf grownCnf ds)).bare;
        in
        {
          off = builtins.mapAttrs (_: seen) (rows (mkIf false [ "x" ]) (mkIf false [ "x" ]));
          live = builtins.mapAttrs (_: seen) (rows [ "l" ] [ "l" ]);
        };
      expected =
        let
          all = v: {
            carrier = v;
            lone = v;
            plain = v;
          };
        in
        {
          off = all {
            grown = [
              "d"
              "z"
            ];
            applied = 1;
          };
          live = all {
            grown = [
              "l"
              "z"
            ];
            applied = 1;
          };
        };
    };
    # A lone guard: a key an aspect module defines, and keys none does; what stands in the body is handed on. RED (`offRead` leaving the body as fired): `dflt` is the raw `mkIf` record.
    test-off-in-a-lone-guard = {
      expr =
        let
          a = fire (tree [
            (gv.vocab.always {
              module = mkIf false [ "x" ];
              dflt = mkIf false [ "x" ];
              applied = mkMerge [ ];
              other = [ "g" ];
            })
          ]);
        in
        builtins.mapAttrs (_: try) {
          inherit (a)
            module
            dflt
            applied
            other
            ;
        };
      expected = {
        module = [ "m-main" ];
        dflt = [ "d" ];
        applied = 1;
        other = [ "g" ];
      };
    };
    # A guard further down is not decided where the outer one fires, and an unnamed include element has another address
    # there: a module that reads either keeps the refusal, by name, and never answers "nothing there". RED (`firedOnly`
    # answering its value): `below` is "nosub". RED (`addressModule` left out): `address` is a key no element has.
    test-what-the-reading-cannot-know-is-refused = {
      expr =
        let
          peek = module: ds: try (fireWith module (ds ++ [ (gv.vocab.always body) ])).bare;
        in
        {
          below = peek ({ config, ... }: { config.bare = config.sub.dflt or "nosub"; }) [
            { bare = mkIf false 1; }
            { sub = gv.vocab.always { dflt = [ "g" ]; }; }
          ];
          address = peek ({ config, ... }: { config.bare = map (x: x.key) config.includes; }) [
            {
              bare = mkIf false 1;
              includes = [ { description = "i"; } ];
            }
          ];
          count = peek ({ config, ... }: { config.bare = builtins.length config.includes; }) [
            {
              bare = mkIf false 1;
              includes = [ { description = "i"; } ];
            }
          ];
        };
      expected = {
        below = "THROWS";
        address = "THROWS";
        count = 1;
      };
    };
    # The same two refusals where the module reaches them another way, one cell each.
    # RED (`firedBelow` answering its value): [ "nosub" ]; "nosub".
    test-a-guard-inside-a-referenced-include-is-refused = {
      expr =
        (asked (readsIncludes (x: x.sub.dflt or "nosub")) [ ] (
          three ++ [ ({ config, ... }: { config.aspects.main.includes = [ config.aspects.three ]; }) ]
        )).seen;
      expected = "THROWS";
    };
    test-a-guard-inside-a-referenced-nested-aspect-is-refused = {
      expr =
        (asked ({ config, ... }: { config.bare = config.sub.sub.dflt or "nosub"; }) [ ] (
          three ++ [ ({ config, ... }: { config.aspects.main.sub = config.aspects.three; }) ]
        )).seen;
      expected = "THROWS";
    };
    # RED (`addressModule` without `aspect-chain`): a chain no element of the fired aspect holds.
    test-the-chain-below-an-unnamed-include-is-refused = {
      expr =
        (asked (readsIncludes (x: x.sub.meta.aspect-chain))
          [
            { includes = [ { sub.description = "s"; } ]; }
          ]
          [ ]
        ).seen;
      expected = "THROWS";
    };
    # RED (`addressModule` without `sighting`): a site no element of the fired aspect holds.
    test-the-inclusion-site-of-a-named-include-is-refused = {
      expr =
        (asked (readsIncludes (x: x.meta.sighting.site))
          [
            { includes = [ { name = "n"; } ]; }
          ]
          [ ]
        ).seen;
      expected = "THROWS";
    };
    # A guarded aspect held as a VALUE in a declared key, one cell for each way it is written. RED (`guardlessModule`
    # handing the module on): "nosub", or a list of it. The aspect without a guard, held the same way, is read.
    test-a-guarded-aspect-held-in-a-key-is-refused = {
      expr = heldAs (aspect: { hold = aspect; }) (held: held.sub.dflt or "nosub");
      expected = heldWant [ "a" ];
    };
    test-a-guarded-aspect-held-in-a-list-is-refused = {
      expr = heldAs (aspect: { hold = [ aspect ]; }) (map (x: x.sub.dflt or "nosub"));
      expected = heldWant [ [ "a" ] ];
    };
    test-a-guarded-aspect-held-in-an-attrset-is-refused = {
      expr = heldAs (aspect: { hold.x = aspect; }) (held: held.x.sub.dflt or "nosub");
      expected = heldWant [ "a" ];
    };
    test-a-guarded-aspect-held-by-a-module-function-is-refused = {
      expr = heldAs (aspect: { config, ... }: { hold = aspect; }) (held: held.sub.dflt or "nosub");
      expected = heldWant [ "a" ];
    };
    # The same aspect as the result of a held function. RED (`guardlessWith` handing a function on): "nosub". Known gap: a
    # function that names its formals is handed on, since a wrapper would hide them.
    test-a-guarded-aspect-a-held-function-returns-is-refused = {
      expr = heldAs (aspect: { hold = _: aspect; }) (held: (held null).sub.dflt or "nosub");
      expected = heldWant [ "a" ];
    };
    # The definitions of `includes`, read through `options`. RED (`includes` handed on as written): [ "nosub" ].
    test-a-guard-in-the-definitions-of-includes-is-refused = {
      expr =
        let
          reads =
            { options, ... }:
            {
              config.bare = map (x: x.sub.dflt or "nosub") (builtins.concatLists options.includes.definitions);
            };
          seen =
            others: name:
            (asked reads [ ] (
              others ++ [ ({ config, ... }: { config.aspects.main.includes = [ config.aspects.${name} ]; }) ]
            )).seen;
        in
        {
          guarded = seen three "three";
          plain = seen [ { config.aspects.four.sub.dflt = [ "a" ]; } ] "four";
        };
      expected = heldWant [ [ "a" ] ];
    };
    # what stands beside those is known, and read: a named element's key, whatever its name, and an unnamed one's own chain
    test-control-what-is-known-of-an-include-is-read = {
      expr =
        let
          key = asked (readsIncludes (x: x.key)) [ { includes = [ { name = "[x]"; } ]; } ] [ ];
          chain =
            asked (readsIncludes (x: x.meta.aspect-chain))
              [ { includes = [ { description = "i"; } ]; } ]
              [ ];
        in
        {
          key = key.seen == map (x: x.key) key.fired.includes;
          chain = chain.seen;
        };
      expected = {
        key = true;
        chain = [
          [
            "main"
            "includes"
          ]
        ];
      };
    };
    # The `apply` of a key whose every definition is off runs once, also for a module that reads it: `declared` by an
    # aspect module, `named` in `keySemantics`; `delivered` is what the aspect holds. RED (`settledTag` not told in
    # `amViewOf`): `[ "d" "z" "z" ]` wherever a module reads.
    test-the-apply-of-a-switched-off-key-runs-once = {
      expr =
        let
          option = {
            type = list;
            default = [ "d" ];
            apply = xs: xs ++ [ "z" ];
          };
          reads = read: {
            keySemantics = cnf.keySemantics // {
              named = channel option;
            };
            aspectModules = [
              { options.declared = mkOption option; }
              ({ name, config, ... }: { config.bare = mkIf (name == "main") (read config); })
            ];
          };
          no = mkIf false [ "x" ];
          ways = key: g: {
            top = [
              { ${key} = no; }
              (g body)
            ];
            inBody = [
              body
              (g { ${key} = no; })
            ];
            both = [
              { ${key} = no; }
              (g { ${key} = no; })
            ];
          };
          program = g: {
            declared = builtins.mapAttrs (_: ds: try (fire (treeOf (reads (c: c.declared)) ds)).bare) (
              ways "declared" g
            );
            named = builtins.mapAttrs (_: ds: try (fire (treeOf (reads (c: c.named)) ds)).bare) (
              ways "named" g
            );
            delivered = builtins.mapAttrs (_: ds: try (fire (treeOf (reads (_: 1)) ds)).named) (ways "named" g);
          };
        in
        {
          guarded = program gv.vocab.always;
          plain = program (x: x);
        };
      expected =
        let
          v = {
            top = [
              "d"
              "z"
            ];
            inBody = v.top;
            both = v.top;
          };
          all = {
            declared = v;
            named = v;
            delivered = v;
          };
        in
        {
          guarded = all;
          plain = all;
        };
    };
    # A LIVE key beside a switched-off definition is read through its option too: `applied` counts its list. RED (lib/guard.nix
    # `optioned` answering false): each row is served as `[ "l" "k" ]`. The numbered rows are random programs, as drawn.
    test-live-beside-off-goes-through-its-apply = {
      expr = with beside; {
        smallest = top [
          (g { applied = no; })
          (fn { applied = v; })
        ];
        belowAFunction = sub "applied" [
          (g { sub.applied = no; })
          (fn { sub.applied = v; })
        ];
        unfired = sub "applied" [
          { sub = g { applied = v; }; }
          { sub = gv.vocab.whenEq [ "host" "name" ] "other" { dflt = no; }; }
          (g body)
        ];
        random45 = sub "applied" [
          (g { dflt = no; })
          {
            sub = g {
              applied = v;
              description = genMerge.mkForce "l";
              bare = no;
            };
          }
          (g { sub.none = no; })
        ];
        random48 = top [
          (g {
            applied = no;
            module = no;
          })
          { sub = fn { none = mkIf true no; }; }
          (fn { other = mkIf true no; })
          (fn { applied = v; })
        ];
        random79 = sub "applied" [
          (g {
            sub = {
              applied = mkIf true v;
              dflt = no;
            };
          })
          { sub = g { bare = no; }; }
          (g { none = genMerge.mkForce [ "l" ]; })
          {
            sub = fn {
              none = no;
              other = no;
            };
          }
          (fn { none = no; })
        ];
      };
      expected = {
        smallest = 2;
        belowAFunction = 2;
        unfired = 2;
        random45 = 2;
        random48 = 2;
        random79 = 2;
      };
    };
    # and stands in nixpkgs' order, which the aspect has without the guard too
    test-live-beside-off-keeps-its-order = {
      expr = with beside; {
        order =
          try
            (fire (tree [
              (g { dflt = no; })
              (fn { dflt = [ "a" ]; })
              (fn { dflt = [ "b" ]; })
            ])).dflt;
        random6 = sub "reads" [
          (g { bare = no; })
          {
            sub = fn {
              dflt = genMerge.mkForce [ "l" ];
              reads = [ "l" ];
            };
          }
          (fn { other = no; })
          {
            sub = g {
              applied = mkMerge [
                no
                (mkMerge [ ])
              ];
              bare = 1;
            };
          }
        ];
        random78 = sub "reads" [
          (g { sub.none = no; })
          { sub = fn { reads = mkIf true [ "l" ]; }; }
          {
            sub = g {
              bare = no;
              dflt = no;
            };
          }
        ];
      };
      expected = {
        order = [
          "a"
          "b"
        ];
        random6 = [
          "l"
          "r"
        ];
        random78 = [
          "l"
          "r"
        ];
      };
    };
    # beside a switched-off definition, one definition whose option changes nothing is the aspect's value, and is served
    test-control-live-beside-a-switched-off-definition-is-served = {
      expr = {
        list =
          (fire (tree [
            (gv.vocab.always { dflt = mkIf false [ "x" ]; })
            ({ config, ... }: { dflt = [ "l" ]; })
          ])).dflt;
        scalar =
          (fire (tree [
            (gv.vocab.always { description = mkIf false "x"; })
            ({ config, ... }: { description = "l"; })
          ])).description;
        nested =
          (fire
            (fire (tree [
              {
                sub = gv.vocab.always {
                  dflt = [ "l" ];
                  none = mkIf false [ "x" ];
                };
              }
              (gv.vocab.always body)
            ])).sub
          ).dflt;
      };
      expected = {
        list = [ "l" ];
        scalar = "l";
        nested = [ "l" ];
      };
    };
    # controls, green before and after
    test-control-live-wins-and-names-need-no-condition = {
      expr = {
        live =
          (fire (tree [
            { dflt = mkIf false [ "x" ]; }
            (gv.vocab.always { dflt = [ "g" ]; })
          ])).dflt;
        weaker =
          (fire (tree [
            { dflt = genMerge.mkDefault [ "x" ]; }
            (gv.vocab.always body)
          ])).dflt;
        names =
          (fire (tree [
            { dflt = mkIf (throw "condition") [ ]; }
            (gv.vocab.always body)
          ]))
            ? dflt;
        required =
          try
            (fire (tree [
              { required = mkIf false "x"; }
              (gv.vocab.always body)
            ])).required;
      };
      expected = {
        live = [ "g" ];
        weaker = [ "x" ];
        names = true;
        required = "THROWS";
      };
    };
  };
}
