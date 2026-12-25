# A PROPERTY UNDER A PRIORITY AT A NESTED KEY, BESIDE A GUARD. The module system takes the priority off and reads what is
# left as a module: each property is handed down to the keys, and no condition is asked before its key is read. A guard has
# no keys of an aspect, so a property over or around one is asked where it stands.
#
# Each row reads class content (`s`) and a channel (`d`) apart, so it shows what one read forces. The values are nixpkgs',
# with three differences: below a property an order or a definition marker is refused by name, where nixpkgs loses what it
# holds without a word (`before`, `beforeInMerge`, `marker`, `mixedBefore`), and a guard under a condition that throws
# refuses its whole key (`guardUnderThrow`).
#
# RED: conditions asked as they are met (`lazy*`, `mixed`, `taken`, `functionElsewhere`); a value or marker below a
# property let through (`scalarOff`, `before` ..); a guard's record handed properties as if it were an aspect
# (`guardOff`, `guardInMerge`).
{
  lib,
  aspects,
  genMerge,
  ...
}:
let
  inherit (genMerge)
    mkBefore
    mkDefault
    mkForce
    mkIf
    mkMerge
    mkOption
    types
    ;
  inherit (aspects) guard pred;
  cnf = {
    nodeKinds = [ "host" ];
    keySemantics = {
      nixos.category = "class";
      dch = {
        category = "channel";
        option = mkOption {
          type = types.listOf types.str;
          default = [ "d" ];
        };
      };
    };
  };
  schema = aspects.mkAspectSchema cnf;
  vocab = aspects.mkGuardVocab cnf;
  fire = v: if v.__guard or false then vocab.applyGuard { host.name = "igloo"; } v else v;
  read =
    x:
    let
      r = builtins.tryEval (builtins.deepSeq x x);
    in
    if r.success then r.value else "REFUSED";
  marks =
    m:
    if m == null then
      [ ]
    else
      (lib.evalModules {
        modules = [
          { options.marks = lib.mkOption { type = lib.types.listOf lib.types.str; }; }
          { marks = [ ]; }
          m
        ];
      }).config.marks;
  show = a: {
    s = read (marks (a.nixos or null));
    d = read (a.dch or [ "d" ]);
  };
  container =
    modules:
    (genMerge.evalModuleTree { } (
      [
        { options.schema = schema.schemaOption; }
        (schema.mkAspectModule { })
      ]
      ++ modules
    )).config.aspects;
  # `ed` over the definitions `defs`, fired, and its nested aspect `sub`
  subOf = defs: fire ((fire (container (map (d: { aspects.ed = d; }) defs)).ed).sub or { });
  L = n: { nixos.marks = [ n ]; };
  G = guard (pred.has "host");
  g = G (L "g");
  s = L "S";
  m = L "M";
  d = {
    dch = [ "D" ];
  };
  throws = mkIf (throw "CONDITION");
  marker = value: {
    _type = "definition";
    file = "f";
    inherit value;
  };
  # beside a guard that fires, over a plain sibling
  over =
    v:
    show (subOf [
      g
      { sub = v; }
      { sub = m; }
    ]);
  row = s: d: { inherit s d; };
  refused = row "REFUSED" "REFUSED";
in
{
  flake.tests.properties-under-a-property = {
    test-over-plain-data-the-keys-take-it = {
      expr = {
        ifTrue = over (mkForce (mkIf true s));
        ifFalse = over (mkForce (mkIf false s));
        merge = over (
          mkForce (mkMerge [
            s
            d
          ])
        );
        inner = over (mkForce (mkIf true (mkForce s)));
        weaker = over (mkDefault (mkIf true s));
        lazyMerge = over (
          mkForce (mkMerge [
            (throws s)
            d
          ])
        );
        lazyBelow = show (subOf [
          g
          {
            sub = mkForce (mkMerge [
              { low = mkForce (mkIf true (L "U")); }
              (throws { low = s; })
              d
            ]);
          }
        ]);
      };
      expected = {
        ifTrue = row [ "S" ] [ "d" ];
        ifFalse = row [ ] [ "d" ];
        merge = row [ "S" ] [ "D" ];
        inner = row [ "S" ] [ "d" ];
        weaker = row [ "M" ] [ "d" ];
        lazyMerge = row "REFUSED" [ "D" ];
        lazyBelow = row [ ] [ "D" ];
      };
    };
    test-what-has-no-keys-is-refused = {
      expr = {
        scalar = over (mkForce (mkIf true 5));
        scalarOff = over (mkForce (mkIf false 5));
        before = over (mkForce (mkIf true (mkBefore s)));
        beforeInMerge = over (
          mkForce (mkMerge [
            (mkBefore s)
            d
          ])
        );
        marker = over (mkForce (mkIf true (marker s)));
        # the same in a guard's own body
        inBody = show (subOf [
          (G { sub = mkForce (mkIf false 5); })
          { sub = m; }
        ]);
        aloneInBody = show (subOf [ (G { sub = mkForce (mkIf false 5); }) ]);
      };
      expected = {
        scalar = refused;
        scalarOff = refused;
        before = refused;
        beforeInMerge = refused;
        marker = refused;
        inBody = refused;
        aloneInBody = refused;
      };
    };
    test-a-guard-is-taken-whole = {
      expr = {
        guardOn = over (mkForce (mkIf true (G s)));
        guardOff = over (mkForce (mkIf false (G s)));
        guardInMerge = over (
          mkForce (mkMerge [
            (G s)
            d
          ])
        );
        mixed = over (
          mkForce (mkMerge [
            (G s)
            (throws (L "T"))
            d
          ])
        );
        mixedBefore = over (
          mkForce (mkMerge [
            (G s)
            (mkBefore (L "T"))
            d
          ])
        );
        mixedScalar = over (
          mkForce (mkMerge [
            (G s)
            (mkIf false 5)
            d
          ])
        );
        guardUnderThrow = over (
          mkForce (mkMerge [
            (throws (G s))
            d
          ])
        );
      };
      expected = {
        guardOn = row [ "S" ] [ "d" ];
        guardOff = row [ ] [ "d" ];
        guardInMerge = row [ "S" ] [ "D" ];
        mixed = row "REFUSED" [ "D" ];
        mixedBefore = refused;
        mixedScalar = refused;
        guardUnderThrow = refused;
      };
    };
    # a finished guard taken by value, and a module function in another definition of the key
    test-the-condition-stays-unread-elsewhere = {
      expr =
        let
          lazy = mkForce (mkMerge [
            (throws s)
            d
          ]);
          taken = container [
            { aspects.other = g; }
            { aspects.other.sub = lazy; }
            ({ config, ... }: { aspects.ed = config.aspects.other; })
            { aspects.ed = m; }
          ];
        in
        {
          taken = show (fire (fire taken.ed).sub);
          functionElsewhere = show (subOf [
            g
            { sub = lazy; }
            ({ config, ... }: { sub = mkForce m; })
          ]);
        };
      expected = {
        taken = row "REFUSED" [ "D" ];
        functionElsewhere = row "REFUSED" [ "D" ];
      };
    };
  };
}
