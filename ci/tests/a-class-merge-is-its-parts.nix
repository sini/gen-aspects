# THE MODULE THAT A DELIVERER HANDS ON FOR A `mkMerge` AT A CLASS: its parts, each under its own conditions. The mint
# leaves the merge as it is written (whole-class-priority), and nixpkgs takes none for a module.
{
  lib,
  aspects,
  genMerge,
  ...
}:
let
  M = genMerge;
  at = aspects.classModuleAt "place.nix";
  options = E: T: {
    l = E {
      type = T.listOf T.str;
      default = [ ];
    };
  };
  terminals = {
    gm =
      m:
      M.evalModuleTree { } [
        { options = options M.mkOption M.types; }
        m
      ];
    np =
      m:
      lib.evalModules {
        modules = [
          { options = options lib.mkOption lib.types; }
          m
        ];
      };
  };
  read =
    v:
    lib.mapAttrs (
      _: host:
      let
        r = builtins.tryEval (
          let
            l = builtins.sort builtins.lessThan (host (at v)).config.l;
          in
          builtins.deepSeq l l
        );
      in
      if r.success then r.value else "REFUSED"
    ) terminals;
  same = v: {
    gm = v;
    np = v;
  };
  a.l = [ "a" ];
  b.l = [ "b" ];
  fn = v: { lib, ... }: v;
in
{
  # RED the merge returned as it is: `np` is REFUSED in every row, `gm` in those with a function, `imports` or `config`.
  flake.tests.a-class-merge-is-its-parts.test-a-merge-is-its-parts = {
    expr = lib.mapAttrs (_: read) {
      plain = M.mkMerge [
        a
        b
      ];
      nested = M.mkMerge [
        (M.mkMerge [ a ])
        (M.mkIf true (M.mkMerge [ b ]))
      ];
      module = M.mkMerge [
        (fn a)
        { imports = [ b ]; }
      ];
      conditioned = M.mkMerge [
        (M.mkIf true (fn a))
        (M.mkIf true { config = b; })
        (M.mkIf false (fn b))
      ];
      functor = M.mkMerge [
        (M.mkIf true { __functor = _: fn a; })
        b
      ];
      returned = M.mkMerge [
        (M.mkIf true (fn (M.mkMerge [ a ])))
        (M.mkIf true (fn {
          imports = [ b ];
        }))
      ];
      allNull = M.mkMerge [ null ];
      someNull = M.mkMerge [
        null
        a
      ];
      notBoolean = M.mkMerge [
        (M.mkIf "yes" { imports = [ a ]; })
      ];
    };
    expected = {
      plain = same [
        "a"
        "b"
      ];
      nested = same [
        "a"
        "b"
      ];
      module = same [
        "a"
        "b"
      ];
      conditioned = same [
        "a"
        "b"
      ];
      functor = same [
        "a"
        "b"
      ];
      returned = same [
        "a"
        "b"
      ];
      allNull = same [ ];
      someNull = same "REFUSED";
      notBoolean = same "REFUSED";
    };
  };

  # What is no merge is handed on as it is, a condition over a plain module too, and no condition is opened for a merge.
  # RED the parts taken of every value.
  flake.tests.a-class-merge-is-its-parts.test-nothing-else-is-touched = {
    expr = {
      plain = at a == a;
      null = at null;
      condition = at (M.mkIf true a) == M.mkIf true a;
      function = builtins.isFunction (at (fn a));
      unread =
        builtins.length
          (at (
            M.mkIf (throw "condition") (
              M.mkMerge [
                a
                (fn b)
              ]
            )
          )).imports;
      # the formals say what the module asks its host for
      formals =
        (builtins.head (at (M.mkMerge [ (M.mkIf true ({ pkgs, ... }: a)) ])).imports).__functionArgs;
    };
    expected = {
      plain = true;
      null = null;
      condition = true;
      function = true;
      unread = 2;
      formals.pkgs = false;
    };
  };
}
