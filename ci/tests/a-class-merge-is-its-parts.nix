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

  # WHICH KEYS STAND BESIDE `config`, as nixpkgs' `unifyModuleSyntax` and gen-merge read them: one row for each. A part
  # carries the key under a condition beside one plain part. `off` and `on` decide the condition. `unread` throws it
  # over another option than the one read: `[ "a" ]` is a condition that stayed on the part's settings, REFUSED one
  # that was decided where the module is handed on.
  # RED a key taken out of `besideConfig`: its `on` and `unread`. RED one put into it (`meta`): that row's `unread`.
  flake.tests.a-class-merge-is-its-parts.test-each-key-beside-config =
    let
      declare = E: T: {
        l = E {
          type = T.listOf T.str;
          default = [ ];
        };
        t = E {
          type = T.str;
          default = "-";
        };
        meta.tag = E {
          type = T.str;
          default = "-";
        };
      };
      hosts = {
        gm =
          m:
          M.evalModuleTree { } [
            { options = declare M.mkOption M.types; }
            m
          ];
        np =
          m:
          lib.evalModules {
            modules = [
              { options = declare lib.mkOption lib.types; }
              m
            ];
          };
      };
      # `read` of the module handed on, where both engines agree
      answer =
        read: v:
        let
          on = lib.mapAttrs (
            _: host:
            let
              r = builtins.tryEval (
                let
                  x = read (host (at v)).config;
                in
                builtins.deepSeq x x
              );
            in
            if r.success then r.value else "REFUSED"
          ) hosts;
        in
        if on.gm == on.np then on.gm else on;
      list = answer (c: builtins.concatStringsSep " " (builtins.sort builtins.lessThan c.l));
      tag = answer (c: c.meta.tag);
      under =
        part: c: s:
        M.mkMerge [
          a
          (M.mkIf c (part s))
        ];
      row = part: {
        off = list (under part false b);
        on = list (under part true b);
        unread = list (under part (throw "condition") { t = "x"; });
      };
      z = lib.mkOption { default = 1; };
    in
    {
      expr =
        lib.mapAttrs (_: row) {
          imports = s: { imports = [ s ]; };
          require = s: { require = [ s ]; };
          options = s: {
            options.z = z;
            config = s;
          };
          key = s: s // { key = "k"; };
          class = s: s // { _class = "nixos"; };
          disabledModules = s: s // { disabledModules = [ ]; };
          freeformType = s: s // { freeformType = null; };
          file = s: s // { _file = "own.nix"; };
          config = s: { config = s; };
          meta = s: s // { meta.tag = "m"; };
          module = s: s // { _module.args.z = 1; };
          metaBesideConfig = s: {
            config = s;
            meta.tag = "m";
          };
        }
        // {
          # the `meta` of either form is a definition under the part's condition
          meta-off = tag (under (s: s // { meta.tag = "m"; }) false b);
          meta-on = tag (under (s: s // { meta.tag = "m"; }) true b);
          metaBesideConfig-off = tag (
            under (s: {
              config = s;
              meta.tag = "m";
            }) false b
          );
          metaBesideConfig-on = tag (
            under (s: {
              config = s;
              meta.tag = "m";
            }) true b
          );
          # a key that is no module key beside `config` is refused, under a condition too
          # RED the `config` alone kept under the condition: the key is dropped and `a b` is served.
          strayBesideConfig = list (
            under (s: {
              config = s;
              l = [ "stray" ];
            }) true b
          );
          moduleBesideConfig = list (
            under (s: {
              config = s;
              _module.args.z = 1;
            }) true b
          );
          requireBesideConfig = list (
            under (s: {
              config = s;
              require = [ ];
            }) true b
          );
        };
      expected =
        let
          structure = {
            off = "a";
            on = "a b";
            unread = "REFUSED";
          };
          setting = structure // {
            unread = "a";
          };
        in
        {
          imports = structure;
          require = structure;
          options = structure;
          key = structure;
          class = structure;
          disabledModules = structure;
          freeformType = structure;
          file = setting;
          config = setting;
          meta = setting;
          module = setting;
          metaBesideConfig = setting;
          meta-off = "-";
          meta-on = "m";
          metaBesideConfig-off = "-";
          metaBesideConfig-on = "m";
          strayBesideConfig = "REFUSED";
          moduleBesideConfig = "REFUSED";
          requireBesideConfig = "REFUSED";
        };
    };
}
