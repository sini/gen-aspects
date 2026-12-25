# WHAT AN ASPECT MODULE READS AS `config.name` AND `config.description` AT A KEY WHOSE DEFINITIONS ARE ALL SWITCHED OFF:
# the placeholder, as its argument `name` does (`nested-aspect-switched-off.nix`), for nixpkgs evaluates such a key at no
# position. Each cell runs the same module in nixpkgs' module system beside it. The aspect keeps its name, key and id.
#
# RED: `placeheldArgs` handing out `config` as it is: the rows without a guard. The guard's hooks (lib/guard.nix `hook`)
# handing out `fin` alone: the rows beside one. No `amViewWrap` in the evaluation without guards: `channel`, beside one.
{
  aspects,
  genMerge,
  lib,
  mkSchemaEval,
  ...
}:
let
  inherit (lib) mkIf;
  channel = M: t: {
    type = t.listOf t.str;
    default = [ "default" ];
  };
  keySemantics.chan = {
    category = "channel";
    option = genMerge.mkOption (channel genMerge genMerge.types);
  };
  gv = aspects.mkGuardVocab { inherit keySemantics; };
  fire = v: if v.__guard or false then gv.applyGuard { thimble.name = "cortex"; } v else v;
  nixpkgsAspect =
    modules:
    lib.types.submodule (
      { name, ... }:
      {
        freeformType = lib.types.lazyAttrsOf (nixpkgsAspect modules);
        imports = modules;
        options = {
          chan = lib.mkOption (channel lib lib.types);
          name = lib.mkOption {
            type = lib.types.str;
            default = name;
          };
          description = lib.mkOption {
            type = lib.types.str;
            default = "Aspect ${name}";
          };
        };
      }
    );
  modules = {
    name = { config, ... }: { chan = [ config.name ]; };
    description = { config, ... }: { chan = [ config.description ]; };
    # written by the module: read as written
    written =
      { config, ... }:
      {
        name = lib.mkDefault "own";
        chan = [ config.name ];
      };
    # written, but switched off in the end: nobody gave a name
    written-off =
      { config, ... }:
      {
        name = mkIf false "own";
        description = mkIf false "own";
        chan = [
          config.name
          config.description
        ];
      };
    # one step above the lowest priority there is: still written
    written-low =
      { config, ... }:
      {
        name = lib.mkOverride 1499 "low";
        chan = [ config.name ];
      };
    imported.imports = [ ({ config, ... }: { chan = [ config.name ]; }) ];
    whole = args: { chan = [ args.config.name ]; };
    # every definition of the channel is off in the end, so its default answers
    channel = { config, ... }: { chan = mkIf (config.name == "sub") [ "named" ]; };
  };
  body.description = "s";
  off = {
    plain = _: [ { sub = mkIf false body; } ];
    in-a-function = _: [ ({ lib, ... }: { sub = mkIf false body; }) ];
    beside-a-guard = g: [
      { sub = mkIf false body; }
      (g { description = "g"; })
    ];
    in-a-guard = g: [ (g { sub = mkIf false body; }) ];
  };
  gen =
    aspectModules: defs:
    fire
      (fire
        (mkSchemaEval {
          inherit keySemantics aspectModules;
          modules = map (d: { config.aspects.main = d; }) (defs gv.vocab.always);
        }).config.aspects.main
      ).sub;
  nixpkgs =
    aspectModules: defs:
    (lib.evalModules {
      modules = [
        { options.aspects = lib.mkOption { type = lib.types.lazyAttrsOf (nixpkgsAspect aspectModules); }; }
      ]
      ++ map (d: { aspects.main = d; }) (defs (d: d));
    }).config.aspects.main.sub;
  rows =
    read: defs: builtins.mapAttrs (_: m: builtins.mapAttrs (_: ds: (read [ m ] ds).chan) defs) modules;
  every = v: builtins.mapAttrs (_: _: v) off;
  expected = {
    name = every [ "‹name›" ];
    description = every [ "Aspect ‹name›" ];
    written = every [ "own" ];
    written-off = every [
      "‹name›"
      "Aspect ‹name›"
    ];
    written-low = every [ "low" ];
    imported = every [ "‹name›" ];
    whole = every [ "‹name›" ];
    channel = every [ "default" ];
  };
in
{
  flake.tests.switched-off-config-name = {
    test-a-module-reads-the-placeholder = {
      expr = {
        gen = rows gen off;
        nixpkgs = rows nixpkgs off;
      };
      expected = {
        gen = expected;
        nixpkgs = expected;
      };
    };
    # control: one live definition, and the module reads the key's own name
    test-a-live-key-reads-its-name = {
      expr =
        let
          live = {
            plain = _: [ { sub = body; } ];
            beside-off = g: [
              { sub = { }; }
              { sub = mkIf false body; }
              (g { description = "g"; })
            ];
          };
        in
        {
          gen = (rows gen live).name;
          nixpkgs = (rows nixpkgs live).name;
        };
      expected = {
        gen = {
          plain = [ "sub" ];
          beside-off = [ "sub" ];
        };
        nixpkgs = {
          plain = [ "sub" ];
          beside-off = [ "sub" ];
        };
      };
    };
    # the aspect itself is unchanged: a module that reads `config.name` moves no name, path or id
    test-the-aspect-keeps-its-name-and-id =
      let
        identity = v: {
          inherit (v) name key id_hash;
          inherit (v.meta) loc;
        };
      in
      {
        expr = identity (gen [ modules.name ] off.plain) == identity (gen [ ] (_: [ { sub = { }; } ]));
        expected = true;
      };
  };
}
