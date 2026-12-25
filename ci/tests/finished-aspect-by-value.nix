# A FINISHED ASPECT TAKEN BY VALUE beside other definitions (`ed = config.aspects.other;`), no guard anywhere. It brings what it
# holds. Where it was declared stays its own: the aspect that takes it has its own path, key and id, and stands in the graph as
# itself, so a host that lists it is served. nixpkgs has no path to lose; its lists and class content are the reference here.
#
# RED before: `ed` refused where its key or id is read, and so the whole graph (`meta.loc` has conflicting definitions), also
# where only a nested key takes the value and nobody reads that key. The content alone was right.
{
  aspects,
  genMerge,
  lib,
  mkSchemaEval,
  ...
}:
let
  strings =
    M: t:
    M.mkOption {
      type = t.listOf t.str;
      default = [ ];
    };
  keySemantics = {
    nixos.category = "class";
    list = {
      category = "channel";
      option = strings genMerge genMerge.types;
    };
  };
  content = n: {
    list = [ n ];
    nixos.l = [ n ];
  };
  nixpkgsAspect = lib.types.submodule {
    freeformType = lib.types.lazyAttrsOf nixpkgsAspect;
    options.list = strings lib lib.types;
    options.nixos = lib.mkOption {
      type = lib.types.nullOr lib.types.deferredModule;
      default = null;
    };
  };
  class =
    m:
    (lib.evalModules {
      modules = [
        { options.l = strings lib lib.types; }
        m
      ];
    }).config.l;
  other = [
    { aspects.other = content "o"; }
    { aspects.other = { lib, ... }: content "f"; }
  ];
  take = at: { config, ... }: { aspects.ed = at config.aspects.other; };
  here = x: x;
  below = x: { sub = x; };
  programs = {
    # `other` holds the nested aspect
    withANestedOne = [
      { aspects.other.sub = content "s"; }
      { aspects.ed = content "p"; }
      (take here)
    ];
    besidePlain = [
      { aspects.ed = content "p"; }
      (take here)
    ];
    besideAFunction = [
      (take here)
      { aspects.ed = { lib, ... }: content "e"; }
    ];
    atANestedKey = [
      { aspects.ed = content "p"; }
      { aspects.ed.sub = content "s"; }
      (take below)
    ];
    # the function writes the nested key too
    writtenByAFunction = [
      { aspects.ed = { lib, ... }: content "e" // { sub = content "s"; }; }
      (take below)
    ];
    twice = [
      (take here)
      (take here)
    ];
  };
  # the nested key is read where the program has one
  read =
    ed:
    map (
      a: builtins.concatStringsSep " " a.list + " | " + builtins.concatStringsSep " " (class a.nixos)
    ) ([ ed ] ++ lib.optional (ed ? sub) ed.sub);
  identity = other: path: a: {
    inherit (a.meta) loc;
    chain = a.meta.aspect-chain;
    key = a.key == lib.concatStringsSep "/" path;
    id = a.id_hash != other.id_hash;
  };
in
{
  flake.tests.finished-aspect-by-value = {
    test-it-brings-its-content-and-not-its-place = {
      expr = builtins.mapAttrs (
        _: program:
        let
          all =
            (mkSchemaEval {
              inherit keySemantics;
              modules = other ++ program;
            }).config.aspects;
          graph = aspects.graphFacts { inherit keySemantics; } all;
          reference =
            (lib.evalModules {
              modules = [
                { options.aspects = lib.mkOption { type = lib.types.lazyAttrsOf nixpkgsAspect; }; }
              ]
              ++ other
              ++ program;
            }).config.aspects.ed;
        in
        {
          asNixpkgs = read all.ed == read reference;
          ed = identity all.other [ "ed" ] all.ed;
          sub = if all.ed ? sub then identity all.other [ "ed" "sub" ] all.ed.sub else null;
          nodes = builtins.sort builtins.lessThan graph.nodes;
        }
      ) programs;
      expected =
        let
          ed = {
            loc = [ "ed" ];
            chain = [ ];
            key = true;
            id = true;
          };
          sub = {
            loc = [
              "ed"
              "sub"
            ];
            chain = [ "ed" ];
            key = true;
            id = true;
          };
          one = {
            asNixpkgs = true;
            inherit ed;
            sub = null;
            nodes = [
              "ed"
              "other"
            ];
          };
          two = one // {
            inherit sub;
            nodes = [
              "ed"
              "ed/sub"
              "other"
            ];
          };
        in
        {
          besidePlain = one;
          withANestedOne = two // {
            nodes = [
              "ed"
              "ed/sub"
              "other"
              "other/sub"
            ];
          };
          besideAFunction = one;
          atANestedKey = two;
          writtenByAFunction = two;
          twice = one;
        };
    };
    # Class content nobody wrote is null in the finished value, and null beside a module is refused, by nixpkgs too. The refusal
    # stands at that key, and must not go; the aspect's other keys are answered. A host that lists the aspect is served:
    # gen-delivery's lifted-class-function `test-a-host-is-served-..`. CONTROL: green before.
    test-null-class-content-is-refused-at-its-key =
      let
        program = [
          {
            aspects.other = {
              list = [ "o" ];
            };
          }
          { aspects.ed = { lib, ... }: content "e" // { sub = content "s"; }; }
          (take below)
        ];
        answered = x: (builtins.tryEval (builtins.deepSeq x x)).success;
        look = all: {
          key = answered (class all.ed.sub.nixos);
          beside = all.ed.sub.list;
          above = class all.ed.nixos;
        };
        all =
          (mkSchemaEval {
            inherit keySemantics;
            modules = program;
          }).config.aspects;
      in
      {
        expr = {
          gen = look all;
          nixpkgs =
            look
              (lib.evalModules {
                modules = [
                  { options.aspects = lib.mkOption { type = lib.types.lazyAttrsOf nixpkgsAspect; }; }
                ]
                ++ program;
              }).config.aspects;
          graph = builtins.sort builtins.lessThan (aspects.graphFacts { inherit keySemantics; } all).nodes;
        };
        expected =
          let
            same = {
              key = false;
              beside = [
                "o"
                "s"
              ];
              above = [ "e" ];
            };
          in
          {
            gen = same;
            nixpkgs = same;
            graph = [
              "ed"
              "ed/sub"
              "other"
            ];
          };
      };
    # CONTROL: taken alone it is a reference, and keeps the place it was declared at
    test-control-alone-it-is-the-other-aspect = {
      expr =
        let
          all =
            (mkSchemaEval {
              inherit keySemantics;
              modules = other ++ [ (take here) ];
            }).config.aspects;
        in
        all.ed.key;
      expected = "other";
    };
  };
}
