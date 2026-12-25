# A nested aspect whose only definitions are switched off (`mkIf false`, `mkMerge [ ]`) is the aspect nobody wrote
# into: equal to the same key written `{ }`, at its own position, for every reader of the tree. nixpkgs' submodule under
# `lazyAttrsOf` serves its empty configuration there. RED (`orEmpty` adding nothing): "no definitions
# after priority resolution", also for a reader that never names the key, since the walk opens every nested aspect.
{
  aspects,
  mkSchemaEval,
  genMerge,
  ...
}:
let
  inherit (genMerge) mkIf mkMerge mkForce;
  try =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "THROWS";
  body.description = "s";
  guard = aspects.guard aspects.pred.always body;
  tree = ds: (mkSchemaEval { modules = map (d: { config.aspects.main = d; }) ds; }).config.aspects;
  read =
    ds:
    try (
      let
        t = tree ds;
        s = t.main.sub;
      in
      {
        inherit (s)
          name
          key
          id_hash
          description
          ;
        loc = s.meta.loc;
        nodes = builtins.attrNames (aspects.flatten t);
      }
    );
  empty = read [ { sub = { }; } ];
  off = {
    one = [ { sub = mkIf false body; } ];
    two = [
      { sub = mkIf false body; }
      { sub = mkIf false body; }
    ];
    merge = [ { sub = mkMerge [ (mkIf false body) ]; } ];
    none = [ { sub = mkMerge [ ]; } ];
    function = [ { sub = mkIf false ({ config, ... }: body); } ];
    guard = [ { sub = mkIf false guard; } ];
    forced = [ { sub = mkForce (mkIf false body); } ];
    # the priority outside the condition's reach: the guard is discharged whole
    off-forced-guard = [ { sub = mkIf false (mkForce guard); } ];
    forced-over-live = [
      { sub = mkForce (mkIf false body); }
      { sub = body; }
    ];
  };
in
{
  flake.tests.nested-aspect-switched-off = {
    test-equals-the-empty-aspect = {
      expr = builtins.mapAttrs (_: read) off;
      expected = builtins.mapAttrs (_: _: empty) off;
    };
    # control: the reading itself, stated
    test-the-empty-aspect = {
      expr = removeAttrs empty [ "id_hash" ];
      expected = {
        name = "sub";
        key = "main/sub";
        description = "Aspect sub";
        loc = [
          "main"
          "sub"
        ];
        nodes = [
          "main"
          "main/sub"
        ];
      };
    };
    test-names-are-read-without-the-condition = {
      expr = (tree [ { sub = mkIf (throw "condition forced") body; } ]).main ? sub;
      expected = true;
    };
    # `recursiveClosed` admits an undeclared key as a namespace, and `{ }` is one: switched off equals `{ }` there too.
    # The price, stated: a switched-off scalar reads the same, and is refused once it is switched on.
    test-recursive-closed-equals-the-empty-aspect =
      let
        sub =
          v:
          try (
            removeAttrs
              (mkSchemaEval {
                closedKeys = true;
                recursiveClosed = true;
                modules = [ { config.aspects.main.sub = v; } ];
              }).config.aspects.main.sub
              [ "_module" ]
          );
      in
      {
        expr = {
          off = sub (mkIf false body) == sub { } && sub { } != "THROWS";
          offScalar = sub (mkIf false 3) == sub { };
          liveScalar = sub 3;
        };
        expected = {
          off = true;
          offScalar = true;
          liveScalar = "THROWS";
        };
      };
    # A surviving definition is handed on as written, whatever priority it states: no priority stands for "empty".
    # RED (an empty definition added at a lowest priority, here 1.0e300): the caller's content is lost to it at 1.0e301
    # and at infinity, and beside it at 1.0e300 `null` is refused and a guard becomes a carrier of two fragments.
    test-a-survivor-is-kept-at-any-priority =
      let
        sub = p: v: (tree [ { sub = genMerge.mkOverride p v; } ]).main.sub;
        at = p: {
          null_ = try (sub p null);
          plain = try (sub p body).description;
          function = try (sub p ({ config, ... }: body)).description;
          guard = try ((sub p guard) ? fragments);
        };
        kept = {
          null_ = null;
          plain = "s";
          function = "s";
          guard = false;
        };
        priorities = {
          integer = 9223372036854775807;
          float = 1.0e300;
          larger = 1.0e301;
          negative = -5;
        };
      in
      {
        expr = builtins.mapAttrs (_: at) priorities;
        expected = builtins.mapAttrs (_: _: kept) priorities;
      };
    # The aspect type decides "nothing survives" by itself (lib/types.nix `survives`), so it is held to gen-merge's own
    # discharge: `attrsOf raw` has a key exactly where a definition survives, and refuses what it cannot discharge.
    # RED (a condition that is no Boolean read as true): `not-a-boolean-over-off` is served as empty.
    test-survival-is-gen-merges =
      let
        inherit (genMerge) mkOverride mkBefore mkDefinition;
        off = mkIf false body;
        on = mkIf true body;
        forms = {
          plain = body;
          inherit off on;
          off-over-on = mkIf false on;
          on-over-off = mkIf true off;
          on-over-merge = mkIf true (mkMerge [
            off
            (mkMerge [ off ])
          ]);
          merge-none = mkMerge [ ];
          merge-nested-none = mkMerge [
            (mkMerge [ ])
            (mkIf true (mkMerge [ ]))
          ];
          merge-one-left = mkMerge [
            off
            (mkMerge [ on ])
          ];
          priority-inside = mkIf true (mkOverride 7 body);
          priority-off = mkIf false (mkForce body);
          order-inside = mkIf true (mkBefore body);
          definition = mkDefinition {
            file = "f";
            value = body;
          };
          definition-off = mkIf false (mkDefinition {
            file = "f";
            value = body;
          });
          not-a-boolean = mkIf "no" body;
          not-a-boolean-over-off = mkIf "no" off;
          throwing-condition = mkIf (throw "condition") body;
          throwing-behind-off = mkIf false (throw "content");
          throwing-contents = mkMerge (throw "contents");
          throwing-after-a-survivor = mkMerge [
            on
            (throw "member")
          ];
        };
        survivesInGenMerge =
          v:
          try (
            (genMerge.evalModuleTree { } [
              { options.o = genMerge.mkOption { type = genMerge.types.attrsOf genMerge.types.raw; }; }
              { o.k = v; }
            ]).config.o
              ? k
          );
        hasContent = v: try ((tree [ { sub = v; } ]).main.sub.description == "s");
      in
      {
        expr = builtins.mapAttrs (_: hasContent) forms;
        expected = builtins.mapAttrs (_: survivesInGenMerge) forms;
      };
    # AN ASPECT MODULE that writes a nested key under a condition writes it in every aspect, the empty one included, so
    # a switched-off key below a switched-off aspect is refused as undefined (the text: ci/tests-error.nix). RED (`{ }`
    # there): every reader of the tree overflows the stack, uncatchably, also for an aspect the module does nothing in.
    test-a-module-key-under-a-condition-is-refused-catchably =
      let
        shapes = {
          whole = { name, ... }: { config = mkIf (name == "main") { sub = body; }; };
          key = { name, ... }: { sub = mkIf (name == "main") body; };
          on-config = { config, ... }: { config = mkIf (config.description == "m") { sub = body; }; };
          never = {
            config = mkIf false { sub = body; };
          };
        };
        nodes =
          m:
          builtins.attrNames (
            aspects.flatten
              (mkSchemaEval {
                aspectModules = [ m ];
                modules = [
                  {
                    config.aspects = {
                      main.description = "m";
                      other = { };
                    };
                  }
                ];
              }).config.aspects
          );
      in
      {
        expr = builtins.mapAttrs (_: m: try (nodes m)) shapes;
        expected = builtins.mapAttrs (_: _: "THROWS") shapes;
      };
    # Below a switched-off aspect a live module key is an aspect as it is below `{ }`; one that recurs under its own
    # name has no end, and is refused by name (the text: ci/tests-error.nix).
    test-a-live-module-key-below-a-switched-off-aspect =
      let
        sub =
          key:
          (mkSchemaEval {
            aspectModules = [ ({ name, ... }: { config = mkIf (name != "main") { ${key} = body; }; }) ];
            modules = [ { config.aspects.main.sub = mkIf false body; } ];
          }).config.aspects.main.sub.${key};
      in
      {
        expr = {
          other = try (sub "kid").description;
          itself = try (sub "sub").description;
        };
        expected = {
          other = "s";
          itself = "THROWS";
        };
      };
    # An aspect module is handed the placeholder as `name` at a switched-off key, as nixpkgs evaluates it: what it writes
    # for every aspect is there, what it writes under the key's own name is not. The aspect keeps its name, path and id.
    # RED before: `[ "sub" ]` beside the rest, without a guard and beside one.
    test-a-module-is-handed-the-placeholder-name = {
      expr =
        let
          keySemantics.chan = {
            category = "channel";
            option = genMerge.mkOption {
              type = genMerge.types.listOf genMerge.types.str;
              default = [ ];
            };
          };
          module =
            { name, ... }:
            {
              chan = mkMerge [
                [ "every" ]
                (mkIf (name == "sub") [ "sub" ])
              ];
            };
          settings = {
            inherit keySemantics;
            aspectModules = [ module ];
          };
          sub =
            beside: v:
            let
              a =
                (mkSchemaEval (
                  settings // { modules = map (d: { config.aspects.main = d; }) ([ { sub = v; } ] ++ beside); }
                )).config.aspects.main;
              fired =
                if a.__guard or false then (aspects.mkGuardVocab settings).applyGuard { host.name = "x"; } a else a;
            in
            fired.sub;
          besideAGuard = [ (aspects.guard aspects.pred.always { description = "g"; }) ];
        in
        {
          off = (sub [ ] (mkIf false body)).chan;
          offBesideAGuard = (sub besideAGuard (mkIf false body)).chan;
          written = (sub [ ] { }).chan;
          writtenBesideAGuard = (sub besideAGuard { }).chan;
          name = (sub [ ] (mkIf false body)).name;
        };
      expected = {
        off = [ "every" ];
        offBesideAGuard = [ "every" ];
        written = [
          "every"
          "sub"
        ];
        writtenBesideAGuard = [
          "every"
          "sub"
        ];
        name = "sub";
      };
    };
    test-undeclared-key-under-closed-keys-stays-refused = {
      expr = try (
        (mkSchemaEval {
          closedKeys = true;
          modules = [ { config.aspects.main.sub = mkIf false body; } ];
        }).config.aspects.main.sub.name
      );
      expected = "THROWS";
    };
  };
}
