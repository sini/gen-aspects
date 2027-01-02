# The guard that is the one definition of its aspect: its body's strings and the fields the type writes pass the law
# that several definitions pass. Each program is read with one guard, with a second guard beside it that says nothing,
# with no guard, and in nixpkgs, where the stamp is an option that takes one value. "refused" where the read refuses.
{
  aspects,
  genMerge,
  lib,
  ...
}:
let
  keysOf = X: {
    thread = {
      category = "channel";
      option = X.mkOption {
        type = X.types.listOf X.types.str;
        default = [ ];
      };
    };
  };
  cnf.keySemantics = keysOf genMerge // {
    nixos.category = "class";
  };
  acme = cnf // {
    providerPrefix = [ "acme" ];
  };
  aspect =
    cnf: definitions:
    (genMerge.evalModuleTree { } (
      [ { options.aspects = (aspects.mkAspectSchema cnf).mkAspectOption { }; } ]
      ++ map (ed: { config.aspects.ed = ed; }) definitions
    )).config.aspects.ed;
  guarded =
    cnf: bodies:
    let
      v = aspects.mkGuardVocab cnf;
    in
    v.applyGuard { } (aspect cnf (map v.vocab.always bodies));
  inNixpkgs =
    let
      inherit (lib) mkOption types;
      writtenByType = mkOption {
        type = types.enum [ "own" ];
        default = "own";
      };
      ed = types.submodule (
        { name, ... }:
        {
          freeformType = types.lazyAttrsOf ed;
          options = lib.mapAttrs (_: e: e.option) (keysOf lib) // {
            nixos = mkOption { type = types.deferredModule; };
            name = mkOption {
              type = types.str;
              default = name;
            };
            description = mkOption { type = types.str; };
            key = writtenByType;
            id_hash = writtenByType;
          };
        }
      );
    in
    body:
    (lib.evalModules {
      modules = [
        { options.ed = mkOption { type = ed; }; }
        { config.ed = body; }
      ];
    }).config.ed;
  tried =
    x:
    let
      r = builtins.tryEval (builtins.deepSeq x x);
    in
    if r.success then r.value else "refused";

  # `body`: of the library's `mkIf` and its siblings, and of the stamps
  read =
    {
      body,
      get,
      cnf' ? cnf,
    }:
    let
      bare = aspect cnf' [ { sub = { }; } ];
      stamps = {
        inherit (bare) key id_hash;
        sub = { inherit (bare.sub) key id_hash; };
      };
      own = {
        key = "own";
        id_hash = "own";
      };
      b = body genMerge stamps;
      # the stamp by the name it has in nixpkgs
      told = x: if x == get (bare // b // { inherit (stamps) key id_hash sub; }) then "own" else x;
    in
    {
      inherit b told;
      one = tried (get (guarded cnf' [ b ]));
      two = tried (
        get (
          guarded cnf' [
            b
            { }
          ]
        )
      );
      plain = tried (get (aspect cnf' [ b ]));
      nixpkgs = tried (get (inNixpkgs (body lib (own // { sub = own; }))));
    };
  all = v: {
    one = v;
    two = v;
    plain = v;
    nixpkgs = v;
  };
  pick = r: {
    inherit (r)
      one
      two
      plain
      nixpkgs
      ;
  };
  string = expected: body: {
    expr = pick (read {
      body = X: _: { description = body X; };
      get = x: x.description;
    });
    expected = all expected;
  };
  # of a field the type writes: "own" where the type's value is served
  stamp =
    field: at: cnf': expected: write:
    let
      get = x: (lib.getAttrFromPath at x).${field};
      r = read {
        inherit get cnf';
        body = X: stamps: lib.setAttrByPath (at ++ [ field ]) (write X (get stamps));
      };
    in
    {
      expr = builtins.mapAttrs (_: r.told) (pick r);
      expected = all expected;
    };
  written =
    field:
    lib.mapAttrs' (n: c: lib.nameValuePair "test-${field}-${n}" c) {
      other = stamp field [ ] cnf "refused" (_: _: "other");
      forced-other = stamp field [ ] cnf "refused" (X: _: X.mkForce "other");
      other-if-true = stamp field [ ] cnf "refused" (X: _: X.mkIf true "other");
      other-if-false = stamp field [ ] cnf "own" (X: _: X.mkIf false "other");
      own = stamp field [ ] cnf "own" (_: own: own);
      forced-own = stamp field [ ] cnf "own" (X: own: X.mkForce own);
      own-if-true = stamp field [ ] cnf "own" (X: own: X.mkIf true own);
      nested-other = stamp field [ "sub" ] cnf "refused" (_: _: "other");
      nested-forced-own = stamp field [ "sub" ] cnf "own" (X: own: X.mkForce own);
      # minted under the tree's own `providerPrefix`
      prefixed-own = stamp field [ ] acme "own" (_: own: own);
      prefixed-forced-own = stamp field [ ] acme "own" (X: own: X.mkForce own);
    };
in
{
  flake.tests.one-guard-laws =
    written "key"
    // written "id_hash"
    // {
      test-string-plain = string "x" (_: "x");
      test-string-forced = string "x" (X: X.mkForce "x");
      test-string-ordered = string "x" (X: X.mkBefore "x");
      test-string-if-true = string "x" (X: X.mkIf true "x");
      test-string-merged = string "x" (X: X.mkMerge [ "x" ]);
      test-string-forced-if-false = string "refused" (X: X.mkForce (X.mkIf false "x"));
      test-string-two-values = string "refused" (
        X:
        X.mkMerge [
          "x"
          "y"
        ]
      );
      test-string-of-another-type = string "refused" (_: 3);
      # with no definition left the option's default is the plain aspect's; beside guards the field refuses
      test-string-if-false = {
        expr = removeAttrs (pick (read {
          body = X: _: { description = X.mkIf false "x"; };
          get = x: x.description;
        })) [ "nixpkgs" ];
        expected = {
          one = "refused";
          two = "refused";
          plain = "Aspect ed";
        };
      };
      test-name-forced = {
        expr = pick (read {
          body = X: _: { name = X.mkForce "x"; };
          get = x: x.name;
        });
        expected = all "x";
      };
      test-string-nested = {
        expr = pick (read {
          body = X: _: { sub.low.description = X.mkForce "x"; };
          get = x: x.sub.low.description;
        });
        expected = all "x";
      };

      # one field is judged where it is read, so a class beside it is served
      test-an-unread-field-beside-a-class = {
        expr =
          let
            fired = guarded cnf [
              {
                key = "other";
                nixos.marks = [ "k" ];
                sub.id_hash = "other";
                sub.nixos.marks = [ "s" ];
              }
            ];
          in
          {
            class = fired.nixos;
            below = fired.sub.nixos;
            read = tried fired.key;
            readBelow = tried fired.sub.id_hash;
          };
        expected = {
          class.marks = [ "k" ];
          below.marks = [ "s" ];
          read = "refused";
          readBelow = "refused";
        };
      };

      # a typed channel is its consumer's: the property is handed on as it was written
      test-a-typed-channel-is-handed-on = {
        expr =
          let
            written = genMerge.mkForce [ "x" ];
            served =
              (guarded cnf [
                {
                  thread = written;
                  description = genMerge.mkForce "x";
                }
              ]).thread;
          in
          {
            unmoved = served == written;
            consumed =
              (lib.evalModules {
                modules = [
                  { options = lib.mapAttrs (_: e: e.option) (keysOf lib); }
                  { thread = served; }
                ];
              }).config.thread;
          };
        expected = {
          unmoved = true;
          consumed = [ "x" ];
        };
      };

      # An aspect written by its value as the body of a guard keeps its own fields: it is not this aspect's stamp.
      test-an-aspect-by-value-keeps-its-own = {
        expr =
          let
            other =
              (genMerge.evalModuleTree { } [
                { options.aspects = (aspects.mkAspectSchema cnf).mkAspectOption { }; }
                {
                  config.aspects.other = {
                    description = "o";
                    nixos = { };
                  };
                }
              ]).config.aspects.other;
            fired = guarded cnf [ other ];
          in
          {
            inherit (fired) key description;
            id = fired.id_hash == other.id_hash;
          };
        expected = {
          key = "other";
          description = "o";
          id = true;
        };
      };
    };
}
