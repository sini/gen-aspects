# An argument is read at the entity the part was asked for (den-hoag-8g2rn). A part listed at an entity is a
# query rooted there: a fan-out over the entities below gives it another `user`, and moves nothing else. A
# value is looked up from the root upwards along containment, never downwards.
#
# cluster `c` ⊃ host `h` ⊃ users `ann`, `bob`. `flat` reads a user and `env`; `step` reaches it through the
# user level; `wide` reads host, user and `env`; `hop` reaches that through the host level.
{
  aspects,
  genIdentity,
  mkSchemaEval,
  ...
}:
let
  src = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
  keyOf = {
    c = "cluster";
    h = "host";
    ann = "user";
    bob = "user";
  };
  parentOf = {
    c = null;
    h = "c";
    ann = "h";
    bob = "h";
  };
  values = [
    "C"
    "H"
    "A"
    "B"
    "T"
  ];
  cnf = {
    keySemantics.classOne.category = "class";
    nodeKinds = {
      cluster = true;
      host = true;
      user = true;
      env = false;
    };
  };
  guard =
    keys: includes: aspects.guard (aspects.pred.all (map aspects.pred.has keys)) { inherit includes; };
  tree =
    (mkSchemaEval (
      cnf
      // {
        modules = [
          {
            config.aspects = {
              flat = guard [ "user" "env" ] [ ];
              step = guard [ "user" ] [ "flat" ];
              wide = guard [ "host" "user" "env" ] [ ];
              hop = guard [ "host" ] [ "wide" ];
            };
          }
        ];
      }
    )).config.aspects;
  containmentOf =
    env:
    builtins.mapAttrs (n: key: {
      inherit key;
      parent = parentOf.${n};
      identity = src n;
      marked = false;
      bindings = if env ? ${n} then { env = src env.${n}; } else { };
    }) keyOf;
  chainOf = n: if n == null then [ ] else chainOf parentOf.${n} ++ [ n ];
  nameOf = builtins.listToAttrs (
    map (n: {
      name = src n;
      value = n;
    }) (builtins.attrNames keyOf ++ values)
  );
  # What `aspect`, reached from `member`, is handed at the node of entity `at`; `held` binds arguments
  # at the node alone.
  read =
    {
      env ? { },
      held ? { },
    }:
    at: member: aspect:
    let
      r =
        aspects.instancesFor cnf tree
          {
            containment = containmentOf env;
            suppliers =
              builtins.listToAttrs (
                map (v: {
                  name = src v;
                  value.env = v;
                }) values
              )
              // builtins.listToAttrs (
                map (n: {
                  name = src n;
                  value.${keyOf.${n}} = n;
                }) (builtins.attrNames keyOf)
              );
          }
          {
            n = {
              members = [ member ];
              sources =
                builtins.foldl' (
                  acc: n: acc // { ${keyOf.${n}} = src n; } // (if env ? ${n} then { env = src env.${n}; } else { })
                ) { } (chainOf at)
                // builtins.mapAttrs (_: src) held;
            };
          };
      ids =
        if member == aspect then
          r.reaches.n.${aspect} or [ ]
        else
          builtins.concatMap (e: e.${aspect} or [ ]) (builtins.attrValues r.nestedAt.n);
      show =
        id:
        builtins.concatStringsSep "," (map (s: nameOf.${s}) (builtins.attrValues r.vertices.${id}.formals));
    in
    builtins.deepSeq (map (id: r.vertices.${id}.entry.includes) ids) (map show ids);
  every = {
    c = "C";
    h = "H";
    ann = "A";
  };
in
{
  flake.tests.asked-for-entity = {
    # RED (each entity below handed over with its own arguments): `host` reads ann's A for ann.
    test-a-host-part-reads-the-hosts-value = {
      expr = {
        host = read { env = every; } "h" "flat" "flat";
        hostStepped = read { env = every; } "h" "step" "flat";
        ann = read { env = every; } "ann" "flat" "flat";
        bob = read { env = every; } "bob" "flat" "flat";
      };
      expected = {
        host = [
          "H,ann"
          "H,bob"
        ];
        hostStepped = [
          "H,ann"
          "H,bob"
        ];
        ann = [ "A,ann" ];
        bob = [ "H,bob" ];
      };
    };
    # RED (the same): `host` lists `A,ann`.
    test-a-value-set-only-below-is-not-seen = {
      expr = {
        host = read { env.ann = "A"; } "h" "flat" "flat";
        ann = read { env.ann = "A"; } "ann" "flat" "flat";
      };
      expected = {
        host = [ ];
        ann = [ "A,ann" ];
      };
    };
    # Asked at the cluster, reached through a host. RED (the arguments of the innermost entity reached):
    # `below` lists the host's H.
    test-reaching-further-down-does-not-move-the-root = {
      expr = {
        set = read { env = every; } "c" "hop" "wide";
        below = read { env = removeAttrs every [ "c" ]; } "c" "hop" "wide";
        direct = read { env = every; } "c" "wide" "wide";
      };
      expected = {
        set = [
          "C,h,ann"
          "C,h,bob"
        ];
        below = [ ];
        direct = [
          "C,h,ann"
          "C,h,bob"
        ];
      };
    };
    # A value bound at the asking node alone holds below it. RED (main): `unset` is empty, `below` reads A.
    test-a-value-held-by-the-asking-node-holds-below = {
      expr = {
        unset = read { held.env = "T"; } "h" "flat" "flat";
        below = read {
          held.env = "T";
          env.ann = "A";
        } "h" "flat" "flat";
      };
      expected = {
        unset = [
          "T,ann"
          "T,bob"
        ];
        below = [
          "T,ann"
          "T,bob"
        ];
      };
    };
  };
}
