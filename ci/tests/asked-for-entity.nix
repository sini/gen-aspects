# An argument is read at the entity the part was asked for (den-hoag-8g2rn). A part listed at an entity is a
# query rooted there: a fan-out over the entities below gives it another `user`, and moves nothing else. A
# value is looked up from the root upwards along containment, never downwards.
#
# cluster `c` ⊃ host `h` ⊃ users `ann`, `bob`; `dx` is a dot of ann. `flat` reads a user and `env`; `step`
# reaches it through the user level; `wide` reads host, user and `env`; `hop` reaches that through the host
# level; `leaf` reads user, dot and `env`, and `leafHome` `home` too; `down`, `downPlain` and `downHome` reach
# those through the user level, the second one through a static aspect.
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
    dx = "dot";
  };
  parentOf = {
    c = null;
    h = "c";
    ann = "h";
    bob = "h";
    dx = "ann";
  };
  values = [
    "C"
    "H"
    "A"
    "D"
    "T"
  ];
  cnf = {
    keySemantics.classOne.category = "class";
    nodeKinds = {
      cluster = true;
      host = true;
      user = true;
      dot = true;
      guest = true;
      env = false;
      home = false;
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
              leaf = guard [ "user" "dot" "env" ] [ ];
              leafHome = guard [ "user" "dot" "env" "home" ] [ ];
              plain.includes = [ "leaf" ];
              down = guard [ "user" ] [ "leaf" ];
              downPlain = guard [ "user" ] [ "plain" ];
              downHome = guard [ "user" ] [ "leafHome" ];
              besides = guard [ "user" "guest" ] [ ];
            };
          }
        ];
      }
    )).config.aspects;
  argsOf =
    { env, home }:
    n:
    (if env ? ${n} then { env = src env.${n}; } else { })
    // (if home ? ${n} then { home = src home.${n}; } else { });
  containmentOf =
    args:
    builtins.mapAttrs (n: key: {
      inherit key;
      parent = parentOf.${n};
      identity = src n;
      marked = false;
      bindings = argsOf args n;
    }) keyOf;
  chainOf = n: if n == null then [ ] else chainOf parentOf.${n} ++ [ n ];
  nameOf = builtins.listToAttrs (
    map (n: {
      name = src n;
      value = n;
    }) (builtins.attrNames keyOf ++ [ "g" ] ++ values)
  );
  # What `aspect`, reached from `member`, is handed at the node of entity `at`. `held` binds arguments at the
  # node alone; `unsaid` leaves the entity's own arguments out of the node's sources; `beside` looks up a
  # guest `g` that contains the user `gu`.
  read =
    {
      env ? { },
      home ? { },
      held ? { },
      unsaid ? false,
      beside ? false,
    }:
    at: member: aspect:
    let
      guests =
        if beside then
          {
            g = {
              key = "guest";
              parent = null;
              identity = src "g";
              marked = false;
              bindings = { };
            };
          }
        else
          { };
      r =
        aspects.instancesFor cnf tree
          {
            containment = containmentOf { inherit env home; } // guests;
            cuts = { };
            suppliers =
              builtins.listToAttrs (
                map (v: {
                  name = src v;
                  value = {
                    env = v;
                    home = v;
                  };
                }) values
              )
              // builtins.listToAttrs (
                map (n: {
                  name = src n;
                  value.${keyOf.${n}} = n;
                }) (builtins.attrNames keyOf)
              )
              // {
                ${src "g"}.guest = "g";
              };
          }
          {
            n = {
              members = [ member ];
              sources =
                builtins.foldl' (
                  acc: n:
                  acc // { ${keyOf.${n}} = src n; } // (if unsaid then { } else argsOf { inherit env home; } n)
                ) { } (chainOf at)
                // builtins.mapAttrs (_: src) held;
              ${if beside then "lookup" else null}.guest = src "g";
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
    # The entity between the asker and the part sets the value, and is one the part runs for. RED (an entity
    # handed over with its own arguments wherever it declares none itself): `flat` lists `ann,dx,A`. RED (the
    # arguments of the innermost entity reached): `nested`, `nestedPlain` and `unsaid` read A, `mixed` lists
    # ann's home.
    test-a-value-between-the-asker-and-the-part-is-not-seen = {
      expr = {
        flat = read { env.ann = "A"; } "h" "leaf" "leaf";
        nested = read { env.ann = "A"; } "h" "down" "leaf";
        nestedPlain = read { env.ann = "A"; } "h" "downPlain" "leaf";
        mixed = read {
          env.h = "H";
          home.ann = "A";
        } "h" "downHome" "leafHome";
        host = read { env.h = "H"; } "c" "hop" "wide";
        unsaid = read {
          env = removeAttrs every [ "c" ];
          unsaid = true;
        } "h" "down" "leaf";
        deepest = read { env.dx = "D"; } "h" "leaf" "leaf";
        user = read { env.ann = "A"; } "ann" "leaf" "leaf";
        userBelow = read { env.dx = "D"; } "ann" "leaf" "leaf";
      };
      expected = {
        flat = [ ];
        nested = [ ];
        nestedPlain = [ ];
        mixed = [ ];
        host = [ ];
        unsaid = [ "dx,H,ann" ];
        deepest = [ ];
        user = [ "dx,A,ann" ];
        userBelow = [ ];
      };
    };
    # What a node looks up without holding it reaches the entities below too. RED (main): empty.
    test-a-looked-up-entity-holds-below = {
      expr = read { beside = true; } "h" "besides" "besides";
      expected = [
        "g,ann"
        "g,bob"
      ];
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
