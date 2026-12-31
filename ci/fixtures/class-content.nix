# What each asking node's class content evaluates to, over functions written at a class key inside an
# instance (`ci/tests/class-module-argument.nix`, and the messages in `ci/tests-error.nix`).
#
# cluster `c` ⊃ host `h` ⊃ users `ann`, `bob`. A cell lists aspects at some of them; `content` gives, per node, the
# configuration of the class modules every instance reached there holds, in one evaluation under the cell's
# `specialArgs` and beside its `modules`.
{
  aspects,
  genAlgebra,
  genIdentity,
  genMerge,
  mkSchemaEval,
}:
let
  T = genAlgebra.term genIdentity.hashIdentity;
  src = kind: n: genIdentity.hashIdentity kind [ "name" ] (_: n);
  baseKeys = {
    c = "cluster";
    h = "host";
    ann = "user";
    bob = "user";
  };
  baseParents = {
    c = null;
    h = "c";
    ann = "h";
    bob = "h";
  };
  listOf = genMerge.mkOption {
    type = genMerge.types.listOf genMerge.types.str;
    default = [ ];
  };
in
{
  # a function written at a class key, as the door hands it on (`closure-door.nix`)
  atClass = fn: {
    writtenAtClassKey = "classOne";
    inherit fn;
  };
  run =
    {
      # the functions, by aspect name
      fns,
      at ? [
        "h"
        "ann"
        "bob"
      ],
      members ? [ "part" ],
      membersAt ? (_: members),
      definitions ? (nodes: [ nodes ]),
      # the argument `env`, by the entity that declares it
      env ? { },
      # the argument `class`, likewise
      class ? { },
      # what an entity supplies under its key, by its name
      valueOf ? (n: n),
      # entries of `suppliers` that no node reads from
      others ? { },
      specialArgs ? { },
      modules ? [ ],
      extraNodes ? { },
      nodeKinds ? {
        cluster = true;
        host = true;
        user = true;
        guest = true;
        env = false;
      },
    }:
    let
      keyOf = baseKeys // builtins.mapAttrs (_: node: node.key) extraNodes;
      parentOf = baseParents // builtins.mapAttrs (_: node: node.parent) extraNodes;
      chainOf = n: if n == null then [ ] else chainOf parentOf.${n} ++ [ n ];
      door = import ./closure-door.nix { inherit aspects T; } fns;
      cnf = {
        keySemantics.classOne.category = "class";
        inherit nodeKinds;
        inherit (door) ref;
      };
      tree =
        (mkSchemaEval (
          cnf // { modules = map (value: { config.aspects = value; }) (definitions door.nodes); }
        )).config.aspects;
      bindingsOf =
        n:
        (if env ? ${n} then { env = src "argument" env.${n}; } else { })
        // (if class ? ${n} then { class = src "class" class.${n}; } else { });
      relation =
        aspects.instancesFor cnf tree
          {
            containment = builtins.mapAttrs (n: key: {
              inherit key;
              parent = parentOf.${n};
              identity = src "entity" n;
              marked = false;
              bindings = bindingsOf n;
            }) keyOf;
            cuts = { };
            suppliers =
              builtins.listToAttrs (
                map (n: {
                  name = src "entity" n;
                  value.${keyOf.${n}} = valueOf n;
                }) (builtins.attrNames keyOf)
                ++ map (v: {
                  name = src "argument" v;
                  value.env = v;
                }) (builtins.attrValues env)
                ++ map (v: {
                  name = src "class" v;
                  value.class = v;
                }) (builtins.attrValues class)
              )
              // others;
          }
          (
            builtins.listToAttrs (
              map (name: {
                inherit name;
                value = {
                  members = membersAt name;
                  sources = builtins.foldl' (acc: x: acc // { ${keyOf.${x}} = src "entity" x; } // bindingsOf x) { } (
                    chainOf name
                  );
                };
              }) at
            )
          );
      reachedAt =
        n:
        map (x: x.key) (
          builtins.genericClosure {
            startSet = map (key: { inherit key; }) (
              builtins.concatLists (builtins.attrValues relation.reaches.${n})
            );
            operator =
              x:
              map (key: { inherit key; }) (
                builtins.concatLists (builtins.attrValues relation.nestedAt.${n}.${x.key})
              );
          }
        );
      classesOf =
        e:
        if builtins.isString e || (e.__guard or false) == true then
          [ ]
        else
          (if (e.classOne or null) == null then [ ] else [ e.classOne ])
          ++ builtins.concatMap classesOf (e.includes or [ ]);
      contentAt =
        n:
        (genMerge.evalModuleTree { inherit specialArgs; } (
          [
            {
              options.marks = listOf;
              options.other = listOf;
            }
          ]
          ++ modules
          ++ builtins.concatMap (id: classesOf relation.vertices.${id}.entry) (reachedAt n)
        )).config;
      perNode =
        f:
        builtins.listToAttrs (
          map (name: {
            inherit name;
            value = f name;
          }) at
        );
    in
    {
      inherit relation;
      content = perNode contentAt;
      # the instances of a part that take `argument`, per node
      taking =
        argument:
        perNode (n: builtins.filter (id: relation.vertices.${id}.formals ? ${argument}) (reachedAt n));
    };
}
