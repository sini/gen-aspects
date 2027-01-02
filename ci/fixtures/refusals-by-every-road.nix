# WHAT AN ASPECT REFUSES, AND WHETHER IT REFUSES IT BY EVERY ROAD. One wrong program is written in a plain definition, which is
# its twin, and the same words by each other road into an aspect: in a guard, in a module function, and beside others. The
# twin decides what is right. A road on which the twin's refusal is missing loses content in silence.
#
# TO ADD A ROAD: one line in `roads`. `write` makes the definitions of `x` from the words of a program, `also` names the
# marks that the other definitions add. `twin`, `at` and `cnf` are for a road with a twin, a place or a gate of its own.
# TO ADD A PROGRAM: one line in `programs`. It holds the good content `r` beside what is wrong, unless it says `alone`.
# The cells (ci/tests/refusals-by-every-road.nix) hold for each gate and road the programs that do not answer as the twin.
# A program that ends an evaluation uncatchably by any road has no place here: one such row takes all others with it.
{
  aspects,
  mkSchemaEval,
  genMerge,
  genAlgebra,
  genIdentity,
  ...
}:
let
  inherit (aspects) guard pred;
  inherit (genMerge)
    mkForce
    mkIf
    mkMerge
    mkOption
    types
    ;
  inherit (builtins) attrNames mapAttrs;
  t = (genAlgebra.term genIdentity.hashIdentity).term;
  m = x: { T.marks = [ x ]; };
  on = guard (pred.has "desk");
  # holds for the pen of desk `d`, which reads nothing itself
  below = guard (pred.has "pen");
  off = guard (pred.eq [ "desk" ] "another");
  f = v: { lib, ... }: v;
  # A COPY of the aspect `s`, which says `s`, with the words of a program written on it.
  # Words that are no set of keys can't be written on a copy, so they stand as they are.
  plainSet = w: builtins.isAttrs w && !(w ? _type) && !(w ? __functor);
  onCopy = w: if plainSet w then { __with = a: a.s // w; } else w;
  drv = {
    type = "derivation";
    outPath = "/x";
    name = "d";
    drvPath = "/y";
  };
  typo.X.marks = [ "lost" ];

  gates = {
    open = { };
    closed.closedKeys = true;
    recursive = {
      closedKeys = true;
      recursiveClosed = true;
    };
  };

  roads = {
    plain = {
      write = w: [ w ];
    };
    guard = {
      write = w: [ (on w) ];
    };
    function = {
      write = w: [ (f w) ];
    };
    function-beside-a-set = {
      write = w: [
        (m "p")
        (f w)
      ];
      also = [ "p" ];
    };
    set-beside-a-guard = {
      write = w: [
        (on (m "G"))
        w
      ];
      also = [ "G" ];
    };
    function-beside-a-guard = {
      write = w: [
        (on (m "G"))
        (f w)
      ];
      also = [ "G" ];
    };
    function-beside-a-guard-that-is-off = {
      write = w: [
        (off (m "G"))
        (f w)
      ];
    };
    two-functions-beside-a-guard = {
      write = w: [
        (on (m "G"))
        (f (m "s"))
        (f w)
      ];
      also = [
        "G"
        "s"
      ];
    };
    function-beside-a-guard-for-those-below = {
      write = w: [
        (below (m "G"))
        (f w)
      ];
      also = [ "G" ];
    };
    function-and-set-beside-a-guard = {
      write = w: [
        (m "p")
        (on (m "G"))
        (f w)
      ];
      also = [
        "G"
        "p"
      ];
    };
    function-of-config-beside-a-guard = {
      write = w: [
        (on (m "G"))
        ({ config, ... }: w // { description = config.name; })
      ];
      also = [ "G" ];
      twin = w: [ (w // { description = "x"; }) ];
    };
    function-with-properties-beside-a-guard = {
      write = w: [
        (on (m "G"))
        (f (mkMerge [
          (mkIf true w)
          (mkIf false (m "off"))
        ]))
      ];
      also = [ "G" ];
    };
    function-with-config-beside-a-guard = {
      write = w: [
        (on (m "G"))
        (f { config = w; })
      ];
      also = [ "G" ];
    };
    function-with-an-import-beside-a-guard = {
      write = w: [
        (on (m "G"))
        (f { imports = [ (f w) ]; })
      ];
      also = [ "G" ];
    };
    # A copy by value: what is written on it is judged as in a definition. In a list: ci/tests/closed-keys-in-includes.nix.
    copy = {
      write = w: [ (onCopy w) ];
    };
    copy-forced = {
      write = w: [ (if plainSet w then { __with = a: mkForce (a.s // w); } else w) ];
    };
    copy-of-a-copy = {
      write = w: [ (if plainSet w then { __with = a: (a.s // { description = "c"; }) // w; } else w) ];
    };
    copy-beside-a-guard = {
      write = w: [
        (on (m "G"))
        (onCopy w)
      ];
      also = [
        "G"
      ];
    };
    copy-and-function-beside-a-guard = {
      write = w: [
        (on (m "G"))
        (f (m "f"))
        (onCopy w)
      ];
      also = [
        "G"
        "f"
      ];
    };
    nested-set-beside-a-guard = {
      write = w: [
        {
          kid = mkMerge [
            (on (m "G"))
            w
          ];
        }
      ];
      twin = w: [ { kid = w; } ];
      also = [ "G" ];
      at = [ "kid" ];
      cnf.freeformKeys = [ "kid" ];
    };
    nested-function-beside-a-guard = {
      write = w: [
        {
          kid = mkMerge [
            (on (m "G"))
            (f w)
          ];
        }
      ];
      twin = w: [ { kid = w; } ];
      also = [ "G" ];
      at = [ "kid" ];
      cnf.freeformKeys = [ "kid" ];
    };
  };

  written = {
    # what is right
    good = { };
    good-nested.foo = m "k";
    # an undeclared key, at each depth and of each form
    class = typo;
    class-below.foo = typo;
    class-if.X = mkIf true typo.X;
    class-if-not.X = mkIf false typo.X;
    class-forced.X = mkForce typo.X;
    includes-misspelt.include = [ "y" ];
    number.foo = 3;
    string.foo = "s";
    list.foo = [ 1 ];
    null.foo = null;
    leaf.foo.bar = 3;
    leaf-null.foo.bar = null;
    leaf-deep.foo.bar.baz = "s";
    context-function.foo = { desk, ... }: m "k";
    context-function-below.foo.bar = { desk, ... }: m "k";
    module-function.foo = { config, ... }: m "k";
    module-function-typo.foo = { config, ... }: typo;
    functor.foo.__functor = _: { desk, ... }: m "k";
    throws.foo = throw "a nested aspect that throws";
    throws-below.foo.bar = throw "a nested aspect that throws";
    throws-beside-a-leaf.foo = {
      X.marks = [ "lost" ];
      other = throw "a nested aspect that throws";
    };
    function-throws.foo = { config, ... }: throw "a nested aspect that throws";
    set-if-odd = mkMerge [
      (m "r")
      (mkIf "no boolean" typo)
    ];
    set-if-not = mkMerge [
      (m "r")
      (mkIf false typo)
    ];
    derivation.foo = drv;
    derivation-below.foo.bar = drv;
    refusal-value.foo.left = {
      code = "c";
      witness = { };
    };
    nested-guard.foo = on (m "k");
    nested-guard-typo.foo = on typo;
    nested-description.foo.description = 3;
    nested-includes.foo.includes = "y";
    underscored.__foo = 3;
    # a class
    class-string.U = "s";
    class-number.U = 3;
    class-list.U = [ { marks = [ "l" ]; } ];
    class-null.U = null;
    class-wrong-type.U.marks = 3;
    class-wrong-option.U.nothing = 3;
    class-context-function.U = { desk, ... }: { marks = [ desk ]; };
    class-module-function.U = { config, ... }: { marks = [ "c" ]; };
    class-conflict.T = mkForce 3;
    # the list
    list-string.includes = "y";
    list-set.includes = { };
    list-number.includes = [ 3 ];
    list-null.includes = [ null ];
    list-unknown.includes = [ "nope" ];
    list-typo.includes = [ typo ];
    list-number-at-key.includes = [ { foo = 3; } ];
    list-function-typo.includes = [ (f typo) ];
    list-context-function.includes = [ ({ desk, ... }: m "k") ];
    list-module-function.includes = [ (f (m "k")) ];
    list-if.includes = [ (mkIf true (m "k")) ];
    list-guard-typo.includes = [ (on typo) ];
    list-derivation.includes = [ drv ];
    list-in-list.includes = [ [ "y" ] ];
    # the other declared keys
    description.description = 3;
    name.name = 3;
    meta.meta = 3;
    key.key = "k";
    id.id_hash = "k";
    option.opt = "s";
    facet.fac = 3;
    facet-element.fac = [ 3 ];
    channel-function.chan = { desk, ... }: 3;
    cut-unknown.cutk = [ "nope" ];
    cut-number.cutk = 3;
    fields-of-a-guard.condition = 3;
    context-term.U.marks = [ (t.readCtx "nope" [ ]) ];
  };
  programs = mapAttrs (_: w: if w ? T || w ? _type then w else m "r" // w) written;

  src = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
  entities = {
    d.key = "desk";
    o.key = "desk";
    p = {
      key = "pen";
      parent = "d";
    };
  };
  sort = builtins.sort builtins.lessThan;
  caught =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "refused";
  classMarks =
    c:
    if c == null then
      [ ]
    else
      (genMerge.evalModuleTree { } [
        {
          options.marks = mkOption {
            type = types.listOf types.str;
            default = [ ];
          };
        }
        c
      ]).config.marks;
  # what desk `d` has of `x`, or of the aspect `at` in it, where `o` has `y` alone; `graph`: the nodes of the tree
  reading =
    gate: road: defs:
    let
      cnf = {
        nodeKinds = [
          "desk"
          "pen"
        ];
        fixtureKeySemantics = { };
        aspectModules = [
          {
            options.opt = mkOption {
              type = types.int;
              default = 1;
            };
          }
        ];
        keySemantics = {
          T.category = "class";
          U.category = "class";
          chan.category = "channel";
          cutk.category = "cut";
          fac = {
            category = "facet";
            option = mkOption {
              type = types.listOf types.str;
              default = [ ];
            };
          };
        };
      }
      // gates.${gate}
      // road.cnf or { };
      values =
        (mkSchemaEval (
          cnf
          // {
            modules =
              map (
                x:
                if x ? __with then
                  { config, ... }: { config.aspects.x = x.__with config.aspects; }
                else
                  { config.aspects.x = x; }
              ) defs
              ++ [
                {
                  config.aspects = {
                    y = m "y";
                    s = m "s";
                  };
                }
              ];
          }
        )).config.aspects;
      lib = removeAttrs cnf [ "fixtureKeySemantics" ];
      facts = aspects.graphFacts lib values;
      node = builtins.concatStringsSep "/" ([ "x" ] ++ road.at or [ ]);
      members = {
        d = [ node ];
        o = [ "y" ];
      };
      relation =
        aspects.instancesFor lib values
          {
            suppliers = builtins.listToAttrs (
              map (n: {
                name = src n;
                value.${entities.${n}.key} = n;
              }) (attrNames entities)
            );
            containment = mapAttrs (n: e: {
              inherit (e) key;
              parent = e.parent or null;
              identity = src n;
              marked = false;
              bindings = { };
            }) entities;
            cuts = { };
          }
          (
            mapAttrs (n: members: {
              inherit members;
              sources.desk = src n;
            }) members
          );
      # A plain aspect is no instance: it stands in the tree, for everybody.
      entries =
        n:
        builtins.concatMap (
          k:
          let
            v = builtins.foldl' (v: p: v.${p}) values (pathOf k);
          in
          if v.__guard or false then [ ] else [ v ]
        ) members.${n}
        ++ map (v: v.entry) (builtins.attrValues relation.byNode.${n}.vertices);
      pathOf = k: if k == "y" then [ k ] else [ "x" ] ++ road.at or [ ];
      marksOf = k: e: classMarks (e.${k} or null);
    in
    {
      inherit
        values
        relation
        facts
        entries
        ;
      said = n: builtins.seq facts.nodeIdOf (sort (builtins.concatMap (marksOf "T") (entries n)));
      graph = attrNames facts.nodeIdOf;
    };
in
{
  inherit
    gates
    roads
    programs
    reading
    caught
    sort
    ;
}
