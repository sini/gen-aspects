# A MODULE FUNCTION THAT RETURNS A GUARD: the guard is a definition of the aspect, as one written beside the function is, and
# what else the function returns always holds. So each row has a twin, `{ }` and the guard, or, where the function reads the aspect, the answer
# of nixpkgs for the same modules with `mkIf` for the guard. The aspect is `x`, listed by the host `h` and its users `ann` and `bob`; `k` is
# another host, which lists `y`. What a reader has are the marks of all it reaches, sorted; "refused" where it refuses. A host has what
# its users' parts give it too.
{
  aspects,
  genIdentity,
  genMerge,
  ...
}:
let
  inherit (aspects) guard pred;
  inherit (genMerge)
    mkAfter
    mkBefore
    mkForce
    mkIf
    mkMerge
    mkOption
    types
    ;
  src = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
  containment =
    let
      entity = key: parent: n: {
        inherit key parent;
        identity = src n;
        marked = false;
        bindings = { };
      };
    in
    builtins.mapAttrs (n: f: f n) {
      h = entity "host" null;
      k = entity "host" null;
      ann = entity "user" "h";
      bob = entity "user" "h";
    };
  chain =
    n:
    let
      e = containment.${n};
    in
    (if e.parent == null then { } else chain e.parent) // { ${e.key} = e.identity; };
  tried =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "refused";
  marksOf =
    e:
    (
      if e.T or null == null then
        [ ]
      else
        (genMerge.evalModuleTree { } [
          {
            options.marks = mkOption {
              type = types.listOf types.str;
              default = [ ];
            };
          }
          e.T
        ]).config.marks
    )
    ++ builtins.concatMap (x: if builtins.isAttrs x && !(x.__guard or false) then marksOf x else [ ]) (
      e.includes or [ ]
    );
  # `x`: the definitions of it, one for each module that defines it
  run =
    {
      x,
      modules ? [ ],
      more ? { },
      # definitions made from the aspects themselves
      copies ? _: { },
      cuts ? _: { },
      conf ? { },
    }:
    let
      cnf = {
        nodeKinds = [
          "host"
          "user"
        ];
        aspectModules = modules;
        moduleArgs = {
          lib = true;
          config = true;
          options = true;
          name = true;
          helper = true;
        };
        keySemantics.T.category = "class";
      }
      // conf;
      tree =
        (genMerge.evalModuleTree { } (
          [
            { options.aspects = (aspects.mkAspectSchema cnf).mkAspectOption { }; }
            {
              aspects = {
                y = on (m "y");
                z = on (m "z");
              };
            }
            { aspects = more; }
            ({ config, ... }: { aspects = copies config.aspects; })
          ]
          ++ map (d: { aspects.x = d; }) x
        )).config.aspects;
      relation =
        aspects.instancesFor cnf tree
          {
            inherit containment;
            suppliers = builtins.listToAttrs (
              map (n: {
                name = src n;
                value.${containment.${n}.key} = n;
              }) (builtins.attrNames containment)
            );
            cuts = cuts tree;
          }
          (
            builtins.mapAttrs (n: _: {
              members = [ (if n == "k" then "y" else "x") ];
              sources = chain n;
            }) containment
          );
    in
    rec {
      inherit tree;
      at =
        n:
        tried (
          let
            row = relation.byNode.${n};
            outranked = row.outranked.T or { };
          in
          builtins.sort builtins.lessThan (
            # an aspect with no guard is no instance
            (if n == "k" || tree.x.__guard or false then [ ] else marksOf tree.x)
            ++ builtins.concatMap (
              i:
              let
                inherit (row.vertices.${i}) entry;
              in
              marksOf (if outranked ? ${i} then entry // { T = null; } else entry)
            ) (builtins.attrNames row.vertices)
          )
        );
      everyone = builtins.mapAttrs (n: _: at n) containment;
      # the nodes of the graph and what each scope reaches
      graph = {
        inherit (aspects.graphFacts cnf tree) nodes;
        reach = tried (builtins.mapAttrs (_: builtins.mapAttrs (_: builtins.length)) relation.reaches);
      };
    };
  at = n: x: (run { inherit x; }).at n;
  h = at "h";
  withModules = modules: x: (run { inherit modules x; }).at "h";
  m = x: { T.marks = [ x ]; };
  f = body: { lib, ... }: body;
  on = guard (pred.has "host");
  off = guard (pred.eq [ "host" ] "another");
  for = user: guard (pred.eq [ "user" ] user);
  D = {
    description = "D";
  };
  poison = {
    __guard = true;
    condition = throw "read";
    body = throw "read";
  };
  # by the modules mounted into every aspect, an argument made of what the aspect says
  helper = [ ({ config, ... }: { _module.args.helper = config.description; }) ];
  helperOfOptions = [
    (
      { options, ... }:
      {
        _module.args.helper = if options.description.highestPrio < 1000 then "D" else "none";
      }
    )
  ];
  constant = [ { _module.args.helper = "C"; } ];
  twice = module: [
    (f { imports = [ module ]; })
    (f { imports = [ module ]; })
  ];
  closed =
    x:
    (run {
      inherit x;
      conf.closedKeys = true;
    }).at
      "h";
in
{
  flake.tests.returned-guards = {
    test-it-stands-among-the-definitions = {
      expr = builtins.mapAttrs (_: h) {
        alone = [ (f (on (m "g"))) ];
        besideASet = [
          (f (on (m "g")))
          (m "p")
        ];
        besideAGuard = [
          (f (on (m "g")))
          (on (m "q"))
        ];
        besideAForcedClass = [
          (f (on (m "g")))
          { T = mkForce (m "F").T; }
        ];
        forced = [
          (f (on {
            T = mkForce (m "F").T;
          }))
          (m "p")
        ];
        withTheRest = [
          (f (mkMerge [
            (on (m "g"))
            (m "r")
          ]))
          (m "p")
        ];
        ofAnImport = [
          (f { imports = [ (f { config = on (m "g"); }) ]; })
          (m "p")
        ];
        ofAFile = [
          (f { imports = [ ../fixtures/returned-guard.nix ]; })
          (m "p")
        ];
      };
      expected = {
        alone = [ "g" ];
        besideASet = [
          "g"
          "p"
        ];
        besideAGuard = [
          "g"
          "q"
        ];
        besideAForcedClass = [ "F" ];
        forced = [ "F" ];
        withTheRest = [
          "g"
          "p"
          "r"
        ];
        ofAnImport = [
          "g"
          "p"
        ];
        ofAFile = [
          "file"
          "p"
        ];
      };
    };
    test-it-is-decided-for-each-reader = {
      expr =
        let
          a = for "ann" (m "a");
          b = for "bob" { T = mkForce (m "B").T; };
          read = x: (run { inherit x; }).everyone;
          said = read [
            (f a)
            (f b)
            (m "p")
          ];
        in
        {
          inherit (said) ann bob k;
          asItsTwin =
            said == read [
              { }
              a
              b
              (m "p")
            ];
        };
      expected = {
        ann = [
          "a"
          "p"
        ];
        bob = [ "B" ];
        k = [ "y" ];
        asItsTwin = true;
      };
    };
    # A value of the body reads the aspect as the reader has it.
    test-the-body-reads-the-aspect = {
      expr = builtins.mapAttrs (_: h) {
        whatAGuardWrote = [
          ({ config, ... }: on (m "g-${config.description}"))
          (on D)
        ];
        ifAround = [
          ({ config, ... }: mkIf (config.description == "D") (on (m "g")))
          D
          (m "p")
        ];
        ifNotAround = [
          ({ config, ... }: mkIf (config.description != "D") (on (m "no")))
          D
          (m "p")
        ];
        ifAsTheBody = [
          ({ config, ... }: on (mkIf (config.description == "D") (m "g")))
          D
        ];
        ifNotAsTheBody = [
          ({ config, ... }: on (mkIf (config.description != "D") (m "no")))
          D
          (m "p")
        ];
      };
      expected = {
        whatAGuardWrote = [ "g-D" ];
        ifAround = [
          "g"
          "p"
        ];
        ifNotAround = [ "p" ];
        ifAsTheBody = [ "g" ];
        ifNotAsTheBody = [ "p" ];
      };
    };
    # Judge: nixpkgs. An argument that is made of the aspect is the one of the reader, not that of an aspect nobody wrote.
    # A condition that is made of it can't be known before (`asCondition`; tests-error.nix has the text).
    test-other-arguments-are-those-of-the-reader = {
      expr = {
        inTheBody = withModules helper [
          D
          ({ helper, ... }: on (m "g-${helper}"))
        ];
        ifAround = withModules helper [
          D
          (m "p")
          ({ helper, ... }: mkIf (helper == "D") (on (m "g")))
        ];
        ifNotAround = withModules helper [
          D
          (m "p")
          ({ helper, ... }: mkIf (helper != "D") (on (m "no")))
        ];
        ofOptions = withModules helperOfOptions [
          D
          (m "p")
          ({ helper, ... }: mkIf (helper == "D") (on (m "g")))
        ];
        options = h [
          D
          (m "p")
          ({ options, ... }: mkIf (options.description.highestPrio < 1000) (on (m "g")))
        ];
        optionsInTheBody = h [
          D
          (m "p")
          ({ options, ... }: on (m "g-${options.description.value}"))
        ];
        asCondition = withModules helper [
          D
          (m "p")
          ({ helper, ... }: guard (if helper == "D" then pred.has "host" else pred.has "user") (m "g"))
        ];
        constantAsCondition = withModules constant [
          (m "p")
          ({ helper, ... }: guard (if helper == "C" then pred.has "host" else pred.has "user") (m "g"))
        ];
      };
      expected = {
        inTheBody = [ "g-D" ];
        ifAround = [
          "g"
          "p"
        ];
        ifNotAround = [ "p" ];
        ofOptions = [
          "g"
          "p"
        ];
        options = [
          "g"
          "p"
        ];
        optionsInTheBody = [
          "g-D"
          "p"
        ];
        asCondition = "refused";
        constantAsCondition = [
          "g"
          "p"
        ];
      };
    };
    # A gate of closed keys asks the body of a returned guard what it asks of any other.
    test-closed-keys = {
      expr = builtins.mapAttrs (_: closed) rec {
        returned = [ (f (builtins.head twin)) ];
        twin = [
          (on (m "g" // { typo = m "t"; }))
          { }
        ];
        readsTheAspect = [ ({ config, ... }: on (m config.description // { typo = m "t"; })) ];
        off' = [
          (f (off {
            typo = m "t";
          }))
          (m "p")
        ];
        declared = [
          ({ config, ... }: on (m config.description))
          D
        ];
      };
      expected = {
        returned = "refused";
        twin = "refused";
        readsTheAspect = "refused";
        off' = "refused";
        declared = [ "D" ];
      };
    };
    # Judge: nixpkgs, where a module with a `key` is there once in one evaluation.
    test-a-keyed-module-tells-its-guard-once = {
      expr = {
        twoFunctions = h (twice {
          key = "K";
          config = on (m "g");
        });
        besideAGuard = h (
          [ (on (m "q")) ]
          ++ twice {
            key = "K";
            config = on (m "g");
          }
        );
        aSet = h (twice {
          key = "K";
          config = m "g";
        });
        # one of them in an aspect that is carried by its value
        carried =
          let
            one = builtins.head (twice {
              key = "K";
              config = on (m "g");
            });
          in
          (run {
            x = [ one ];
            more.w = one;
            copies = a: { x = a.w; };
          }).at
            "h";
      };
      expected = {
        twoFunctions = [ "g" ];
        besideAGuard = [
          "g"
          "q"
        ];
        aSet = [ "g" ];
        carried = [ "g" ];
      };
    };
    # An order around the guard is one of each key of its body. Around a whole definition it would hide the guard.
    test-an-order-around-it = {
      expr =
        builtins.mapAttrs (_: x: h (x ++ [ (m "p") ])) {
          before = [ (f { config = mkBefore (on (m "g")); }) ];
          after = [ (f { config = mkAfter (on (m "g")); }) ];
          underIf = [ (f { config = mkIf true (mkBefore (on (m "g"))); }) ];
          amongOthers = [
            (f {
              config = mkMerge [
                (mkBefore (on (m "g")))
                (m "r")
              ];
            })
          ];
        }
        // {
          alone = h [ (f { config = mkBefore (on (m "g")); }) ];
        };
      expected =
        let
          v = [
            "g"
            "p"
          ];
        in
        {
          before = v;
          after = v;
          underIf = v;
          amongOthers = v ++ [ "r" ];
          alone = [ "g" ];
        };
    };
    # A guard whose body is a guard is one guard (guard-chain.nix).
    test-a-guard-in-the-guard = {
      expr = builtins.mapAttrs (_: h) {
        alone = [ (f (on (on (m "g")))) ];
        readsTheAspect = [
          ({ config, ... }: on (on (m config.description)))
          D
        ];
        off' = [
          (f (on (off (m "no"))))
          (m "p")
        ];
        # refused without a function too
        aPropertyAsTheBody = [
          (f (on (mkForce (m "no"))))
          (m "p")
        ];
      };
      expected = {
        alone = [ "g" ];
        readsTheAspect = [ "D" ];
        off' = [ "p" ];
        aPropertyAsTheBody = "refused";
      };
    };
    # Judge: the twin `{ }` beside the guard. Off, the aspect is there and its modules write into it, and nothing of the guard is: no
    # class, no aspect of its list, no nested one. `k` does not list the aspect and has nothing of it.
    test-an-aspect-whose-only-guard-is-off =
      let
        body = m "g" // {
          includes = [
            "z"
            (m "inline")
          ];
          sub = m "sub";
        };
        modules = [ ({ name, ... }: { T.marks = mkIf (name == "x") [ "module" ]; }) ];
        said =
          x:
          let
            r = run { inherit modules x; };
          in
          {
            inherit (r) everyone graph;
          };
        twin =
          g:
          said [
            { }
            g
          ];
      in
      {
        expr = {
          off = (said [ (f (off body)) ]).everyone;
          offIsAbsentContent = said [ (f (off body)) ] == twin (off body);
          ann = (said [ (f (for "ann" body)) ]).everyone;
          annIsItsTwin = said [ (f (for "ann" body)) ] == twin (for "ann" body);
          onIsItsTwin = said [ (f (on body)) ] == twin (on body);
          # the control: it can see them
          on = (said [ (f (on body)) ]).everyone;
          listed = (said [ (f (off body)) ]).graph.reach.h or "refused";
        };
        expected = {
          off = {
            h = [ "module" ];
            k = [ "y" ];
            ann = [ "module" ];
            bob = [ "module" ];
          };
          offIsAbsentContent = true;
          ann =
            let
              all = [
                "g"
                "inline"
                "module"
                "z"
              ];
            in
            {
              # through ann
              h = all;
              k = [ "y" ];
              ann = all;
              bob = [ "module" ];
            };
          annIsItsTwin = true;
          onIsItsTwin = true;
          on =
            let
              all = [
                "g"
                "inline"
                "module"
                "z"
              ];
            in
            {
              h = all;
              k = [ "y" ];
              ann = all;
              bob = all;
            };
          listed.x = 1;
        };
      };
    # Switched off it equals `{ }`, and neither its condition nor its body is read.
    test-a-switched-off-guard-is-nothing =
      let
        modules = [ ({ name, ... }: { T.marks = mkIf (name == "x") [ "module" ]; }) ];
        said =
          x:
          let
            r = run { inherit modules x; };
          in
          [
            r.everyone
            r.graph
          ];
      in
      {
        expr = {
          nothing = said [ (f (mkIf false poison)) ] == said [ { } ];
          inAPriority = said [ (f (mkForce (mkIf false poison))) ] == said [ { } ];
          besideAGuard =
            said [
              (on (m "q"))
              (f (mkIf false poison))
            ] == said [
              (on (m "q"))
              { }
            ];
          nested = said [ { sub = f (mkIf false poison); } ] == said [ { sub = { }; } ];
          # the control: what is not off is the guard
          switchedOn =
            said [ (f (mkIf true (for "ann" (m "g")))) ] == said [
              { }
              (for "ann" (m "g"))
            ];
          reads = h [ (f (mkIf true poison)) ];
        };
        expected = {
          nothing = true;
          inAPriority = true;
          besideAGuard = true;
          nested = true;
          switchedOn = true;
          reads = "refused";
        };
      };
    # What a scope cuts is cut in a list that a returned guard writes.
    test-a-cut-reaches-its-list = {
      expr =
        let
          read =
            x:
            (run {
              inherit x;
              cuts = _: { h = [ "z" ]; };
            }).everyone;
          body = m "g" // {
            includes = [
              "y"
              "z"
            ];
          };
        in
        {
          cut = (read [ (f (on body)) ]).h;
          asItsTwin =
            read [ (f (on body)) ] == read [
              { }
              (on body)
            ];
          uncut = h [ (f (on body)) ];
        };
      expected = {
        cut = [
          "g"
          "y"
        ];
        asItsTwin = true;
        uncut = [
          "g"
          "y"
          "z"
        ];
      };
    };
    # A copy of an aspect mounts its functions under the name of the copy. A guard that is on only there was not known where the aspect was
    # declared: it is refused and not left out, and one that is off there is off.
    test-a-copy-has-its-own-name = {
      expr =
        let
          copy =
            there:
            (run {
              x = [ ];
              more.w = mkMerge [
                ({ name, ... }: mkIf (name == there) (on (m "g")))
                (on (m "q"))
              ];
              copies = a: { x = a.w; };
            }).at
              "h";
        in
        {
          onInTheCopy = copy "x";
          offInTheCopy = copy "w";
        };
      expected = {
        onInTheCopy = "refused";
        offInTheCopy = [ "q" ];
      };
    };
    # A copy under a second name, with an edit that is no definition of it: refused where it is read, whatever the edit writes, alone and
    # merged with other definitions. What the refusal tells to write, a definition beside the copy, is served. A copy without an edit,
    # or with one that says nothing, is the aspect.
    test-an-edited-copy-is-refused-and-its-remedy-served =
      let
        edits = {
          class = m "e";
          list.includes = [ "y" ];
          description.description = "E";
          nested.sub = m "e";
          tagged.__tag = m "e";
          meta.meta.tag = "e";
          name.name = "e";
          key.key = "e";
        };
        of =
          f:
          builtins.mapAttrs (
            _: edit:
            (run {
              x = [ ];
              more.w = mkMerge [
                (m "p")
                (
                  { lib, ... }:
                  mkMerge [
                    (on (m "g"))
                    (m "r")
                  ]
                )
              ];
              copies = a: {
                v = f a.w edit;
                x = a.v;
              };
            }).at
              "h"
          );
        rest = [
          "g"
          "p"
          "r"
        ];
      in
      {
        expr = {
          edited = of (w: edit: w // edit) edits;
          merged = of (
            w: edit:
            mkMerge [
              (w // edit)
              (m "q")
            ]
          ) edits;
          # a copy of a merge in which one stands, merged again
          again = builtins.mapAttrs (
            _: edit:
            (run {
              x = [ (m "s") ];
              more.w = { lib, ... }: on (m "g");
              copies = a: {
                v = mkMerge [
                  (a.w // edit)
                  (m "q")
                ];
                x = a.v;
              };
            }).at
              "h"
          ) edits;
          remedy = of (
            w: edit:
            mkMerge [
              w
              edit
            ]
          ) edits;
          same = of (w: edit: w // edit) {
            no = { };
            empty.includes = [ ];
          };
        };
        expected = {
          edited = builtins.mapAttrs (_: _: "refused") edits;
          merged = builtins.mapAttrs (_: _: "refused") edits;
          again = builtins.mapAttrs (_: _: "refused") edits;
          remedy = builtins.mapAttrs (_: _: rest) edits // {
            class = [ "e" ] ++ rest;
            list = rest ++ [ "y" ];
          };
          same = {
            no = rest;
            empty = rest;
          };
        };
      };
    # Ways by which an edited copy is not placed under a second name: inside a copy of its plain parent, returned by a module function,
    # and as a copy of a copy whose `meta` was written over. Each beside the same without an edit.
    test-an-edited-copy-by-other-ways =
      let
        f' =
          { lib, ... }:
          mkMerge [
            (on (m "g"))
            (m "r")
          ];
        read =
          copies:
          (run {
            x = [ ];
            more = {
              box = m "box" // {
                kid = f';
              };
              fn = mkMerge [
                (m "p")
                f'
              ];
              hand = mkMerge [
                (m "p")
                (on (m "g"))
              ];
              one = on (m "g");
            };
            inherit copies;
          }).at
            "h";
        inParent =
          edit:
          read (a: {
            ed = a.box // {
              kid = a.box.kid // edit a.box.kid;
            };
            x = on { includes = [ "ed/kid" ]; };
          });
        returned =
          of: edit:
          read (a: {
            x = f (a.${of} // edit);
          });
        mergedAgain =
          edit:
          read (a: {
            v = a.fn // edit;
            x = mkMerge [
              a.v
              (m "n")
            ];
          });
      in
      {
        expr = {
          inParent = builtins.mapAttrs (_: inParent) {
            none = _: { };
            description = _: { description = "e"; };
            nested = _: { sub = m "e"; };
            meta = k: {
              meta = k.meta // {
                tag = "e";
              };
            };
          };
          returned = {
            none = returned "fn" { };
            meta = returned "fn" { meta.tag = "e"; };
          };
          returnedByHand = {
            none = returned "hand" { };
            class = returned "hand" (m "e");
            description = returned "hand" { description = "e"; };
            one = returned "one" (m "e");
            oneNone = returned "one" { };
          };
          mergedAgain = {
            none = mergedAgain { };
            meta = mergedAgain { meta = { }; };
          };
        };
        expected = {
          inParent = {
            none = [
              "g"
              "r"
            ];
            description = "refused";
            nested = "refused";
            meta = "refused";
          };
          # one with module functions of its own is refused without an edit too
          returned = {
            none = "refused";
            meta = "refused";
          };
          returnedByHand = {
            none = [
              "g"
              "p"
            ];
            class = "refused";
            description = "refused";
            one = "refused";
            oneNone = [ "g" ];
          };
          mergedAgain = {
            none = [
              "g"
              "n"
              "p"
              "r"
            ];
            meta = "refused";
          };
        };
      };
    # A module function that throws, or whose form hangs on the aspect, can't say where nobody reads the aspect whether it returns a guard. The
    # graph and the other definitions are there without it, and who reads the aspect is refused: no guard is left out.
    test-a-function-that-cannot-be-told-leaves-the-graph = {
      expr =
        let
          said =
            x:
            let
              r = run { inherit x; };
            in
            {
              nodes = builtins.elem "x" r.graph.nodes;
              # the condition of the guard beside it
              beside = tried (builtins.any (p: p.kind == "record" && p.guard ? condition) r.tree.x.fragments);
              read = r.at "h";
            };
        in
        builtins.mapAttrs
          (
            _: f:
            said [
              (on (m "g"))
              f
            ]
          )
          {
            throws = { lib, ... }: throw "applied";
            throwsBesideAGuard =
              { lib, ... }:
              mkMerge [
                (throw "applied")
                (on (m "r"))
              ];
            hangsOnTheAspect = { config, ... }: if config.description == "D" then on (m "r") else { };
          };
      expected =
        let
          v = {
            nodes = true;
            beside = true;
            read = "refused";
          };
        in
        {
          throws = v;
          throwsBesideAGuard = v;
          hangsOnTheAspect = v;
        };
    };
    # A PRESENT LIMIT: in a list, where the function's own definition and its guard would be one element. The way out is an aspect of
    # its own, listed by name: nixpkgs' answer for the function in the list, also off and beside what else it returns. The guard itself is
    # that answer only where no module writes into the element (`itselfOff` has nothing of the module).
    test-present-limit-in-a-list = {
      expr =
        let
          modules = [
            ({ name, ... }: { T.marks = mkIf (name != "x" && name != "y" && name != "z") [ "module" ]; })
          ];
          read =
            e: more:
            (run {
              inherit modules more;
              x = [ (m "p" // { includes = [ e ]; }) ];
            }).at
              "h";
          named = body: read "extra" { extra = f body; };
          rest = mkMerge [
            (m "r")
            (on { T = mkForce (m "F").T; })
          ];
        in
        {
          returned = read (f (on (m "g"))) { };
          aSet = read (f (m "g")) { };
          named = named (on (m "g"));
          namedOff = named (off (m "g"));
          namedWithTheRest = named rest;
          itself = read (on (m "g")) { };
          itselfOff = read (off (m "g")) { };
        };
      expected =
        let
          v = [
            "g"
            "module"
            "p"
          ];
        in
        {
          returned = "refused";
          aSet = v;
          named = v;
          namedOff = [
            "module"
            "p"
          ];
          namedWithTheRest = [
            "F"
            "p"
          ];
          itself = v;
          itselfOff = [ "p" ];
        };
    };
  };
}
