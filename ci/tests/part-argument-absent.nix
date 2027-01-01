# A function of `class` or `tags` that nobody supplies is refused by name, however it is written.
#
# The two names are this library's own: a framework that declares its coordinates never said that nobody has
# them. So the absence of one is no answer (ADR-0019) while no supplier holds it, and FALSE once one does. A name of
# the framework's stays as it was: absent, it is FALSE, and the function is for nobody.
#
# Cluster `c` ⊃ host `h` ⊃ users `ann`, `bob` (`ci/fixtures/class-content.nix`). A cell reads what a delivery
# reads: the marks a node receives, or "refused" where the relation neither lists nor declines a reach. Each
# program is read from the relation's fleet maps and from the node's own row, which must answer alike.
{
  aspects,
  genAlgebra,
  genIdentity,
  genMerge,
  mkSchemaEval,
  ...
}:
let
  inherit
    (import ../fixtures/class-content.nix {
      inherit
        aspects
        genAlgebra
        genIdentity
        genMerge
        mkSchemaEval
        ;
    })
    atClass
    run
    ;
  inherit (aspects) guard;
  inherit (aspects.pred)
    all
    any
    eq
    has
    not
    ;
  mark = s: { classOne.marks = [ s ]; };
  with' = o: includes: o // { inherit includes; };
  attempt =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "refused";
  # Whether the relation left a reach of `n` without a decision, at the node or inside an instance.
  openAt =
    relation: n:
    let
      inside =
        id:
        let
          edges = relation.nestedAt.${n}.${id};
          decided = a: edges ? ${a} || builtins.elem a relation.declined.nestedAt.${n}.${id};
          own = builtins.head relation.instantiates.${id};
          open =
            e:
            if builtins.isString e then
              !(decided e)
            else if (e.__guard or false) == true then
              !(decided own)
            else
              builtins.any open (e.includes or [ ]);
        in
        builtins.any open (relation.vertices.${id}.entry.includes or [ ])
        || builtins.any inside (builtins.concatLists (builtins.attrValues edges));
    in
    relation.reaches.${n} == { } && relation.declined.reaches.${n} == [ ]
    || builtins.any inside (builtins.concatLists (builtins.attrValues relation.reaches.${n}));
  # The relation as the row of `n` states it.
  rowOf =
    relation: n:
    let
      row = relation.byNode.${n};
      at = builtins.mapAttrs (_: v: { ${n} = v; });
    in
    row
    // at { inherit (row) reaches nestedAt; }
    // {
      declined = at row.declined;
      undecided = at row.undecided;
    };
  alike =
    whole: row: f:
    if whole == row then f whole else "the two readings differ";
  received =
    program:
    let
      r = run ({ at = [ "h" ]; } // program);
    in
    builtins.mapAttrs (
      n: c:
      alike (openAt r.relation n) (openAt (rowOf r.relation n) n) (
        open: if open then "refused" else attempt (builtins.sort builtins.lessThan c.marks)
      )
    ) r.content;
  whys =
    program:
    let
      inherit (run ({ at = [ "h" ]; } // program)) relation;
      said =
        r:
        builtins.attrValues r.undecided.reaches.h
        ++ builtins.concatMap builtins.attrValues (builtins.attrValues r.undecided.nestedAt.h);
    in
    alike (said relation) (said (rowOf relation "h")) (texts: texts);

  # every way to write one function, each a program
  spellings = f: {
    inline.fns.part = { host, ... }: with' { } [ f ];
    besideStatic.fns.part = { host, ... }: with' (mark "s") [ f ];
    inContent.fns.part = { host, ... }: with' { } [ (with' (mark "s") [ f ]) ];
    twoLevels.fns.part = { host, ... }: with' { } [ ({ user, ... }: with' { } [ f ]) ];
    named.fns = {
      part = { host, ... }: with' { } [ "low" ];
      low = f;
    };
    namedDefinitions = {
      fns = {
        part = { host, ... }: with' { } [ "low" ];
        other = { host, ... }: mark "s";
        low = f;
      };
      definitions = nodes: [
        {
          inherit (nodes) part;
          low = nodes.other;
        }
        { inherit (nodes) low; }
      ];
    };
    bare = {
      fns.low = f;
      members = [ "low" ];
    };
    placed = {
      fns.low = f;
      definitions = nodes: [ { top.includes = [ nodes.low ]; } ];
      members = [ "top" ];
    };
    definitions = {
      fns = {
        other = { host, ... }: mark "s";
        low = f;
      };
      definitions = nodes: [
        { low = nodes.other; }
        { inherit (nodes) low; }
      ];
      members = [ "low" ];
    };
  };
  table = x: f: builtins.mapAttrs (_: p: (received (p // x)).h) (spellings f);
  # What the spellings give where the function says nothing, or says `m` at every tuple it is read at: two for
  # the one below two users.
  nothing = {
    inline = [ ];
    besideStatic = [ "s" ];
    inContent = [ "s" ];
    twoLevels = [ ];
    named = [ ];
    namedDefinitions = [ "s" ];
    bare = [ ];
    placed = [ ];
    definitions = [ "s" ];
  };
  says =
    m:
    builtins.mapAttrs (_: ms: [ m ] ++ ms) nothing
    // {
      twoLevels = [
        m
        m
      ];
    };
  refused = builtins.mapAttrs (_: _: "refused") nothing;

  ofClass = { class, ... }: mark "c-${class}";
  ofTags = { tags, ... }: mark "tags";
  ofUserAndClass = { user, class, ... }: mark "${user}-${class}";
  # a comparison nobody may read: the host's own `bad` throws
  cold = eq [
    "host"
    "bad"
  ] "x";
  # one aspect under a written condition; `body` takes the door's nodes
  guarded = condition: body: {
    fns.low = ofClass;
    definitions = nodes: [ { low = guard condition (body nodes); } ];
    members = [ "low" ];
    valueOf = n: if n == "h" then { bad = throw "cold"; } else n;
  };
  # another entity of the fleet holds a `class`, and no node reads it
  elsewhere.others."elsewhere:${builtins.hashString "sha256" "x"}".class = "x";
in
{
  flake.tests.retained-class-function =
    let
      inherit (genMerge)
        mkForce
        mkDefault
        mkOverride
        mkMerge
        mkIf
        ;
      lists = {
        force = mkForce;
        strong = mkOverride 75;
        mergedForce = xs: mkMerge [ (mkIf true (mkForce xs)) ];
        default = mkDefault;
        weak = mkOverride 120;
        conditionalDefault = xs: mkIf true (mkMerge [ (mkDefault xs) ]);
        equal = mkOverride 100;
      };
      classes = {
        plain = x: x;
        conditional = mkIf true;
        merge = x: mkMerge [ x ];
      };
      # The loader retains the lift beside the list and leaves the empty class value under its wrapper.
      read =
        list: class:
        let
          r = received {
            at = [ "ann" ];
            fns = {
              shared = { host, ... }: { classOne.marks = [ "shared" ]; };
              listed = { user, ... }: { classOne.marks = [ "list-${user}" ]; };
              lifted = { user, ... }: {
                classOne =
                  if class == "conditional" then
                    mkIf true { marks = [ "class-${user}" ]; }
                  else
                    { marks = [ "class-${user}" ]; };
              };
            };
            definitions = nodes: [
              {
                part = {
                  classOne = classes.${class} { };
                  includes = genMerge.liftedMerge true (list [ nodes.listed ]) [
                    (nodes.lifted // { writtenAtClassKey = "classOne"; })
                  ];
                };
              }
              { part = nodes.shared; }
            ];
          };
        in
        r.ann;
      cell = priority: class: {
        name = "test-${priority}-${class}";
        value = {
          expr = read lists.${priority} class;
          expected = [
            "class-ann"
            "list-ann"
            "shared"
          ];
        };
      };
    in
    builtins.listToAttrs (
      builtins.concatMap (priority: map (cell priority) (builtins.attrNames classes)) (
        builtins.attrNames lists
      )
    );

  flake.tests.part-argument-absent = {
    test-retained-class-with-and-without-a-list =
      let
        ask =
          forced:
          received {
            at = [
              "ann"
              "bob"
            ];
            fns.shared = { user, ... }: mark user;
            fns.lifted = atClass ({ guest, ... }: { marks = [ guest ]; });
            extraNodes.bound = {
              key = "guest";
              parent = "ann";
            };
            definitions =
              nodes:
              [
                {
                  part.includes = genMerge.liftedMerge forced (if forced then genMerge.mkForce [ ] else [ ]) [
                    (nodes.lifted // (if forced then { } else { writtenAlone = true; }))
                  ];
                }
                { part = nodes.shared; }
              ]
              ++ (if forced then [ { part.includes = [ (throw "losing list element") ]; } ] else [ ]);
          };
        expected = {
          ann = [
            "ann"
            "bound"
          ];
          bob = [ "bob" ];
        };
      in
      {
        expr = map ask [
          false
          true
        ];
        expected = [
          expected
          expected
        ];
      };

    # RED (absent under a declared set is FALSE, whosever name it is): every row reads as `nothing`, the
    # static marks beside the function delivered and the function lost.
    test-a-name-of-the-library-nobody-supplies-is-refused = {
      expr = {
        class = table { } ofClass;
        tags = table { } ofTags;
        beside = table { } ofUserAndClass;
        # the same where the framework declares a list of names, and where it declares none
        aList = table {
          nodeKinds = [
            "cluster"
            "host"
            "user"
            "env"
          ];
        } ofClass;
        noDeclaration = table { nodeKinds = null; } ofClass;
      };
      expected = {
        class = refused;
        tags = refused;
        beside = refused;
        aList = refused;
        noDeclaration = refused;
      };
    };
    # RED (refused wherever it is absent): `elsewhere`. Bound at the host, it is served.
    test-a-name-some-supplier-holds-is-answered = {
      expr = {
        elsewhere = table elsewhere ofClass;
        held = table { class.h = "x"; } ofClass;
      };
      expected = {
        elsewhere = nothing;
        held = says "c-x";
      };
    };
    # A name of the framework's that nobody supplies: for nobody. RED (one rule for every name): refused.
    test-a-name-of-the-framework-nobody-supplies-gives-nothing = {
      expr = table { } ({ env, ... }: mark "e-${env}");
      expected = nothing;
    };
    # A framework that declares `class` or `tags` makes that name its own, marked or listed, and the other
    # stays the library's. RED (the name judged by its spelling): every `own` row is refused.
    test-a-framework-that-declares-the-name-owns-it =
      let
        kinds = {
          cluster = true;
          host = true;
          user = true;
        };
        declaring = name: {
          marked = kinds // {
            ${name} = false;
          };
          listed = builtins.attrNames kinds ++ [ name ];
        };
        read = f: builtins.mapAttrs (_: nodeKinds: table { inherit nodeKinds; } f);
      in
      {
        expr = {
          class = {
            own = read ofClass (declaring "class");
            other = read ofTags (declaring "class");
          };
          tags = {
            own = read ofTags (declaring "tags");
            other = read ofClass (declaring "tags");
          };
        };
        expected =
          let
            both = {
              own = {
                marked = nothing;
                listed = nothing;
              };
              other = {
                marked = refused;
                listed = refused;
              };
            };
          in
          {
            class = both;
            tags = both;
          };
      };
    test-a-name-with-a-default-is-served = {
      expr = table { } (
        {
          class ? "none",
          ...
        }:
        mark "c-${class}"
      );
      expected = says "c-none";
    };
    # A written condition asks whether the name is there, and is answered as for any absent name: no function
    # requires `class`. It reads no operand after the one that settled it. RED (the condition tried again as if
    # `class` were held): `contradiction` and `beforeAField` throw "cold", `held` is refused.
    test-a-question-about-the-name-is-answered = {
      expr = builtins.mapAttrs (_: condition: received (guarded condition (_: mark "g"))) {
        held = has "class";
        notHeld = not (has "class");
        test = aspects.pred.class "x";
        beforeAField = all [
          (has "class")
          cold
        ];
        contradiction = all [
          (has "class")
          cold
          (not (has "class"))
        ];
        orElse = any [
          (all [
            (has "class")
            cold
          ])
          (has "host")
        ];
      };
      expected = {
        held.h = [ ];
        notHeld.h = [ "g" ];
        test.h = [ ];
        beforeAField.h = [ ];
        contradiction.h = [ ];
        orElse.h = [ "g" ];
      };
    };
    # A function that requires `class` and stands under a condition: the condition decides first, and what it
    # does not read stays unread. RED (the condition tried again as if `class` were held): `asked` and
    # `askedBeforeAField` are refused or throw "cold". RED (every function refused): all but `holds`.
    test-a-condition-round-the-function-decides-first = {
      expr =
        builtins.mapAttrs (_: condition: received (guarded condition (nodes: nodes.low))) {
          holds = has "host";
          off = not (has "host");
          offBeforeAField = all [
            (not (has "host"))
            cold
          ];
          asked = has "class";
          askedBeforeAField = all [
            (has "class")
            cold
          ];
        }
        // {
          # another formal of the same function that nobody has
          nobodyBelow = table { } ({ guest, class, ... }: mark "${guest}-${class}");
          # the name asked for by the author, and taken with a default
          askedWithADefault =
            let
              program = guarded (has "class") (nodes: nodes.low);
            in
            received (
              program
              // {
                fns.low =
                  {
                    class ? "none",
                    ...
                  }:
                  mark "c-${class}";
              }
            );
        };
      expected = {
        holds.h = "refused";
        off.h = [ ];
        offBeforeAField.h = [ ];
        asked.h = [ ];
        askedBeforeAField.h = [ ];
        nobodyBelow = nothing;
        askedWithADefault.h = [ ];
      };
    };
    # Nobody asks: an aspect no node lists, the nodes that do not list it, and the names of the suppliers,
    # which only the absence of `class` or `tags` reads.
    test-what-nobody-asks-for-refuses-nothing = {
      expr = {
        unlisted = received {
          fns = {
            part = { host, ... }: mark "s";
            other = { host, ... }: with' { } [ ofClass ];
          };
        };
        otherNode = received {
          fns = {
            part = { host, ... }: mark "s";
            other = { host, ... }: with' { } [ ofClass ];
          };
          at = [
            "h"
            "ann"
          ];
          membersAt = n: if n == "h" then [ "other" ] else [ "part" ];
        };
        suppliers = received {
          fns.part = { host, ... }: with' (mark "s") [ ({ env, ... }: mark "e") ];
          others.unread = throw "a supplier nobody reads";
        };
      };
      expected = {
        unlisted.h = [ "s" ];
        otherNode = {
          h = "refused";
          ann = [ "s" ];
        };
        suppliers.h = [ "s" ];
      };
    };
    # Whether anybody holds the name opens every entry of `suppliers`, so it is asked where the answer needs
    # it and nowhere else. RED (asked wherever the name is tested): every row but `noFunction` is refused.
    test-only-a-missing-formal-opens-the-suppliers =
      let
        beside = program: received (program // { others.unread = throw "a supplier nobody reads"; });
      in
      {
        expr = {
          noFunction = beside (guarded (has "host") (_: mark "g"));
          notHeld = beside (guarded (not (has "tags")) (_: mark "g"));
          beforeAField = beside (
            guarded (all [
              (has "tags")
              cold
            ]) (_: mark "g")
          );
          held = builtins.mapAttrs (_: p: (beside (p // { class.h = "x"; })).h) (spellings ofClass);
          off = beside (guarded (not (has "host")) (nodes: nodes.low));
          ofTheFramework = beside {
            fns.part = { host, ... }: with' (mark "s") [ ({ env, ... }: mark "e") ];
          };
          atAClassKey = beside {
            fns.part =
              { host, ... }:
              with' (mark "s") [ (atClass ({ class, config, ... }: { marks = [ "c-${class}" ]; })) ];
            class.h = "x";
          };
          # the ones that need the answer: the asked entity lacks the name, whoever else has it
          missing = attempt (beside {
            fns.part = ofClass;
          });
          missingHere = attempt (beside {
            fns.part = { host, ... }: with' (mark "s") [ ofClass ];
            class.ann = "x";
          });
        };
        expected = {
          noFunction.h = [ "g" ];
          notHeld.h = [ "g" ];
          beforeAField.h = [ ];
          held = says "c-x";
          off.h = [ ];
          ofTheFramework.h = [ "s" ];
          atAClassKey.h = [
            "c-x"
            "s"
          ];
          missing = "refused";
          missingHere = "refused";
        };
      };
    # The refusal: one text, naming the aspect, the place, the name and what to write. A reach undecided for
    # another reason, here a name of an undeclared world, has no entry, and one that is decided has none.
    test-the-refusal-says-what-is-missing-and-what-to-write =
      let
        text =
          aspect: at: names:
          "gen-aspects.instancesFor (node 'h'): part-argument-absent: aspect `${aspect}` writes a function at `${at}` that takes `${names}`, which nothing supplies. Write it at a class key, as a module function, where the module system of the class hands it the argument (`cnf.moduleArgs`), give the argument a default, or supply it: an entry of `suppliers`, bound at the node or above it.";
      in
      {
        expr = {
          spellings = builtins.mapAttrs (_: whys) (removeAttrs (spellings ofClass) [ "placed" ]);
          both = whys (spellings ({ class, tags, ... }: mark "x")).bare;
          held = whys ((spellings ofClass).inline // { class.h = "x"; });
          another = whys ((spellings ({ stray, ... }: mark "x")).bare // { nodeKinds = null; });
        };
        expected = {
          spellings = {
            inline = [ (text "part" "part.includes.0" "class") ];
            besideStatic = [ (text "part" "part.includes.0" "class") ];
            inContent = [ (text "part" "part.includes.0.includes.0" "class") ];
            twoLevels = [
              (text "part" "part.includes.0.includes.0" "class")
              (text "part" "part.includes.0.includes.0" "class")
            ];
            named = [ (text "low" "low" "class") ];
            namedDefinitions = [ (text "low" "low" "class") ];
            bare = [ (text "low" "low" "class") ];
            definitions = [ (text "low" "low" "class") ];
          };
          both = [ (text "low" "low" "class`, `tags") ];
          held = [ ];
          another = [ ];
        };
      };
    # What the text says to write. At a class key the name is an argument of a module: the class's module
    # system hands it, and where that has none the read is refused. RED (the name read as a kind): nothing is
    # delivered, without a word.
    test-at-a-class-key-the-module-system-hands-it =
      let
        written.fns.part =
          { host, ... }:
          with' (mark "s") [ (atClass ({ class, config, ... }: { marks = [ "c-${class}" ]; })) ];
      in
      {
        expr = {
          handed = received (written // { specialArgs.class = "x"; });
          alone = received written;
        };
        expected = {
          handed.h = [
            "c-x"
            "s"
          ];
          alone.h = "refused";
        };
      };
  };
}
