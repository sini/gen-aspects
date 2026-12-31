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
  inherit (aspects.pred) has not;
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
  # another entity of the fleet holds a `class`, and no node reads it
  elsewhere.others."elsewhere:${builtins.hashString "sha256" "x"}".class = "x";
in
{
  flake.tests.part-argument-absent = {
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
    # A condition `class` does not change is decided. RED (a condition is refused as a whole for one name
    # nobody holds): `nobodyBelow` is refused, and so is `notHeld`.
    test-an-answer-the-name-does-not-change-stands =
      let
        guarded = condition: {
          fns = { };
          definitions = _: [ { low = guard condition (mark "g"); } ];
          members = [ "low" ];
        };
      in
      {
        expr = {
          nobodyBelow = table { } ({ guest, class, ... }: mark "${guest}-${class}");
          test = received (guarded (aspects.pred.class "x"));
          notHeld = received (guarded (not (has "class")));
          held = received (guarded (has "class"));
        };
        expected = {
          nobodyBelow = nothing;
          test.h = [ ];
          notHeld.h = [ "g" ];
          held.h = "refused";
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
