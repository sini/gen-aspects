# THE PER-PROCESS CELLS OF THE INSTANCE RELATION'S MODULE QUESTION (den-hoag-7z9yc (b)) AND OF ITS MINT
# (den-hoag-ftmcn), and of an aspect type's redeclaration (`cnf-redeclare`), apart from
# `tests-process-cells.nix` so that file's own figures (its absolute pins, `reserved-nested-normal`) do not move
# with these cells: every attribute of a cell file is a thunk of that file's evaluation. The header below is that
# file's, verbatim from here to `ga`.
#
# THE PER-PROCESS CELLS — relocated from gen-merge's `ci/` (den-hoag-n6dh7, ADR-0037: "there are no
# cycles" and CI-only pinning is "TIMEBOXED to the migration/validation phase that needs it"; that
# phase ended at Unit 2's publish, and gen-merge's own `ci/flake.nix` had pinned gen-schema and
# gen-aspects to a branch of THIS repository to reach them, closing a cycle in the test graph). Both
# cells drive a SPIED gen-merge instance through gen-schema and this library's own `../lib`, hosted
# here because gen-aspects' graph already carries gen-merge AND gen-schema as ordinary inputs — the
# relocation adds no CI-only pin at all.
#
# Verdict is a PROCESS EXIT read by `tests-process.nix` (one fixture per process); the spy (U2-g/
# U2-h, unchanged from gen-merge's own file) counts `scope.eval` calls on stderr via a fresh-per-run
# trace label. Sources arrive as ARGUMENTS rather than through `fetchTree`: the runner evaluates
# inside the build sandbox, and every dependency below is reconstructed from its own `lib/` with
# explicit arguments so the SPIED merge instance threads through gen-schema's and this library's own
# formals — using a flake's precomputed `.lib` output would already be bound to an unspied gen-merge.
{
  arm,
  libSrc,
  genMergeSrc,
  genSchemaSrc,
  genPreludeSrc,
  genIdentitySrc,
  genGraphSrc,
  genTypesSrc,
  genMemoSrc,
  genScopeSrc,
  genAlgebraSrc,
  genAspectsAlgebraSrc,
  # A trace label generated fresh per run by the runner, which counts its lines on stderr.
  label ? "",
  # The fixture size of a scaling cell, as a string (`--argstr`).
  n ? "0",
}:
let
  prelude = import "${genPreludeSrc}/lib";
  identity = import "${genIdentitySrc}/lib";
  graph = import "${genGraphSrc}/lib" { inherit prelude; };
  algebra = import "${genAlgebraSrc}/lib";
  scope = import "${genScopeSrc}/lib" {
    inherit
      algebra
      graph
      identity
      prelude
      ;
  };

  # THE SPY (den-hoag-n6dh7 U2-g, unchanged from gen-merge's own file): the same gen-merge library
  # over an evaluator whose `eval` traces `label`, so the label's count on stderr is the number of
  # independent gen-scope evaluations. A declaration-only evaluation (no `definitions`/`positions`)
  # is ALSO traced `<label>-plain`, so a census can tell a standalone side-evaluation from one that
  # threads as a proper nta child.
  spied = import "${genMergeSrc}/lib" {
    inherit prelude;
    types = import "${genTypesSrc}/lib" { inherit algebra identity prelude; };
    memo = import "${genMemoSrc}/lib" { inherit graph prelude; };
    scope = scope // {
      eval =
        o: attributes: s:
        builtins.trace label (
          if attributes ? definitions || attributes ? positions then
            scope.eval o attributes s
          else
            builtins.trace "${label}-plain" (scope.eval o attributes s)
        );
    };
  };
  st = spied.types;
  # U2-h: the same evaluator wrapped a second time so an explicit ROOT call also traces
  # `<label>-door` — the bridge price is `evals - doors`. Both published root entries are doors:
  # `declaredOptions` (gen-schema's kind introspection) fires its own evaluation, as `evalModuleTree` does.
  spiedDoored = spied // {
    evalModuleTree = a: builtins.trace "${label}-door" (spied.evalModuleTree a);
    declaredOptions = a: builtins.trace "${label}-door" (spied.declaredOptions a);
  };
  gs = import "${genSchemaSrc}/lib" {
    inherit
      prelude
      algebra
      identity
      graph
      ;
    merge = spiedDoored;
  };
  # `ga` is THIS library, under test, built the same way `gs` is — from raw source, over the spied
  # merge instance and the gen-schema instance above.
  ga = import libSrc {
    inherit prelude identity;
    algebra = import "${genAspectsAlgebraSrc}/lib";
    merge = spiedDoored;
    schema = gs;
  };

  # den-hoag-7z9yc (b): n hosts of two users each, one aspect of two definitions that are functions of
  # the user, so no definition holds at any host and every host carries the instance that asks the
  # aspect modules (`modules`) about the aspect. The first definition says `said` besides its class
  # (`{ }`: nothing else). Every reached instance's `nixos` is read; the value is how many were read.
  ownDescription =
    let
      t = ((import "${genAspectsAlgebraSrc}/lib").term identity.hashIdentity).term;
    in
    t.concat [
      (t.lit "for ")
      (t.readCtx "user" [ ])
    ];
  unheldQuestion =
    modules: said:
    let
      hosts = builtins.genList (i: "h${toString i}") (builtins.fromJSON n);
      entity = x: identity.hashIdentity "entity" [ "name" ] (_: x);
      entities = builtins.listToAttrs (
        builtins.concatMap (h: [
          {
            name = h;
            value = {
              key = "host";
              parent = null;
            };
          }
          {
            name = "${h}-ann";
            value = {
              key = "user";
              parent = h;
            };
          }
          {
            name = "${h}-bob";
            value = {
              key = "user";
              parent = h;
            };
          }
        ]) hosts
      );
      cnf = {
        nodeKinds = [
          "host"
          "user"
        ];
        keySemantics.nixos.category = "class";
        aspectModules = modules;
      };
      S = ga.mkAspectSchema { inherit (cnf) nodeKinds keySemantics aspectModules; };
      user = ga.guard (ga.pred.all [ (ga.pred.has "user") ]);
      as =
        (spiedDoored.evalModuleTree { } [
          { options.schema = S.schemaOption; }
          (S.mkAspectModule { })
          { config.aspects.main = user ({ nixos.marks = [ "k" ]; } // said); }
          { config.aspects.main = user { nixos.marks = [ "q" ]; }; }
        ]).config.aspects;
      member = (ga.graphFacts cnf as).nodeIdOf.main;
      rel =
        ga.instancesFor cnf as
          {
            suppliers = builtins.listToAttrs (
              map (x: {
                name = entity x;
                value.${entities.${x}.key} = x;
              }) (builtins.attrNames entities)
            );
            containment = builtins.mapAttrs (x: e: {
              inherit (e) parent key;
              identity = entity x;
              marked = false;
              bindings = { };
            }) entities;
            cuts = { };
          }
          (
            builtins.listToAttrs (
              map (h: {
                name = h;
                value = {
                  members = [ member ];
                  sources.host = entity h;
                };
              }) hosts
            )
          );
      reads = builtins.concatMap (
        h: map (i: rel.vertices.${i}.entry.nixos or null) rel.reaches.${h}.main
      ) hosts;
    in
    builtins.deepSeq reads (builtins.length reads);
  # den-hoag-ftmcn: `n` hosts of two users each, one aspect of two definitions that are functions of the
  # user and each say `w` more fields (`n` is `"<hosts>:<w>"`). No definition holds at a host, so every
  # host mints the aspect once per user, and each mint reads the coordinates of both definitions. A
  # definition's guard is checked once, where its fragment is built, and checking it costs per field;
  # so the per-host cost of the mints does not grow with `w` unless a mint checks it again. Every
  # reached instance's `nixos` is read; the value is how many were read, 2 per host.
  # `mint-defs` is the same fleet at 2 hosts with `k` such aspects (`n` is `"<k>:<w>"`): what is paid
  # once per aspect, as the relation's definition table (`defsOf`) is, grows with `w` per aspect.
  mintWidth = mintFleet (builtins.match "([0-9]+):([0-9]+)" n) false;
  mintDefs = mintFleet (
    let
      m = builtins.match "([0-9]+):([0-9]+)" n;
    in
    if m == null then
      null
    else
      [
        "2"
        (builtins.elemAt m 1)
        (builtins.elemAt m 0)
      ]
  ) true;
  mintFleet =
    hw: many:
    let
      names =
        if many then
          builtins.genList (i: "main${toString i}") (builtins.fromJSON (builtins.elemAt hw 2))
        else
          [ "main" ];
      hosts = builtins.genList (i: "h${toString i}") (builtins.fromJSON (builtins.elemAt hw 0));
      wide =
        tag:
        builtins.listToAttrs (
          builtins.genList (i: {
            name = "x${toString i}";
            value = "${tag}${toString i}";
          }) (builtins.fromJSON (builtins.elemAt hw 1))
        );
      entity = x: identity.hashIdentity "entity" [ "name" ] (_: x);
      entities = builtins.listToAttrs (
        builtins.concatMap (h: [
          {
            name = h;
            value = {
              key = "host";
              parent = null;
            };
          }
          {
            name = "${h}-ann";
            value = {
              key = "user";
              parent = h;
            };
          }
          {
            name = "${h}-bob";
            value = {
              key = "user";
              parent = h;
            };
          }
        ]) hosts
      );
      cnf = {
        nodeKinds = [
          "host"
          "user"
        ];
        keySemantics.nixos.category = "class";
      };
      S = ga.mkAspectSchema { inherit (cnf) nodeKinds keySemantics; };
      user = ga.guard (ga.pred.all [ (ga.pred.has "user") ]);
      as =
        (spiedDoored.evalModuleTree { } (
          [
            { options.schema = S.schemaOption; }
            (S.mkAspectModule { })
          ]
          ++ builtins.concatMap (a: [
            { config.aspects.${a} = user ({ nixos.marks = [ "k" ]; } // wide "k"); }
            { config.aspects.${a} = user ({ nixos.marks = [ "q" ]; } // wide "q"); }
          ]) names
        )).config.aspects;
      facts = ga.graphFacts cnf as;
      rel =
        ga.instancesFor cnf as
          {
            suppliers = builtins.listToAttrs (
              map (x: {
                name = entity x;
                value.${entities.${x}.key} = x;
              }) (builtins.attrNames entities)
            );
            containment = builtins.mapAttrs (x: e: {
              inherit (e) parent key;
              identity = entity x;
              marked = false;
              bindings = { };
            }) entities;
            cuts = { };
          }
          (
            builtins.listToAttrs (
              map (h: {
                name = h;
                value = {
                  members = map (a: facts.nodeIdOf.${a}) names;
                  sources.host = entity h;
                };
              }) hosts
            )
          );
      reads = builtins.concatMap (
        h:
        builtins.concatMap (a: map (i: rel.vertices.${i}.entry.nixos or null) rel.reaches.${h}.${a}) names
      ) hosts;
    in
    if hw == null then
      throw "mint-width/mint-defs: n must be two numbers, \"<hosts>:<width>\" or \"<aspects>:<width>\", got `${n}`"
    else
      builtins.deepSeq reads (builtins.length reads);
  cells = {
    # one aspect type declared n times: each declaration after the first joins it through its cnf's relation. The
    # verdict is three counters at three sizes, bounded per extra declaration by the runner.
    cnf-redeclare =
      let
        type = ga.aspectType { keySemantics.nixos.category = "class"; };
        r = spiedDoored.evalModuleTree { } (
          builtins.genList (_: { options.o = spiedDoored.mkOption { inherit type; }; }) (builtins.fromJSON n)
          ++ [
            {
              config.o = {
                nixos.x = 1;
                child.nixos.z = 3;
              };
            }
          ]
        );
      in
      builtins.seq r.config.o.child.name (builtins.fromJSON n);

    mint-width = mintWidth;
    mint-defs = mintDefs;
    # den-hoag-7z9yc (b): the aspect modules are asked about such an aspect once, whatever the number of
    # hosts. A module that writes no class is enough to be asked. `-none` is the control without
    # modules: no instance asks, so the difference is the asking alone.
    unheld-question = unheldQuestion [ ({ name, ... }: { }) ] { };
    unheld-question-none = unheldQuestion [ ] { };
    # The same where the first definition also says a description, the same at every host: hosts whose
    # instances say the same share one evaluation.
    unheld-question-said = unheldQuestion [ ({ name, ... }: { }) ] { description = "said"; };
    unheld-question-said-none = unheldQuestion [ ] { description = "said"; };
    # Where the description reads the user (an authored term), every host's instances say something of
    # their own: one evaluation per such host, the one each distinct authored context is owed.
    unheld-question-own = unheldQuestion [ ({ name, ... }: { }) ] { description = ownDescription; };
    unheld-question-own-none = unheldQuestion [ ] { description = ownDescription; };
    # The same, where the one aspect module declares an option and defines nothing (the shape of
    # gen-rules' `lambdasMount`): nothing is asked, and no host carries an asking instance.
    unheld-question-inert-own = unheldQuestion [
      {
        key = "inert";
        options.tag = spiedDoored.mkOption { default = null; };
      }
    ] { description = ownDescription; };
  };
in
cells.${arm}
