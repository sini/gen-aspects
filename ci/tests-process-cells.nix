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

  # One host per `hosts` entry, each its own entity binding `host`; every reached instance's include
  # site targets, forced. The value is the count of sites read.
  # `staticOnly`: the same relation, its reach forced, and the static include targets of `s` read in
  # place of every applied site, so it pays every static cost the applied read pays and nothing of the
  # applied stratum.
  appliedSites =
    {
      aspects,
      hosts,
      staticOnly ? false,
    }:
    let
      as =
        (spiedDoored.evalModuleTree { } [
          { options.aspects = (ga.mkAspectSchema { keySemantics.T.category = "class"; }).mkAspectOption { }; }
          { inherit aspects; }
        ]).config.aspects;
      entity = h: identity.hashIdentity "entity" [ "name" ] (_: h);
      rel =
        ga.instancesFor { } as
          {
            suppliers = builtins.listToAttrs (
              map (h: {
                name = entity h;
                value.host = h;
              }) (builtins.attrNames hosts)
            );
            containment = { };
          }
          (
            builtins.mapAttrs (h: ms: {
              members = ms;
              sources.host = entity h;
            }) hosts
          );
      at = ga.includeSitesOfInstance { } as rel;
      targets = builtins.concatMap (
        h:
        builtins.concatMap (
          m: builtins.concatMap (iid: map (s: s.target) (at iid)) rel.reaches.${h}.${m}
        ) hosts.${h}
      ) (builtins.attrNames hosts);
      reach = map (h: map (m: rel.reaches.${h}.${m}) hosts.${h}) (builtins.attrNames hosts);
      statics = (ga.graphFacts { } as).includesOf.s;
    in
    if staticOnly then
      builtins.deepSeq reach (builtins.deepSeq statics (builtins.length statics))
    else
      builtins.deepSeq targets (builtins.length targets);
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
  # One factory: its `name` sits at one source position however often it is called.
  wide = m: k: {
    name = "t";
    T.marks = [ m ];
    extra = builtins.listToAttrs (
      builtins.genList (i: {
        name = "e${toString i}";
        value.v = i;
      }) k
    );
  };
  # One guard includes the host value supplied by each instance. Read only the first host's
  # targets while varying the number of hosts, with one fixed set of declarations.
  # `stamped`: each host's value is typed content another evaluation of the aspect type stamped (its
  # `meta.sighting`), as a framework handing typed values to a context does.
  # `lift`: also walk every vertex's site STRUCTURE (each site's kind, whether it names a node, its nested
  # sites), as a consumer projecting every instance does (gen-delivery's every-vertex lift), reading no
  # target but the first host's.
  appliedOneHost =
    named: lift: stamped:
    let
      ix = builtins.genList (i: "h${toString (100000 + i)}") (builtins.fromJSON n);
      # Build unnamed content directly. Removing name and adding nm costs two thunks per host.
      v =
        m:
        if named then
          wide m 0
        else
          {
            nm = "t";
            T.marks = [ m ];
            extra = { };
          };
      as =
        (spiedDoored.evalModuleTree { } [
          { options.aspects = (ga.mkAspectSchema { keySemantics.T.category = "class"; }).mkAspectOption { }; }
          {
            aspects.g = ga.guard (ga.pred.has "host") {
              includes = [ ((algebra.term identity.hashIdentity).term.readCtx "host" [ ]) ];
            };
          }
        ]).config.aspects;
      stampedOf = builtins.listToAttrs (
        prelude.imap0 (i: h: {
          name = h;
          value = builtins.elemAt stampedAll i;
        }) ix
      );
      stampedAll =
        (spiedDoored.evalModuleTree { } [
          { options.aspects = (ga.mkAspectSchema { keySemantics.T.category = "class"; }).mkAspectOption { }; }
          { aspects.st.includes = map v ix; }
        ]).config.aspects.st.includes;
      entity = h: identity.hashIdentity "entity" [ "name" ] (_: h);
      rel =
        ga.instancesFor { } as
          {
            suppliers = builtins.listToAttrs (
              map (h: {
                name = entity h;
                value.host = if stamped then stampedOf.${h} else v h;
              }) ix
            );
            containment = { };
          }
          (
            builtins.listToAttrs (
              map (h: {
                name = h;
                value = {
                  members = [ "g" ];
                  sources.host = entity h;
                };
              }) ix
            )
          );
      at = ga.includeSitesOfInstance { } as rel;
      targets = map (s: s.target) (at (builtins.head rel.reaches.${builtins.head ix}.g));
      shape = map (s: [
        s.kind
        (s ? target)
        (if s.kind == "content" then shape s.sites else [ ])
      ]);
      walked = if lift then map (iid: shape (at iid)) (builtins.attrNames rel.vertices) else [ ];
    in
    builtins.deepSeq walked (builtins.deepSeq targets (builtins.length targets));
  # n guards, guard i firing one factory's content i to host i, and aspect `s` declaring all n contents
  # statically, so n static classes sit at the one §2 key every applied sighting is joined against. `fn`:
  # each content also holds a lambda, so the mint refuses every sighting and every static class. `static`:
  # the same aspects, read for `s`'s static include targets alone (`graphFacts`) in a process of its own,
  # so it pays the static classing the join arm pays, and nothing of the applied stratum.
  appliedStaticFactory =
    fn: static:
    let
      ix = builtins.genList (i: "a${toString i}") (builtins.fromJSON n);
      c =
        i:
        let
          w = wide i 0;
        in
        if fn then
          w
          // {
            T = w.T // {
              fn = x: x;
            };
          }
        else
          w;
      aspects =
        builtins.listToAttrs (
          map (i: {
            name = i;
            value = ga.guard (ga.pred.has "host") { includes = [ (c i) ]; };
          }) ix
        )
        // {
          s.includes = map c ix;
        };
    in
    appliedSites {
      inherit aspects;
      staticOnly = static;
      hosts = builtins.listToAttrs (
        map (i: {
          name = "h${i}";
          value = [ i ];
        }) ix
      );
    };
  # n static aspects, each with class content and one include of `shape` (`named`: a named value; `anon`:
  # unnamed content; `none`: no include), and graphFacts' nodes, includesOf and includeSitesOf forced.
  # Nothing reads the applied surface.
  staticSites =
    shape:
    let
      ix = builtins.genList (i: "a${toString (1000 + i)}") (builtins.fromJSON n);
      as =
        (spiedDoored.evalModuleTree { } [
          {
            options.aspects =
              (ga.mkAspectSchema (
                {
                  keySemantics.T.category = "class";
                }
                // (
                  if shape == "lists" || shape == "guard" then
                    { aspectModules = [ { options.tag = spiedDoored.mkOption { default = null; }; } ]; }
                  else
                    { }
                )
              )).mkAspectOption
                { };
          }
          {
            aspects = builtins.listToAttrs (
              map (i: {
                name = i;
                value = {
                  T.marks = [ i ];
                  includes =
                    if shape == "named" then
                      [
                        {
                          name = "v${i}";
                          T.marks = [ "v${i}" ];
                        }
                      ]
                    else if shape == "anon" then
                      [ { T.marks = [ "v${i}" ]; } ]
                    else if shape == "guard" then
                      [ (ga.guard (ga.pred.has "host") { T.marks = [ "v${i}" ]; }) ]
                    else
                      [ ];
                };
              }) ix
            );
          }
        ]).config.aspects;
      f = ga.graphFacts { } as;
    in
    builtins.deepSeq [ f.nodes f.includesOf f.includeSitesOf ] (builtins.length f.nodes);
  # One factory's value `t` fired in an applied body and declared statically with other content. The
  # static `T` is one attribute wider, so `==` between them is false on the attribute count, in every
  # evaluator's interning order, and never reads a leaf. `leaf`: where the uncatchable leaf (`T.zz`)
  # sits: "fired", "static", or null (no static declaration: the control). The value read is the applied
  # site's `info.joined`.
  appliedApartLeaf =
    leaf:
    let
      bad = ({ }).nope;
      f = m: zz: extra: {
        name = "t";
        T = {
          marks = [ m ];
          inherit zz;
        }
        // extra;
      };
      as =
        (spiedDoored.evalModuleTree { } [
          { options.aspects = (ga.mkAspectSchema { keySemantics.T.category = "class"; }).mkAspectOption { }; }
          {
            aspects.s.includes =
              if leaf == null then [ ] else [ (f "s" (if leaf == "static" then bad else 1) { pad = 1; }) ];
          }
        ]).config.aspects;
      site = builtins.head (
        ga.includeSitesOfInstance { } as {
          vertices.v.entry.includes = [ (f "a" (if leaf == "fired" then bad else 1) { }) ];
        } "v"
      );
    in
    site.info.joined;
  appliedMixed =
    named: k:
    let
      v =
        m:
        if named == "fn" then
          wide m k
          // {
            T = {
              marks = [ m ];
              fn = x: x;
            };
          }
        else if named then
          wide m k
        else
          builtins.removeAttrs (wide m k) [ "name" ];
      hs = builtins.genList (i: "h${toString i}") (builtins.fromJSON n);
    in
    appliedSites {
      aspects = {
        a = ga.guard (ga.pred.has "host") { includes = [ (v "a") ]; };
        b = ga.guard (ga.pred.has "host") { includes = [ (v "b") ]; };
      };
      hosts = builtins.listToAttrs (
        map (h: {
          name = h;
          value = [
            "a"
            "b"
          ];
        }) hs
      );
    };

  cells = {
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
    # gen-rules' `lambdasMount`): every host keeps the instance that would ask, and nothing is asked.
    unheld-question-inert-own = unheldQuestion [
      {
        key = "inert";
        options.tag = spiedDoored.mkOption { default = null; };
      }
    ] { description = ownDescription; };
    # Every reader holds h and its child ann. Only ann's env can agree.
    node-door-chain =
      let
        entity = name: identity.hashIdentity "entity" [ "name" ] (_: name);
        h = entity "h";
        ann = entity "ann";
        env = entity "env";
        scopes = builtins.listToAttrs (
          builtins.genList (i: {
            name = "reader-${toString i}";
            value = {
              members = [ ];
              sources = {
                host = h;
                user = ann;
                inherit env;
              };
            };
          }) (builtins.fromJSON n)
        );
        rel = ga.instancesFor { } { } {
          suppliers = {
            ${h}.host = "h";
            ${ann}.user = "ann";
            ${entity "outer"}.env = "host";
            ${env}.env = "user";
          };
          containment = {
            h = {
              key = "host";
              identity = h;
              parent = null;
              marked = false;
              bindings.env = entity "outer";
            };
            ann = {
              key = "user";
              identity = ann;
              parent = "h";
              marked = false;
              bindings.env = env;
            };
          };
        } scopes;
      in
      builtins.length (builtins.filter (xs: xs == [ "ann" ]) (builtins.attrValues rel.innermost));
    # den-hoag-3jyxf cell 1 (relocated verbatim, den-hoag-n6dh7 SCC build): a config-decided
    # extraModules list (gen-schema mkInstanceRegistry) — ADMITTED AS an nta CHILD. `evals - doors`
    # is the ruled bridge price (U2-h, one bridge at `schema`); `plain` is 0 when the construction
    # threads as a proper child rather than firing a standalone declaration-only evaluation.
    nta-extra-modules =
      let
        ntaSchema = gs.evalSchema { } [
          { config.schema.host.options.addr = spiedDoored.mkOption { type = st.str; }; }
        ];
        run =
          knob:
          (spiedDoored.evalModuleTree { } [
            (
              { config, ... }:
              {
                options.knob = spiedDoored.mkOption {
                  type = st.bool;
                  default = false;
                };
                options.hosts = gs.mkInstanceRegistry {
                  extraModules =
                    if config.knob then
                      [
                        {
                          options.tag = spiedDoored.mkOption {
                            type = st.str;
                            default = "on";
                          };
                        }
                      ]
                    else
                      [
                        {
                          options.tag = spiedDoored.mkOption {
                            type = st.str;
                            default = "off";
                          };
                        }
                      ];
                } ntaSchema.host;
                config.knob = knob;
                config.hosts.igloo.addr = "10.0.1.1";
              }
            )
          ]).config.hosts.igloo.tag;
      in
      [
        (run true)
        (run false)
      ];

    # den-hoag-3jyxf cell 2 (relocated verbatim, den-hoag-n6dh7 SCC build): gen-aspects
    # mkAspectModule (the inner type computed from `config.schema.aspect.__defsModule`) — ADMITTED
    # AS an nta CHILD, same shape as cell 1.
    nta-aspect-module =
      let
        ntaSchema = ga.mkAspectSchema {
          keySemantics = {
            classOne.category = "class";
          };
        };
        c = spiedDoored.evalModuleTree { } [
          { options.schema = ntaSchema.schemaOption; }
          (ntaSchema.mkAspectModule { })
          {
            config.schema.aspect.options.priority = spiedDoored.mkOption {
              type = st.int;
              default = 50;
            };
          }
          {
            config.aspects.networking.priority = 10;
            config.aspects.desktop = { };
          }
        ];
      in
      [
        c.config.aspects.networking.priority
        c.config.aspects.desktop.priority
      ];

    # den-hoag-gkar9: aspectsRoot's per-key definition collection is ONE pass. n modules each define
    # one distinct aspect, so a per-key scan of every definition costs keys × defs = n²; each aspect
    # is forced to WHNF only. The verdict is the evaluator's thunk count at three sizes, read by the
    # runner (a quadratic shows as a growing slope), not this value.
    aspects-root-linear =
      let
        ids = builtins.genList (i: "a${toString i}") (builtins.fromJSON n);
        tree =
          (spiedDoored.evalModuleTree { } (
            [ { options.aspects = (ga.mkAspectSchema { }).mkAspectOption { }; } ]
            ++ map (k: { aspects.${k}.description = k; }) ids
          )).config.aspects;
      in
      builtins.deepSeq (map (k: builtins.seq tree.${k} null) ids) (builtins.length ids);

    # den-hoag-gkar9 term 2: a fired guard whose body is plain data serves it as written, so delivering it costs the
    # same at every body width. One guard of n fields is placed and checked once, then fired 32 times at
    # a context where its condition holds (`-true`) and where it fails (`-false`). The verdict is the
    # difference of the two thunk counts, the body's delivery, at two widths, read by the runner.
    guard-fire-true = fireWidth { thimble = "p"; };
    guard-fire-false = fireWidth { };

    # A guard carrier's nested positions read each winner as module config, so a residual property is
    # pushed down onto its keys (lib/guard.nix `pushDown`). An ordinary carrier holds none: a plain
    # definition of n nested aspect keys beside a guard that fires, fired and forced. The verdict is the
    # per-key slope of three counters (thunks, function calls, primop calls) at three sizes, read by the
    # runner: constant per added key, and at most its pinned figure.
    guard-nested-carrier =
      let
        k = builtins.fromJSON n;
        gv = ga.mkGuardVocab { keySemantics.T.category = "class"; };
        c =
          (spiedDoored.evalModuleTree { } [
            { options.aspects = (ga.mkAspectSchema { keySemantics.T.category = "class"; }).mkAspectOption { }; }
            {
              aspects.c = builtins.listToAttrs (
                builtins.genList (i: {
                  name = "k${toString i}";
                  value.T.marks = [ "v${toString i}" ];
                }) k
              );
            }
            { aspects.c = ga.guard (ga.pred.eq [ "thimble" ] "p") { T.marks = [ "g" ]; }; }
          ]).config.aspects.c;
        v = gv.applyGuard { thimble = "p"; } c;
      in
      builtins.deepSeq v (builtins.length (builtins.filter (x: x != "T") (builtins.attrNames v)));

    # den-hoag-016hl / den-hoag-cg8kg: a guard chain is one guard, checked into one flat `all` at the
    # declaration check. n guards, each placed, keyed (`guardKey`) and fired where its condition holds:
    # `-plain` `guard A b`, a guard with no chain (the walk's overhead on the common path); `-nest`
    # `guard A (guard B b)`; `-flat` the same written `guard (all [ A B ]) b`. The verdict is the
    # per-guard thunk slope at four sizes, read by the runner: linear in n, and a chain within 5% of its
    # flat form.
    guard-chain-plain = chainCost (b: ga.guard chainA b);
    guard-chain-nest = chainCost (b: ga.guard chainA (ga.guard chainB b));
    guard-chain-flat = chainCost (
      b:
      ga.guard (ga.pred.all [
        chainA
        chainB
      ]) b
    );

    # den-hoag-egkyp: a guard's declaration check costs a constant per body field, its floor. One guard of
    # n plain fields is placed and fired once where its condition FAILS, so the check runs and nothing is
    # delivered (`-check`); `-data` forces the same body with no guard. The verdict is the difference of
    # the two thunk counts, the check, at two widths, read by the runner.
    guard-check-check = checkWidth true;
    guard-check-data = checkWidth false;

    # den-hoag-1cw8z: the refusal renderer runs only on the error path. n aspects, each a lone guard and a
    # carrier (the guard beside a plain definition), placed, checked and fired where the condition holds, so
    # nothing refuses. The verdict is four counters at three sizes, pinned exactly by the runner.
    guard-success-path =
      let
        names = builtins.genList (i: "a${toString i}") (builtins.fromJSON n);
        cnf = {
          nodeKinds = [ "host" ];
          keySemantics.nixos.category = "class";
        };
        schema = ga.mkAspectSchema cnf;
        gv = ga.mkGuardVocab cnf;
        g = ga.guard (ga.pred.eq [ "host" "name" ] "igloo") { nixos.x = 1; };
        reg =
          (spiedDoored.evalModuleTree { } (
            [
              { options.schema = schema.schemaOption; }
              (schema.mkAspectModule { })
            ]
            ++ builtins.concatMap (k: [
              { aspects."${k}l" = g; }
              { aspects."${k}c" = g; }
              {
                aspects."${k}c" = {
                  nixos.p = 1;
                };
              }
            ]) names
          )).config.aspects;
        fire = gv.applyGuard { host.name = "igloo"; };
      in
      builtins.deepSeq (map (k: [
        (fire reg."${k}l")
        (fire reg."${k}c")
      ]) names) (builtins.length names);

    # den-hoag-named-include-instance-bodies-sfkyy: an applied named value's class costs a constant per
    # sighting. `applied-factory`: n guards, each holding one factory's own content (n classes at one §2
    # key), reached by one host, every include site's target read; the runner reads the slope at
    # n = 100 / 200 / 400. `applied-mixed-w<k>`: two guards holding two values at one §2 key, each k
    # attributes wide, reached by n hosts; the runner reads the slope in hosts of `applied-mixed-w16` and
    # of `applied-fnmixed` (the same values holding a lambda). `applied-onehost`: n hosts, each reaching
    # its own guard's content, only the first host read, against `applied-onehost-unnamed` (the same
    # without a `name` on any host). Compare the differential at two fleet sizes.
    applied-factory = appliedSites (
      let
        ix = builtins.genList (i: "a${toString i}") (builtins.fromJSON n);
      in
      {
        aspects = builtins.listToAttrs (
          map (i: {
            name = i;
            value = ga.guard (ga.pred.has "host") { includes = [ (wide i 0) ]; };
          }) ix
        );
        hosts.x = ix;
      }
    );
    # n static classes at the applied key, minted (`sfactory`) and refused (`sfnfactory`); `-static`, the
    # same aspects' static classing alone, in its own process.
    applied-sfactory = appliedStaticFactory false false;
    applied-sfactory-static = appliedStaticFactory false true;
    applied-sfnfactory = appliedStaticFactory true false;
    applied-sfnfactory-static = appliedStaticFactory true true;
    # P1's residue, the static join's reader (ADR-0025 item 1, declared): an applied value at a key holding
    # a static class whose content differs, so the rung says apart on the attribute count. Whether the
    # sighting joins (`info.joined`) reads its digest and every static member's digest at the key, so an
    # uncatchable leaf in either (`-apart-`: the fired value's; `-static-`: the static value's) dies on
    # the evaluator's missing-attribute channel. `-control`: no static class at the key, so nothing reads
    # a digest and it reads `false`.
    applied-apart-leaf = appliedApartLeaf "fired";
    applied-static-leaf = appliedApartLeaf "static";
    applied-apart-leaf-control = appliedApartLeaf null;
    applied-mixed-w16 = appliedMixed true 16;
    applied-mixed-w64 = appliedMixed true 64;
    applied-unnamed-w16 = appliedMixed false 16;
    applied-unnamed-w64 = appliedMixed false 64;
    applied-onehost = appliedOneHost true false false;
    applied-onehost-unnamed = appliedOneHost false false false;
    # The same, with every vertex's site structure walked: the runner reads, per extra host, what the
    # structural walk costs over the one host's read (`applied-onehost`), against main's figure.
    applied-onehost-lift = appliedOneHost true true false;
    # The same two, each host's value stamped typed content.
    applied-onehost-stamped = appliedOneHost true false true;
    applied-onehost-stamped-lift = appliedOneHost true true true;
    # The same two values each holding a lambda: outside the mint, decided by the rung.
    applied-fnmixed = appliedMixed "fn" 0;
    # What a static graphFacts reader pays per include site: the runner reads each shape less `-none`, per
    # aspect, at four sizes.
    static-sites-named = staticSites "named";
    static-sites-anon = staticSites "anon";
    static-sites-none = staticSites "none";
    # The include-list types are built once per configuration. A framework that adds an option to every
    # aspect (`aspectModules`), so `includes` is declared twice and joined in each: aspects that include
    # nothing (`-lists`), and aspects that include one guard record (`-guard`). The runner reads what one
    # more aspect costs in each.
    static-sites-lists = staticSites "lists";
    static-sites-guard = staticSites "guard";

    # den-hoag-qxip5 (identity design §4 row 4, R7's declared exception): named content whose
    # structural comparison does not terminate aborts the whole graph. The verdict is the exit and its
    # channel, read by the runner; base read `nodes` 2 and 1. `named-cycle`: two DISTINCT bisimilar
    # named self-referential values (one factory, built twice) at two owners, so rung 2's `==` walks
    # the cycle. `named-unfolding`: one taker, one named value whose `includes` builds a FRESH named
    # value per level, each marked (no cycle, no bisimilarity), so the back-edge test's `==` descends
    # without end (row 4 read as "a cycle or an infinite unfolding", den-hoag-idzev).
    named-cycle =
      let
        mkS =
          _:
          let
            s = {
              name = "s";
              includes = [ s ];
            };
          in
          s;
      in
      namedNodes {
        a.includes = [ (mkS 1) ];
        b.includes = [ (mkS 2) ];
      };
    named-unfolding =
      let
        unfold = k: {
          name = "u";
          T.marks = [ (toString k) ];
          includes = [ (unfold (k + 1)) ];
        };
      in
      namedNodes { a.includes = [ (unfold 0) ]; };

    # den-hoag-vt1wn (lib/walk.nix): H3, a tree of distinct named values each holding a cyclic
    # sub-value, keeps its finite answer (case 3 compares no values), each door in its own process.
    walk-h3 = vtH3Read "graphFacts";
    walk-h3-flatten = vtH3Read "flatten";
    # The open limitations (F-NWF), never counted fixed: S1 a raw named heap cycle (`n` = "s1-<k>"), S3
    # a named and S4 an unnamed cycle injected with `mkForce` (`n` = "s3-<door>", "s4-<door>").
    walk-exception = vtException;

    # lib/children.nix's cost, against the framework-written twin of the same named value (den v1's
    # bundle shape, written by hand): one parent of 4 children, its bundle included at n sites. The value
    # is the number of bundle nodes: 1 at every n for both, 0 with no bundle anywhere.
    children-site-gen = childrenSites "gen";
    children-site-twin = childrenSites "twin";
    children-site-none = childrenSites "none";

    # `facts.registry`'s cost in nesting depth (den-hoag-12kb5 U1): a chain of `n` nested aspects, each
    # carrying a declared channel value that holds `name`, the shape a cnf-aware walk must skip at every
    # level. The value is the number of registry keys, `n`.
    registry-depth =
      let
        d = builtins.fromJSON n;
        cnf.keySemantics = {
          T.category = "class";
          chan.category = "channel";
        };
        level =
          i:
          {
            name = "l${toString i}";
            chan.name = "payload";
          }
          // (if i < d then { c = level (i + 1); } else { });
        r = (ga.projectionFacts cnf { root = level 1; }).registry;
      in
      builtins.deepSeq (builtins.attrNames r) (builtins.length (builtins.attrNames r));

    # The containment's cost in depth (den-hoag-qkzaz): a chain of `n` entities, each its own level
    # (an entity key is bound once along containment, so each binds its own key) and each held by a
    # node scope binding its key. Every scope's descendants are checked, and the relation's
    # function-free fields are forced. The value is the number of entities, `n`.
    containment-depth =
      let
        d = builtins.fromJSON n;
        is = builtins.genList (i: i) d;
        nm = i: "s${toString i}";
        key = i: "k${toString i}";
        entity = i: identity.hashIdentity "entity" [ "name" ] (_: nm i);
        nv = name: value: { inherit name value; };
        rel =
          ga.instancesFor { } { }
            {
              suppliers = builtins.listToAttrs (map (i: nv (entity i) { ${key i} = nm i; }) is);
              containment = builtins.listToAttrs (
                map (
                  i:
                  nv (nm i) {
                    parent = if i > 0 then nm (i - 1) else null;
                    key = key i;
                    identity = entity i;
                    marked = false;
                    bindings = { };
                  }
                ) is
              );
            }
            (
              builtins.listToAttrs (
                map (
                  i:
                  nv (nm i) {
                    members = [ ];
                    sources.${key i} = entity i;
                  }
                ) is
              )
            );
      in
      builtins.deepSeq {
        inherit (rel)
          innermost
          reaches
          nestedAt
          declined
          containment
          ;
      } (builtins.length (builtins.attrNames rel.containment));

    # den-hoag-04woi: the six reads the structural marker tests sit on, each over a child named `normal`,
    # so the runner can hold their cost at main's. `n` names the row: a declared child's key (`direct`),
    # an include element's key (`include`), a guard's tag (`guard`), a foreign keyRef's key (`ref`), and
    # deep-forced graphFacts over a child carried by value (`carry`) or written inline (`inline`).
    reserved-nested-normal =
      let
        cnf = {
          keySemantics.nixos.category = "class";
          moduleArgs = {
            config = true;
            lib = true;
            options = true;
          };
        };
        S = ga.mkAspectSchema cnf;
        raw = {
          nixos.data = [ "R" ];
        };
        reg =
          mods:
          (spiedDoored.evalModuleTree { } (
            [
              { options.schema = S.schemaOption; }
              (S.mkAspectModule { })
              { aspects.ok.nixos.data = [ "ok" ]; }
            ]
            ++ mods
          )).config.aspects;
        graphRead =
          mods:
          let
            a = reg mods;
            f = ga.graphFacts cnf a;
          in
          builtins.deepSeq f [
            (builtins.head a.q.includes).normal.key
            (builtins.length f.includeSitesOf.q)
          ];
        rows = {
          direct = builtins.tryEval (reg [ { aspects.p.normal = raw; } ]).p.normal.key;
          include =
            builtins.tryEval
              (builtins.head (reg [ { aspects.p.includes = [ { normal = raw; } ]; } ]).p.includes).key;
          guard = (reg [ { aspects.p = ga.guard (ga.pred.has "user") raw; } ]).p.__guard;
          ref =
            (builtins.head (reg [ { aspects.q.includes = [ (ga.keyRef "foreign/p") ]; } ]).q.includes).key;
          carry = graphRead [
            { aspects.p.normal = raw; }
            ({ config, ... }: { aspects.q.includes = [ config.aspects.p ]; })
          ];
          inline = graphRead [ { aspects.q.includes = [ { normal = raw; } ]; } ];
        };
      in
      rows.${n};
  };
  childrenSites =
    arm:
    let
      sites = builtins.fromJSON n;
      cnf.keySemantics.couching.category = "class";
      marked = s: { couching.stitches = [ s ]; };
      twin =
        as: p:
        let
          node = builtins.foldl' (x: s: x.${s}) as p;
        in
        {
          name = builtins.toJSON {
            origin = [ ];
            path = p;
          };
          includes =
            map
              (
                k:
                ga.keyRef {
                  origin = [ ];
                  path = p ++ [ k ];
                }
              )
              (
                builtins.filter (
                  k: builtins.isAttrs node.${k} && (node.${k} ? name || (node.${k}.__guard or false))
                ) (builtins.attrNames node)
              );
        };
      bundle = as: if arm == "gen" then ga.childBundle cnf as [ "par" ] else twin as [ "par" ];
      as =
        (spiedDoored.evalModuleTree { } [
          ((ga.mkAspectSchema cnf).mkAspectModule { })
          (
            { config, ... }:
            {
              aspects = {
                par =
                  marked "par"
                  // builtins.listToAttrs (
                    builtins.genList (i: {
                      name = "k${toString i}";
                      value = marked "k${toString i}";
                    }) 4
                  );
              }
              // builtins.listToAttrs (
                builtins.genList (i: {
                  name = "site${toString i}";
                  value = marked "s" // (if arm == "none" then { } else { includes = [ (bundle config.aspects) ]; });
                }) sites
              );
            }
          )
        ]).config.aspects;
      f = ga.graphFacts cnf as;
    in
    builtins.deepSeq [
      f.nodes
      f.parentOf
      f.includesOf
      f.foreignIncludesOf
    ] (builtins.length (builtins.filter (x: builtins.match "@/includes/.*" x != null) f.nodes));
  vtSchema = ga.mkAspectSchema { keySemantics.classOne.category = "class"; };
  vtTree =
    modules:
    (spiedDoored.evalModuleTree { } (
      [
        { options.schema = vtSchema.schemaOption; }
        (vtSchema.mkAspectModule { })
      ]
      ++ modules
    )).config.aspects;
  vtH3 =
    let
      f = c: {
        name = "t";
        m =
          let
            m = {
              self = m;
            };
          in
          m;
        inherit c;
      };
    in
    {
      root = f (f (f "end"));
    };
  vtH3Read =
    door:
    if door == "flatten" then
      builtins.concatStringsSep "," (builtins.attrNames (ga.flatten vtH3))
    else
      let
        f = ga.graphFacts { } vtH3;
      in
      builtins.concatStringsSep "," f.nodes
      + ";"
      + toString (builtins.length (builtins.concatLists (builtins.attrValues f.treeEdgesOf)))
      + ";"
      + (if builtins.attrNames f.treeEdgesOf == f.nodes then "total" else "partial");
  vtCyc =
    k:
    let
      node = i: {
        name = "n${toString i}";
        child = nodes.${toString (if i + 1 == k then 0 else i + 1)};
      };
      nodes = builtins.listToAttrs (
        builtins.genList (i: {
          name = toString i;
          value = node i;
        }) k
      );
    in
    nodes."0";
  vtException =
    let
      p = builtins.match "(s1|s3|s4)-(.*)" n;
      shape = builtins.elemAt p 0;
      arg = builtins.elemAt p 1;
      l = {
        name = "l";
        self = l;
      };
      u = {
        self = u;
      };
      t = vtTree [
        { config.aspects.parent.loop = spiedDoored.mkForce (if shape == "s3" then l else u); }
      ];
    in
    if shape == "s1" then
      builtins.length (builtins.attrNames (ga.flatten { root = vtCyc (builtins.fromJSON arg); }))
    else if arg == "flatten" then
      builtins.length (builtins.attrNames (ga.flatten t))
    else
      builtins.length (ga.graphFacts { } t).nodes;
  namedNodes =
    aspects:
    let
      schema = ga.mkAspectSchema { keySemantics.T.category = "class"; };
    in
    builtins.length
      (ga.graphFacts { }
        (spiedDoored.evalModuleTree { } [
          { options.schema = schema.schemaOption; }
          (schema.mkAspectModule { })
          { config = { inherit aspects; }; }
        ]).config.aspects
      ).nodes;
  checkWidth =
    guarded:
    let
      w = builtins.fromJSON n;
      body = builtins.listToAttrs (
        builtins.genList (i: {
          name = "x${toString i}";
          value = "v${toString i}";
        }) w
      );
      g =
        (spiedDoored.evalModuleTree { } [
          { options.aspects = (ga.mkAspectSchema { }).mkAspectOption { }; }
          { aspects.d = ga.guard (ga.pred.eq [ "thimble" ] "p") body; }
        ]).config.aspects.d;
    in
    if guarded then
      builtins.deepSeq ((ga.mkGuardVocab { }).applyGuard { } g) w
    else
      builtins.deepSeq body w;
  chainA = ga.pred.eq [ "a" ] "on";
  chainB = ga.pred.eq [ "b" ] "on";
  chainCost =
    mk:
    let
      names = builtins.genList (i: "g${toString i}") (builtins.fromJSON n);
      gv = ga.mkGuardVocab { keySemantics.nixos.category = "class"; };
      reg =
        (spiedDoored.evalModuleTree { } [
          {
            options.aspects = (ga.mkAspectSchema { keySemantics.nixos.category = "class"; }).mkAspectOption { };
          }
          {
            aspects = builtins.listToAttrs (
              map (k: {
                name = k;
                value = mk {
                  includes = [ "x${k}" ];
                  nixos.l = [ k ];
                };
              }) names
            );
          }
        ]).config.aspects;
      work = map (k: [
        (ga.guardKey reg.${k})
        (gv.applyGuard {
          a = "on";
          b = "on";
        } reg.${k}).includes
      ]) names;
    in
    builtins.deepSeq work (builtins.length work);
  fireWidth =
    ctx:
    let
      w = builtins.fromJSON n;
      gv = ga.mkGuardVocab { };
      g =
        (spiedDoored.evalModuleTree { } [
          { options.aspects = (ga.mkAspectSchema { }).mkAspectOption { }; }
          {
            aspects.d = ga.guard (ga.pred.eq [ "thimble" ] "p") (
              builtins.listToAttrs (
                builtins.genList (i: {
                  name = "x${toString i}";
                  value = "v${toString i}";
                }) w
              )
            );
          }
        ]).config.aspects.d;
    in
    builtins.deepSeq (builtins.genList (_: gv.applyGuard ctx g) 32) w;
in
cells.${arm}
