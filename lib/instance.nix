# THE INSTANCE MINT (den-hoag-0cmbt spec §2.5): `instanceOf cnf { scope ? { }; } { aspect; context;
# sources; } value` → `{ id; entry; formals; scope; }`. A parametric aspect applied to a context is a
# node of its own, the instance, whose identity is its declaration and what it was handed (design
# §3): two contexts that hand it different values are two instances, and two that differ only in keys
# it never receives are one.
#
#   formals = { <k> = sources.<k>; } for every key k the definitions are handed at `context`
#   id      = hashIdentity "aspect-instance" [ "aspect" "formals" ] { aspect; formals; }
#   entry   = the aspect applied to `context`
#
#   scope   = the instance's instantiation scope: the scope it was handed, extended by every door
#             firing inside it (lib/guard-term.nix `fireScoped`)
#
# `formals` nests under its own label, so a formal named `aspect` does not clash with the relatum.
# A `{ }:` aspect receives nothing: `formals = { }`, one id for every context.
#
# THE RECEIVED KEYS. A first-order guard receives the coordinates it READS, derived from its terms,
# that the context supplies. A guard carrier (`__guard` with `fragments`: a guard defined more than
# once under one key, the K2 site) unions its record fragments' reads; an `unconditional` fragment
# reads no context.
#
# THE SOURCES (design K3). `sources` maps each context key to the identity of what supplied it, an
# entity's identity or a K1 argument binding's (gen-scope `argumentBinding`), so the binding ids reach
# the mint by the same call that carries the context. This is K3's "(or hands over an instance it
# minted)" arm: the applicator's functor keeps its arity (`w ctx`), and the sources travel here.
#
# THE DOORS, each a catchable `throw` naming this entry:
# - the options are not `{ scope ? { }; }`, or the record lacks one of `aspect`, `context`,
#   `sources` (an option given on it is refused by name), or `aspect` is not a string, or `context`, `sources` or `scope` is not an attrset;
# - the value is not parametric (not a guard record or carrier);
# - a received key has no source (design §3, "a formal with no known supplier refuses by name");
# - a source is not identity-shaped (`<kind>:<64 hex>`): the honest mistake of handing the context
#   VALUE where its supplier's identity belongs (ADR-0016 r7, "a relatum must already be a minted
#   node"; the minter holds no registry, so it checks the shape);
# A source is never refused by its kind tag: a framework names its own node kinds (ADR-0035), so a
# kind spelled `aspect` or `aspect-instance` supplies arguments like any other. Whether a source is a
# node that supplies no argument is decided by GRAPH MEMBERSHIP, and only `instancesFor` holds a graph
# (its door, below; den-hoag-fkkzk, owner-ruled arm (d)).
# ITS BOUNDS, enumerated (ADR-0025 item 1). A source that is the instance's OWN id is a let-bound
# fixpoint: no door can read it before forcing it, so it aborts with `infinite recursion`,
# uncatchably. Holding no registry, the mint refuses no identity-shaped source: an aspect's id or an
# instance's id handed here mints.
# THE CALLER'S OBLIGATION. Each source must be the supplier of the value the context carries under its
# key. The id reads only the sources, and the minter holds no registry to check them against the
# context, so a mismatch is not refused: two contexts with one source and different values mint ONE id
# carrying two different entries. `instancesFor` (below) cannot be handed that input: it derives each
# context from its sources through one `suppliers` map (spec §2.6, gate C-1).
#
# THE SCOPE (den-hoag-ohvjc). A door node left unfired in an instance's entry (its condition needs a
# key the instance's context lacks) is fired later as an instance of its own, and handed the scope of
# the instance whose entry holds it, it reads its closure there: the door is handed it as `captured`
# and applies it, once. `scope` is the door's closure environment passed explicitly (guard-term's G5
# scope ruling: a guard stores no closure), never an input to the id: it holds closures (ADR-0034's
# sealed limb), and the nested id it serves already names its outer and the outer's sources. `scope`
# JOINS THE CALLER'S OBLIGATION and is unchecked beyond the key lookup: a scope holding no key for the
# node's id is the fallback, silently and with the same value, and a scope of the same outer sources
# carrying other values is the mismatch above, undetected. The door's own source-rebound refusal
# (gen-rules `mkApply`) fires before `captured` is read, whichever scope is handed.
#
# COST: O(definitions × reads) for the received keys, one `hashIdentity` over O(formals) labelled
# entries, and one firing. The guard vocabulary that discharges a carrier is built once per
# `instanceOf cnf`. Nothing scans another instance. A deferred door node fired WITHOUT its outer's
# scope is the door's fallback, a correct degraded mode (ADR-0025 item 1: the value is returned): it
# re-applies the outer closure, and every closure between, to recover its own, so K such firings
# cost K outer applications where the scope costs none.
{
  prelude,
  merge,
  cnfDoor,
  identity,
  guardModule,
  GT,
  T,
  factsModule,
  types,
}:
let
  classValues = import ./class-values.nix {
    inherit
      prelude
      merge
      identity
      types
      ;
  };
  inherit (import ./walk.nix) isGuardLeaf;
  # a definition that outranks what is written without a priority (lib/class-functions.nix)
  isForced = p: p != null && p < 100;
  door = "gen-aspects.instanceOf";
  fields = [
    "aspect"
    "context"
    "sources"
  ];
  # THE STEPS AFTER `cnf` (den-hoag-7gp66 P2 L5, orchestrator-ruled Q2 (A)): each curried step is its
  # own door. `cnf` is the library-construction step; the door it returns takes one closed options
  # set, `{ scope ? { }; }`, then the three configuration operands as one keyed open record (the
  # keyed-record ruling: no natural order among them), guarded by the options step so `scope` given
  # on it is refused by name, then the value minted, the subject, last. Both specs are bound once.
  instanceOptions = prelude.door {
    name = door;
    optional = [ "scope" ];
    next = instanceRecordSpec;
  };
  instanceRecordSpec = {
    name = door;
    required = fields;
    open = true;
    # Only the options door's `__contract` is read, and it does not depend on the body.
    optionsStep = instanceOptions (o: o);
  };
  instanceRecord = prelude.door instanceRecordSpec;
  names = prelude.concatStringsSep ", ";
  kindOf = s: if builtins.isString s then builtins.match "([^:]+):[0-9a-f]{64}" s else null;
  # The mint over a constructed `cnf`, unchecked (`instancesFor` calls it per instance); `instanceOf`
  # is it behind the doors.
  # `shared`: the relation's mint, which leaves an inner part that reads past the instance to an instance
  # of its own (`innerAt`). It answers, for the instance's formals and the sources handed, the coordinates
  # beside the formals that every node reaching the instance reads alike. `null` for `instanceOf`, which
  # fires the one context it is handed whole.
  mint =
    shared: cnf: supplied:
    let
      inherit (guardModule.guardVocabOf cnf)
        applyGuardScopedCore
        foldGuardScopedCore
        writtenGuardScopedCore
        placedGuardScopedCore
        ;
      labelled = classValues.labelEntry cnf (shared != null);
      # ONE DECLARED SET at the mint. A checked guard is a judgement relative to the declared set it was
      # checked under (`__checkedUnder`), so it is read only under `cnf`'s (`declared`, once per `cnf`).
      # Outside it, the mint hands the guard to the firing, whose first act is the same comparison and
      # whose refusal is `one-declared-set` (`lib/guard-term.nix` `fireScopedAt`): one judgement, one text.
      declared = GT.declaredFor cnf;
      oneSetRefused =
        at: g:
        GT.fireScoped cnf at {
          context = { };
          sources = null;
          scope = { };
        } g;
    in
    scope: aspect: context: sources: value:
    let
      guarded = builtins.isAttrs value && (value.__guard or false) == true;
      carrier = guarded && value ? fragments;
      fragments = if carrier then value.fragments else [ ];
      at = "aspect `${prelude.concatStringsSep "." (value.meta.loc or [ "<guard-carrier>" ])}`";
      # A first-order guard (or a carrier's record fragment) receives the coordinates it READS, derived
      # from its terms (design Section 3, the instance rule), that the context supplies. A carrier's
      # record fragments are read by `readsOfChecked`, below. A lone guard already checked elsewhere (a
      # placed guard) passes `checkGuardIn` as it is, so it is judged under its declared set here, as a
      # fragment is.
      readsOf =
        g:
        let
          c = GT.checkGuardIn null (value.meta.loc or [ "<guard-carrier>" ]) cnf at (
            g // { __guard = true; }
          );
        in
        if c.__checkedUnder != declared then
          oneSetRefused at c
        else
          builtins.filter (k: context ? ${k}) (GT.derivedReads cnf context c);
      # A record fragment's guard is checked once, where the fragment is built (`lib/types.nix`
      # `toFragment`, under the aspect type's vocabulary), and the fragment holds that checked record as
      # `guard`. The mint reads it there, as the firing does (`lib/guard.nix` `dischargeFragment` and the
      # carrier's `takes`), so an instance's formals and its firing read one checked record, and no mint
      # checks it again. It is judged under its declared set (`oneSetRefused`, above), at the first point
      # it meets this `cnf`. The judgement is per fragment:
      # one carrier's fragments need not share a set, since a carrier value placed as a definition splices
      # its own checked fragments and a placed checked guard keeps its set (`lib/types.nix`, the carrier's
      # fragment fold).
      readsOfChecked =
        f:
        if f.guard.__checkedUnder != declared then
          oneSetRefused at f.guard
        else
          builtins.filter (k: context ? ${k}) (GT.derivedReads cnf context f.guard);
      received =
        if !carrier then
          readsOf value
        else
          builtins.attrNames (
            prelude.genAttrs (builtins.concatMap readsOfChecked (
              builtins.filter (f: f.kind == "record") fragments
            )) (_: null)
          );
      missing = builtins.filter (k: !(sources ? ${k})) received;
      notIdentity = builtins.filter (k: kindOf sources.${k} == null) received;
      formals = prelude.genAttrs received (k: sources.${k});
      refuse = msg: throw "${door}: aspect `${aspect}` ${msg}";
    in
    if !(builtins.isString aspect) then
      throw "${door}: `aspect` must be the aspect's identity, a string; received: ${builtins.typeOf aspect}."
    else if !(builtins.isAttrs context) then
      refuse "was handed a context of type ${builtins.typeOf context}; a context is an attrset of coords."
    else if !(builtins.isAttrs sources) then
      refuse "was handed sources of type ${builtins.typeOf sources}; sources map each context key to the identity that supplied it."
    else if !(builtins.isAttrs scope) then
      refuse "was handed a scope of type ${builtins.typeOf scope}; a scope is an instance's `scope`, closures keyed by nested registration identifiers."
    else if !guarded then
      refuse "is not parametric: it is not a guard record or carrier, so it has no instances."
    else if missing != [ ] then
      refuse "reads formal(s) `${names missing}` with no known supplier; the sources map carries: ${names (builtins.attrNames sources)}."
    else if notIdentity != [ ] then
      refuse "was handed a source for formal(s) `${names notIdentity}` that is not an identity (`<kind>:<sha256>`); hand the identity of the entity or argument binding that supplied it, never its value."
    else
      let
        # where the aspect's modules may write something, they are in the fold (lib/guard.nix `foldedIn`)
        fired =
          (
            if value ? __place then
              placedGuardScopedCore
            else if
              (value.meta.vocab.modules.active or value.__keys.vocab.modules.active or false)
              && !(value ? writtenAtClassKey)
            then
              foldGuardScopedCore
            # a part whose modules stand in the one above it
            else if value ? __silent then
              writtenGuardScopedCore
            else
              applyGuardScopedCore
          )
            {
              inherit context sources scope;
              ${if supplied != null && supplied.over.declared == null then "supplied" else null} = supplied;
              # its list keeps the functions written at a class key apart (lib/class-functions.nix)
              ${if carrier then "markLifted" else null} = true;
              ${if shared != null then "instance" else null} = {
                takes = received;
                alike = shared formals sources;
              };
            }
            value;
      in
      {
        id = classValues.instanceId aspect formals;
        # the fired body with each class value placed and labelled in place (`labelEntry`): a class-root
        # `mkIf` discharged, the aspect's own coordinates as the label (never the instance id), and no
        # import level added. Identity (`id`) reads none of it.
        entry =
          if cnf.closedKeys then
            (import ./closed-elements.nix { inherit prelude; }).gateFired GT cnf value (
              labelled aspect value fired.value
            )
          else
            labelled aspect value fired.value;
        inherit (fired) scope;
        inherit aspect formals fired;
        ${if carrier || value ? __place || value ? __silent then "ranks" else null} = fired.ranks;
      };
  instancesForRecord = prelude.door {
    name = "gen-aspects.instancesFor";
    required = [
      "suppliers"
      "containment"
      "cuts"
    ];
    open = true;
  };
  instancesForCore =
    cnf: aspects: core: publicCore: suppliers: containment: cuts: scopes:
    let
      inherit (core.facts) nodeData includeSitesOf placedGuards;
      origin = cnf.providerPrefix;
      # THE SUPPLIED SET, under the open world: every name some supplier supplies, read where a guard tests
      # a coordinate its tuple lacks (lib/guard-term.nix). Reading `names` forces every entry to its names, and
      # no value. Under a declared set the framework stated its names, and one question alone reads it
      # (`demanded`, below). `over` is what a decision lays over its environment, the declared set (`null` under
      # the open world), and opens no supplier.
      suppliedNames = {
        names = builtins.zipAttrsWith (_: _: null) (
          map (
            src:
            let
              entry = suppliers.${src};
            in
            if builtins.isAttrs entry then
              entry
            else
              throw "${rdoor}: `suppliers.${src}` must be an attrset `<key> = <value>` of what the source supplies, not a ${builtins.typeOf entry}."
          ) (builtins.attrNames suppliers)
        );
        over.declared = GT.declaredFor cnf;
      };
      # A FUNCTION THAT REQUIRES A NAME OF THIS LIBRARY'S OWN (ADR-0019), the one place that decides whose a
      # name is and whether anybody holds it. A framework states its declared names, so one that is absent is
      # FALSE. `class` and `tags` are this library's, and no framework that leaves them out stated that nobody has
      # them: a function that requires one is undecided while no supplier holds it, and off once one does.
      # Whether one does is asked where a reach without an edge is about to be declined, and only once the
      # function's own tuple lacks the formal and all else in its condition holds. No other question opens a
      # supplier: a condition that asks for the name is answered, and a function that has it is served.
      demanded = rec {
        own = builtins.filter (
          k:
          !(
            builtins.isAttrs cnf.nodeKinds && cnf.nodeKinds ? ${k}
            || builtins.isList cnf.nodeKinds && builtins.elem k cnf.nodeKinds
          )
        ) (GT.declaredFor { nodeKinds = [ ]; });
        unheld = k: !(suppliedNames.names ? ${k});
        linksOf = g: g.__tests or [ g.condition ];
        conjuncts = t: if t.__bodyTerm == "All" then builtins.concatMap conjuncts t.items else [ t ];
        # A door node's own condition, the last link of its guard chain, tests the formals without a default.
        # The links before it are the author's: what they ask of a name is a question, never a demand.
        requires =
          g:
          if GT.isDoorId (g.body.id or "") then
            let
              tested = builtins.filter (t: t ? name) (conjuncts (prelude.last (linksOf g)));
            in
            builtins.filter (k: builtins.any (t: t.name == k) tested) own
          else
            [ ];
        # Whether `g`, which does not hold at `t`, lacks nothing there but formals nobody holds. The links are read
        # again in the order written, so nothing is read that the decision did not read.
        lacksAt =
          t: g:
          let
            missing = builtins.filter (k: !(t.context ? ${k})) (requires g);
            others =
              prelude.init (linksOf g)
              ++ builtins.filter (t: !(t ? name && builtins.elem t.name missing)) (
                conjuncts (prelude.last (linksOf g))
              );
          in
          missing != [ ]
          && builtins.all (condition: holdsAt t.context { inherit condition; }) others
          && builtins.all unheld missing;
        # A decline: decided FALSE, and not for want of a formal nobody holds.
        offAt = t: g: decideAt t.context g == false && !(lacksAt t g);
        # The definitions of an aspect that require one, by aspect.
        among = builtins.mapAttrs (
          _: builtins.filter (g: g != null && !(g ? writtenAtClassKey) && requires g != [ ])
        ) defsOf;
        # One of several definitions that holds at no tuple it is tried at, and is undecided at one.
        openFor =
          s: g:
          let
            tried = [ s ] ++ builtins.filter (t: crossesFor s t g) s.descendants;
          in
          !(builtins.any (t: holdsAt t.context g) tried) && builtins.any (t: lacksAt t g) tried;
        open = s: a: builtins.any (openFor s) among.${a};
      };
      decideAt = GT.decide cnf suppliedNames;
      holdsAt = context: g: decideAt context g == true;
      mintAt = mint alike cnf suppliedNames;
      rdoor = "gen-aspects.instancesFor";
      set =
        xs:
        builtins.listToAttrs (
          map (x: {
            name = x;
            value = null;
          }) xs
        );
      unique = xs: if builtins.length xs < 2 then xs else builtins.attrNames (builtins.groupBy (x: x) xs);
      inOrder =
        xs:
        if builtins.length xs < 2 then
          xs
        else
          map (x: x.key) (
            builtins.genericClosure {
              startSet = map (key: { inherit key; }) xs;
              operator = _: [ ];
            }
          );
      # What a holder leads to, each `{ m; pos; }` by where it stands in the holder's list, as it is written.
      asWritten = xs: map (x: x.m) (builtins.sort (a: b: beforePos a.pos b.pos) xs);
      # A holder's children where functions are written in its list: `own`, those of the aspects that it includes, and
      # `placed`, the instances of these functions, each with its place. Null where it holds none.
      childrenIn =
        final: openAt: n:
        let
          inner = builtins.groupBy (h: h.holder) (final.inner.${n} or [ ]);
        in
        id: k:
        if !(inner ? ${id}) then
          null
        else
          let
            stands = m: !(openAt.${n} ? ${id}) || m.aspect != final.seen.${id}.aspect;
          in
          {
            own = builtins.filter stands k.children;
            placed = builtins.filter (x: stands x.m) (builtins.concatMap (h: h.made) inner.${id});
          };
      beforePos =
        a: b:
        if b == [ ] then
          false
        else if a == [ ] then
          true
        else if builtins.head a != builtins.head b then
          builtins.head a < builtins.head b
        else
          beforePos (builtins.tail a) (builtins.tail b);
      # A target is an aspect's id, or a function written in a plain aspect's list, which has one as its `key`.
      targetId = x: x.key or x;
      # the same for targets
      once =
        xs:
        if builtins.all builtins.isString xs then
          unique xs
        else
          builtins.attrValues (
            builtins.listToAttrs (
              map (x: {
                name = targetId x;
                value = x;
              }) xs
            )
          );

      # ── the doors ──
      supplied =
        src: k:
        builtins.isString src
        && suppliers ? ${src}
        && builtins.isAttrs suppliers.${src}
        && suppliers.${src} ? ${k};
      tupleOf =
        door: t:
        let
          fields = [ "sources" ];
          r = prelude.checkOptions door fields (prelude.checkRequired door fields t);
          unsupplied = builtins.filter (k: !(supplied r.sources.${k} k)) (builtins.attrNames r.sources);
        in
        if !(builtins.isAttrs r.sources) then
          throw "${door}: `sources` must be an attrset mapping each context key to its supplier's identity, not a ${builtins.typeOf r.sources}."
        else if unsupplied != [ ] then
          throw "${door}: key(s) ${
            prelude.concatStringsSep ", " (map (k: "'${k}'") unsupplied)
          } name a source that `suppliers` holds no value for under that key; a context value is supplied as `suppliers.<source>.<key>`, never beside the scope."
        else
          {
            inherit (r) sources;
            # derived, never handed (gate C-1): one source names one value per key
            context = builtins.mapAttrs (k: src: suppliers.${src}.${k}) r.sources;
          };
      # A lookup supplies a direct argument. Only sources declare independent
      # holds. Check both maps before merging so a bad overlapping entry cannot
      # disappear behind the authoritative hold. Values stay lazy in suppliers.
      withLookup =
        door: r:
        let
          held = tupleOf door { inherit (r) sources; };
          extra = tupleOf door { sources = r.lookup; };
          overlap = builtins.intersectAttrs held.sources extra.sources;
          conflict = builtins.filter (k: held.sources.${k} != extra.sources.${k}) (
            builtins.attrNames overlap
          );
        in
        if !(builtins.isAttrs r.lookup) then
          throw "${door}: `lookup` must be an attrset mapping each context key to its supplier's identity, not a ${builtins.typeOf r.lookup}."
        else if conflict != [ ] then
          throw "${door}: `lookup` and `sources` disagree on `${builtins.head conflict}`."
        else
          {
            sources = extra.sources // held.sources;
            context = extra.context // held.context;
            holds = held.sources;
            lookupOnly = builtins.attrNames (builtins.removeAttrs extra.sources (builtins.attrNames overlap));
          };
      scopeOf =
        n: s:
        let
          door = "${rdoor} (node '${n}')";
          r =
            prelude.checkOptions door
              [
                "members"
                "sources"
                "lookup"
              ]
              (
                prelude.checkRequired door [
                  "members"
                  "sources"
                ] s
              );
          unknown = builtins.filter (
            m: !(builtins.isString m && (core.walkNodeData ? ${m} || nodeData ? ${m}))
          ) r.members;
          m = builtins.head unknown;
        in
        let
          t = if r ? lookup then withLookup door r else tupleOf door { inherit (r) sources; };
          io = innerOf (t.holds or t.sources);
          ds = neighbourhood door null t io;
          # An ancestor is already represented in its descendant's coordinate.
          # Unrelated chains cannot shadow one another, even at unequal depths.
          coordinates = map (k: chains.${byIdentity.${t.sources.${k}}}.sources) io.inner;
          clash = builtins.concatMap (
            coord:
            builtins.filter (k: t.sources ? ${k} && t.sources.${k} != coord.${k}) (builtins.attrNames coord)
          ) coordinates;
        in
        # THE NODE DOOR: a node never binds a key against the coordinate of an entity it binds (an
        # override is written on a containment record, where it shadows), and its descendants are
        # checked whether or not a fan-out reads them. A miskeyed entity refuses first.
        if builtins.seq ds (clash != [ ]) then
          throw "${door}: binds `${builtins.head (builtins.sort builtins.lessThan clash)}` to another source than the containment coordinate of an entity it binds; a node reads its entities' coordinates, and a binding is overridden only on a containment record, where it shadows."
        else
          builtins.seq (builtins.foldl' (_: d: builtins.seq d null) null ds) (
            t
            // {
              members =
                if !(builtins.isList r.members) then
                  throw "${door}: `members` must be a list of facts ids, not a ${builtins.typeOf r.members}."
                else if unknown != [ ] then
                  throw "${door}: member ${
                    if builtins.isString m then "'${m}'" else "of type ${builtins.typeOf m}"
                  } is not a node of this tree; a member is a `graphFacts` node id (resolve a local key through `nodeIdOf`)."
                else
                  r.members;
              inherit (io) inner;
              # crosses asks only which names are bound, never for a winning source.
              bound = builtins.zipAttrsWith (_: _: true) ([ (t.holds or t.sources) ] ++ coordinates);
              descendants = ds;
            }
          );
      # THE CONTAINMENT (den-hoag-8g2rn). `containment.<identifier> = { parent; key; identity; marked; bindings; }`
      # is the entity graph's ONE-STEP containment, handed as data: each entity once, under its
      # IDENTIFIER (ADR-0016 r5's readable vertex name), with its parent's identifier (null at a root),
      # the key it binds, its minted identity, and whether it carries the ISOLATION mark (ADR-0026;
      # den-hoag-esbvg §2.2: every member is a boundary, and a marked one is entered by no walk). The transitive view is DERIVED here, never handed.
      edoor = x: "${rdoor} (containment '${x}')";
      efields = [
        "parent"
        "key"
        "identity"
        "marked"
        "bindings"
      ];
      entities =
        if !(builtins.isAttrs containment) then
          throw "${rdoor}: `containment` must be an attrset `<identifier> = { parent; key; identity; marked; bindings; }`, not a ${builtins.typeOf containment}."
        else
          builtins.mapAttrs (
            x: e:
            let
              r = prelude.checkOptions (edoor x) efields (prelude.checkRequired (edoor x) efields e);
            in
            if !(r.parent == null || builtins.isString r.parent && containment ? ${r.parent}) then
              throw "${edoor x}: `parent` must be null (a root) or the identifier of an entity of `containment`."
            else if !(builtins.isString r.key) then
              throw "${edoor x}: `key` must be the coordinate the entity binds, a string, not a ${builtins.typeOf r.key}."
            else if !(builtins.isAttrs r.bindings) then
              throw "${edoor x}: `bindings` must be an attrset `<key> = <source>` of the argument bindings declared at this entity, not a ${builtins.typeOf r.bindings}."
            else if !(builtins.isBool r.marked) then
              throw "${edoor x}: `marked` must be a bool, not a ${builtins.typeOf r.marked}."
            else if r.identity == x then
              throw "${edoor x}: is keyed by its own identity; key it by the entity's identifier, which orders siblings (an identity is a hash, and no order may depend on it, ADR-0016 r5)."
            else
              r
          ) containment;
      # identity → identifier; one entity per identity
      byIdentity =
        let
          xs = builtins.attrNames entities;
          idx = builtins.groupBy (x: entities.${x}.identity) xs;
          dup = builtins.filter (i: builtins.length idx.${i} > 1) (builtins.attrNames idx);
        in
        if dup != [ ] then
          throw "${rdoor}: containment entities ${
            names (map (x: "'${x}'") idx.${builtins.head dup})
          } carry one identity; an entity has one identifier."
        else
          builtins.mapAttrs (_: builtins.head) idx;
      # the up-walk from x, x first; it ends at a root or, on a cycle, at a revisit
      upOf =
        x:
        builtins.genericClosure {
          startSet = [ { key = x; } ];
          operator =
            p: if entities.${p.key}.parent == null then [ ] else [ { key = entities.${p.key}.parent; } ];
        };
      # what an entity binds itself: its key, and the argument bindings declared at it
      ownOf = y: entities.${y}.bindings // { ${entities.${y}.key} = entities.${y}.identity; };
      # The refusal of a key bound twice along the chain `up` (x first): walking up from x, the first
      # ancestor `y` that binds a key already bound below it, where that key is `y`'s entity key or
      # the entity key of one below it, names the lowest entity `z` binding the key. Reached only on a
      # chain `chains` found clashing, so its walk over the whole chain is paid once, by the refusal.
      clashOf =
        up:
        builtins.foldl'
          (
            acc: y:
            let
              below = acc.levels;
              again = builtins.filter (
                k: acc.sources ? ${k} && (k == entities.${y}.key || builtins.elem k below)
              ) (builtins.attrNames (ownOf y));
              k = builtins.head again;
              z = prelude.findFirst (z: (ownOf z) ? ${k}) null up;
            in
            if again != [ ] then
              throw "${edoor z}: entity key `${k}` is bound by '${z}' and again by its ancestor '${y}'; an entity key is bound once along containment (an argument binding re-declared there shadows)."
            else
              {
                sources = ownOf y // acc.sources;
                levels = below ++ [ entities.${y}.key ];
              }
          )
          {
            sources = { };
            levels = [ ];
          }
          up;
      chains = builtins.mapAttrs (
        x: _:
        let
          up = map (p: p.key) (upOf x);
          top = entities.${prelude.last up};
          e = entities.${x};
          own = ownOf x;
          # the parent's chain; acyclic whenever this one is, being its suffix
          p = if e.parent == null then null else chains.${e.parent};
          # Whether a key is bound twice along the chain where either binding is an entity's key:
          # the parent's chain clashes, or x binds a key an ancestor binds and that key is x's own
          # entity key or an ancestor's. A clash among the ancestors is the parent's; one through x
          # pairs x with an ancestor, and every other binding of x's own key is an ancestor's.
          clashes =
            p != null
            && (
              p.clashes
              || builtins.any (k: p.sources ? ${k} && (k == e.key || builtins.elem k p.levels)) (
                builtins.attrNames own
              )
            );
        in
        if top.parent != null then
          throw "${edoor x}: its parent chain is a cycle through '${top.parent}'; containment is a forest."
        else
          {
            inherit up clashes;
            # the entity's coordinate: its own key and argument bindings and every ancestor's. An
            # argument binding inherits down containment, and one re-declared below SHADOWS the
            # ancestor's for the re-declaring entity and its descendants, as a new binding id (gen-scope
            # `argumentBinding`, R10). An ENTITY key is a level and is bound once: a key bound twice
            # along the chain refuses when either binding is an entity's key. Built on the parent's
            # coordinate, so each entity adds its own bindings once.
            sources =
              if clashes then
                (clashOf up).sources
              else if p == null then
                own
              else
                p.sources // own;
            # the entity keys along the chain, the LEVELS a fan-out from an ancestor crosses
            levels = map (y: entities.${y}.key) up;
            # The nearest entity, from x up, that declares an argument: two entities of one chain that
            # agree on it read the same arguments.
            declares =
              if e.bindings != { } then
                x
              else if p == null then
                null
              else
                p.declares;
          }
      ) entities;
      # the ancestors x reaches walking up, never leaving a marked entity: `up` after x, to the first
      # marked entity inclusive
      reachUp =
        x:
        let
          up = chains.${x}.up;
          len = builtins.length up;
          # the first index past the reach: the end of the chain, or one past the first marked entity
          endAt = i: if i >= len || entities.${builtins.elemAt up (i - 1)}.marked then i else endAt (i + 1);
        in
        builtins.genList (j: builtins.elemAt up (j + 1)) (endAt 1 - 1);
      # a descendant's tuple carries its whole coordinate, and `own`, the key it binds itself
      dTuple = builtins.mapAttrs (
        x: _: tupleOf (edoor x) { inherit (chains.${x}) sources; } // { inherit (chains.${x}) levels; }
      ) entities;
      # The descendant y AS READ FROM x: y's entities, and x's own arguments. An argument is read at the
      # entity the part was asked for, so a value declared below x is not seen from x (den-hoag-8g2rn).
      argsOf = x: removeAttrs chains.${x}.sources chains.${x}.levels;
      asReadFrom =
        x: y:
        let
          c = chains.${y};
        in
        tupleOf (edoor y) { sources = removeAttrs c.sources (builtins.attrNames (argsOf y)) // argsOf x; }
        // {
          inherit (c) levels;
          original = y;
        };
      # THE DERIVED VIEW: identity of x → { <identifier of each descendant> = its tuple }, transitive
      # over `parent`, never entering a marked entity; siblings in identifier order by construction.
      dView =
        builtins.mapAttrs
          (
            _: ps:
            builtins.listToAttrs (
              map (p: {
                name = p.y;
                value =
                  if chains.${p.x}.declares == chains.${p.y}.declares then dTuple.${p.y} else asReadFrom p.x p.y;
              }) ps
            )
          )
          (
            builtins.groupBy (p: entities.${p.x}.identity) (
              builtins.concatMap (y: map (x: { inherit x y; }) (reachUp y)) (builtins.attrNames entities)
            )
          );
      # THE NEIGHBOURHOOD. A tuple's neighbourhood is the descendants of every INNERMOST bound entity
      # (one no other bound entity is contained in), intersected, in identifier order. An ancestor the
      # tuple also binds is implied by containment, so its view, which a mark below it narrows, does not
      # narrow its descendant's. A source that is no entity constrains nothing; a tuple binding none has
      # no neighbourhood. A descendant that rebinds a key the tuple binds refuses, and so does a tuple
      # binding an entity under another key than its own.
      # The keys of `srcs` whose source is a containment entity (`held`, by IDENTITY, never by name), and
      # those whose entity no other held entity is contained in (`inner`): the one definition the
      # neighbourhood and the published `innermost` view both read.
      innerOf =
        srcs:
        let
          held = builtins.filter (k: byIdentity ? ${srcs.${k}}) (builtins.attrNames srcs);
          xOf = k: byIdentity.${srcs.${k}};
        in
        {
          inherit held;
          inner = builtins.filter (
            k: !(builtins.any (j: j != k && builtins.elem (xOf k) (builtins.tail chains.${xOf j}.up)) held)
          ) held;
        };
      # What a tuple's fan-out hands on: `below`, the entities under all of its innermost ones, as read from
      # `asked`, the entity the parts were asked for (null: the tuple's own innermost one). A tuple that
      # reached further down still reads the arguments there. The arguments the tuple holds and `asked` does
      # not, bound at the node or handed in by a call, hold below too. Two innermost entities share no
      # descendant (containment is a forest), so the head stands for all of them.
      asAsked =
        asked: t: held: inner: below:
        let
          innermost = byIdentity.${t.sources.${builtins.head inner}};
          root = if asked == null then innermost else asked;
          found = builtins.attrValues (
            if root == innermost then
              below
            else
              builtins.mapAttrs (y: _: dView.${entities.${root}.identity}.${y} or (asReadFrom root y)) below
          );
          reader = chains.${root}.sources;
          own = prelude.filterAttrs (k: src: (reader.${k} or null) != src) (removeAttrs t.sources held);
        in
        if own == { } then
          found
        else
          map (
            d:
            let
              more = removeAttrs own d.levels;
            in
            d
            // {
              sources = d.sources // more;
              context = d.context // builtins.intersectAttrs more t.context;
            }
          ) found;
      neighbourhood =
        door: asked: t:
        { held, inner }:
        let
          miskeyed = builtins.filter (k: entities.${byIdentity.${t.sources.${k}}}.key != k) held;
          maps = map (k: dView.${t.sources.${k}} or { }) inner;
          below = builtins.foldl' (acc: m: builtins.intersectAttrs m acc) (builtins.head maps) (
            builtins.tail maps
          );
          cands = if below == { } then [ ] else asAsked asked t held inner below;
          # The keys the tuple binds that the descendant binds to another source, in name order. Only
          # entity keys can be rebound (a shadowing argument binding is the descendant's own), and the
          # level test, linear in depth, runs last, on a key already found rebound.
          rebinds =
            let
              keys = builtins.attrNames t.sources;
            in
            d:
            builtins.filter (
              k: d.sources ? ${k} && t.sources.${k} != d.sources.${k} && builtins.elem k d.levels
            ) keys;
          checked =
            d:
            if rebinds d == [ ] then
              d
            else
              throw "${door}: a descendant of the tuple binds `${builtins.head (rebinds d)}` to another source than the tuple does; a descendant extends its ancestor's bindings and never rebinds one.";
        in
        if miskeyed != [ ] then
          throw "${door}: binds `${builtins.head miskeyed}` to containment entity '${
            byIdentity.${t.sources.${builtins.head miskeyed}}
          }', whose key is `${entities.${byIdentity.${t.sources.${builtins.head miskeyed}}}.key}`."
        else if held == [ ] then
          [ ]
        else if t ? received then
          # Q1: intersect ALL held roots above. Only a level received by this vertex
          # can exclude a shadowing descendant. Every held entity is an ancestor
          # of every candidate (directly or through an innermost held entity).
          # An unrelated supplier or a node-only level still takes the named refusal.
          builtins.filter (
            d:
            let
              changed = rebinds d;
            in
            changed == [ ]
            || (
              if builtins.all (k: t.received ? ${k} && byIdentity ? ${t.sources.${k}}) changed then
                false
              else
                builtins.seq (checked d) false
            )
          ) cands
        else
          map checked cands;
      sc =
        if !(builtins.isAttrs suppliers) then
          throw "${rdoor}: `suppliers` must be an attrset `<source identity>.<key> = <value>`, not a ${builtins.typeOf suppliers}."
        else if !(builtins.isAttrs scopes) then
          throw "${rdoor}: `scopes` must be an attrset of node scopes, not a ${builtins.typeOf scopes}."
        else
          builtins.mapAttrs scopeOf scopes;
      nodeNames = builtins.attrNames sc;

      # THE COORDINATES EVERY READER OF AN INSTANCE READS ALIKE (den-hoag-m4ows). The entry of an instance is
      # shared by the nodes that reach it, so it holds nothing they differ in. A coordinate each of them binds
      # to one source is no difference: a part that reads past the instance by such coordinates alone is
      # content of the entry. What it includes by name loses nothing by that, since each of those nodes binds
      # the coordinate itself. So the entry is a function of the id within one relation, not across two.
      # A node reaches an instance of entity x from an entity at, above or below x: `readersOf` counts every
      # such node, whether or not it lists the aspect, so a coordinate it answers is alike for those that do.
      nodesAt = builtins.groupBy (r: r.x) (
        builtins.concatMap (
          n:
          map
            (k: {
              x = byIdentity.${sc.${n}.sources.${k}};
              inherit n;
            })
            (
              sc.${n}.inner
              ++ builtins.filter (k: byIdentity ? ${sc.${n}.sources.${k}}) (sc.${n}.lookupOnly or [ ])
            )
        ) nodeNames
      );
      nodesBelow = builtins.groupBy (r: r.x) (
        builtins.concatMap (
          r:
          map (x: {
            inherit x;
            inherit (r) n;
          }) (builtins.tail chains.${r.x}.up)
        ) (builtins.concatLists (builtins.attrValues nodesAt))
      );
      valid = prelude.filterAttrs (_: src: src != null);
      readersOf = builtins.mapAttrs (
        x: _:
        valid (
          oneSource (
            map (r: r.n) (builtins.concatMap (y: nodesAt.${y} or [ ]) chains.${x}.up ++ nodesBelow.${x} or [ ])
          )
        )
      ) entities;
      # per coordinate these nodes bind: whether each binds it, and all to one source
      oneSource =
        ns:
        builtins.mapAttrs (
          _: srcs:
          if
            builtins.length srcs == builtins.length ns && builtins.all (src: src == builtins.head srcs) srcs
          then
            builtins.head srcs
          else
            null
        ) (builtins.zipAttrsWith (_: srcs: srcs) (map (n: sc.${n}.sources) ns));
      everyNode = oneSource nodeNames;
      alike =
        formals: sources:
        let
          of = map (src: readersOf.${byIdentity.${src}}) (
            builtins.filter (src: byIdentity ? ${src}) (builtins.attrValues formals)
          );
        in
        builtins.filter (
          k:
          !(formals ? ${k})
          && builtins.any (o: (o.${k} or null) != null) (if of == [ ] then [ everyNode ] else of)
        ) (builtins.attrNames sources);

      # ── what a node is ──
      # A guard record or carrier: the shapes `instanceOf` mints.
      mintable = v: (v.__guard or false) == true;
      termGuard = v: (v.__guard or false) == true && v ? condition;
      walkIds = builtins.mapAttrs (
        a: v:
        if (v.__guard or false) == true && builtins.intersectAttrs guardFields v != { } then
          types.aspectId origin (declaredGuard a v)
        else
          types.aspectId origin v
      ) core.walkNodeData;
      inherit (core) guardFields;
      # A guard, or a function, that `aspects.b = config.aspects.a // { … };` gives fields: none of them is delivered,
      # whether it holds or not.
      declaredGuard =
        a: v:
        if core.guardSays v == [ ] then
          v
        else
          throw (
            "${rdoor}: aspect '${a}' is an edit of a guard or a function, and its ${
              prelude.concatStringsSep ", " (map (k: "`${k}`") (core.guardSays v))
            } would be lost. "
            + "Write what it adds as a definition beside the guard, for example `aspects.fresh = mkMerge [ config.aspects.role { nixos.marks = [ \"new\" ]; } ];`, or declare the changed aspect by itself."
          );
      aspectIdOf = builtins.mapAttrs (_: types.aspectId origin) nodeData;

      # what the site of an include by value says of the copy
      ofCopy = {
        given = null;
        sites = null;
        edited = null;
      };
      localsWith =
        keyed:
        let
          walk =
            pos: sites:
            builtins.concatLists (
              prelude.imap0 (
                i: s:
                let
                  at = pos ++ [ i ];
                in
                if s.kind == "local" then
                  [
                    (
                      if keyed then
                        {
                          key = s.target;
                          pos = at;
                        }
                        // (if s ? given then builtins.intersectAttrs ofCopy s else { })
                      else
                        s.target
                    )
                  ]
                else if s.kind == "content" then
                  walk at s.sites
                else
                  [ ]
              ) sites
            );
        in
        walk [ ];
      missingTarget =
        id:
        throw (
          "${rdoor}: gen-aspects could not resolve the placed guard at '${id}'. "
          + "A named include with a guard can have several sightings but only one guard declaration. "
          + "Declare the guard separately and include it by key. "
          + "If it is a function that you wrote in a plain definition of an aspect which another definition writes as a "
          + "function, write the plain definition as a function too, or make an aspect of the written function and "
          + "include that by name."
        );
      paramsFrom =
        local: ids:
        map (x: if x ? guard then x else x.key) (
          builtins.filter
            (
              x:
              x ? guard || mintable (core.walkNodeData.${x.key} or (nodeData.${x.key} or (missingTarget x.key)))
            )
            (
              builtins.genericClosure {
                startSet = map (key: { inherit key; }) ids;
                operator =
                  x:
                  if x ? guard then
                    [ ]
                  else if core.walkNodeData ? ${x.key} then
                    if isGuardLeaf core.walkNodeData.${x.key} then
                      [ ]
                    else if local then
                      placedRequests.${x.key}
                    else
                      localsWith true core.walkSitesOf.${x.key}
                  else if local || !(nodeData ? ${x.key}) then
                    missingTarget x.key
                  else if isGuardLeaf nodeData.${x.key} then
                    [ ]
                  else
                    localsWith true includeSitesOf.${x.key};
              }
            )
        );
      # What static includes lead to, in the order they are written: for the `holders` of one round at a receiver, each
      # `{ name; holder; kids; }`. `decisions` says whose body each static aspect has, by the edge that first led to it in this
      # round or one before (`prior`), and whether one of them is a copy; the edge to a copy with a list has its `children` too. `exits`
      # gives each holder by name the functions it leads to.
      holderOf = e: e.x.holder or (e.list.holder or e.list.of.key);
      # What the rounds decided, as sets of different sizes: a set is joined only with one that is no larger, so that a
      # round copies little of what stands. Each address is in one of them.
      decidedIn = winners: { key, ... }: builtins.any (w: w.set ? ${key}) winners;
      winnerOf =
        winners: { key, ... }@x: (builtins.head winners).set.${key} or (winnerOf (builtins.tail winners) x);
      joined =
        winners: size: set:
        if winners == [ ] || (builtins.head winners).size > size then
          [ { inherit size set; } ] ++ winners
        else
          joined (builtins.tail winners) (size + (builtins.head winners).size) (
            (builtins.head winners).set // set
          );
      plainWalk =
        local: receiver: prior: holders:
        let
          renderPlace = e: "${holderOf e}/includes/${prelude.concatStringsSep "/" (map toString e.x.pos)}";
          canonicalKids =
            { key, ... }:
            if core.walkNodeData ? ${key} then
              if isGuardLeaf core.walkNodeData.${key} then
                [ ]
              else if local then
                placedRequests.${key}
              else
                localsWith true core.walkSitesOf.${key}
            else if local || !(nodeData ? ${key}) then
              missingTarget key
            else if isGuardLeaf nodeData.${key} then
              [ ]
            else
              localsWith true includeSitesOf.${key};
          kidsOf =
            x:
            if !(x ? given) then
              canonicalKids x
            else if local then
              requestsOf (core.targetsIn (x.given.includes or [ ]) x.sites)
            else
              localsWith true x.sites;
          isParam =
            x:
            x ? guard
            || (
              if core.walkNodeData ? ${x.key} then
                (core.walkNodeData.${x.key}.__guard or false) == true
              else
                mintable (nodeData.${x.key} or (missingTarget x.key))
            );
          entry = x: x.given or (core.walkNodeData.${x.key} or nodeData.${x.key});
          shape = x: core.lookOf (entry x) (x.sites or (core.localSites.${x.key} or includeSitesOf.${x.key}));
          # What stands below a body of an earlier round was compared there. It is walked again for its functions alone.
          walk =
            asking: decided:
            import ./preorder.nix {
              ends = x: isParam x || (if x ? given then x.sites else canonicalKids x) == [ ];
              below =
                x: list: up:
                if decidedIn decided x then
                  if asking then
                    {
                      kids = (winnerOf decided x).children or (canonicalKids x);
                      again = true;
                      top = list.top or x.pos;
                      inherit up;
                    }
                  else
                    null
                else
                  {
                    kids = kidsOf x;
                    of = x;
                    top = list.top or x.pos;
                    inherit up;
                  };
            };
          paramAt = { value, ... }: paramOf value;
          paramOf = { x, ... }: isParam x;
          alone = holders == [ ] || builtins.tail holders == [ ];
          before = prior.winners;
          met = walk alone before holders;
          new = builtins.filter (i: i ? name && !(decidedIn before i) && !(paramAt i)) met;
          winners =
            if new == [ ] then
              before
            else
              joined before (builtins.length new) (
                builtins.listToAttrs (
                  if !copied then
                    new
                  else
                    map (
                      i:
                      if i.value.x ? given && i.value.x.sites != [ ] then
                        {
                          inherit (i) name;
                          value = i.value // {
                            children = kidsOf i.value.x;
                          };
                        }
                      else
                        i
                    ) new
                )
              );
          copied = builtins.any (e: e ? x && e.x ? given) met;
          # Each later edge to an aspect that is here or there a copy, held to the body the aspect has.
          alike =
            e:
            !(e ? x)
            || e.list ? again
            || paramOf e
            || (
              let
                inherit (e) x;
                first = winnerOf winners x;
                field =
                  if builtins.attrNames (entry first.x) != builtins.attrNames (entry x) then
                    "keys"
                  else if shape first.x != shape x then
                    "includes"
                  else
                    null;
              in
              (first.key == e.key && !(decidedIn before x))
              || !(first.x ? given || x ? given)
              || field == null
              || throw (
                "${rdoor}: receiver '${receiver}' reaches '${x.key}' at '${renderPlace first}' and '${renderPlace e}' with different ${field}. "
                + "Declare the changed aspect separately, for example `aspects.fresh.nixos.marks = [ \"new\" ];`, then include `config.aspects.fresh`."
              )
            );
          decisions =
            if (copied || prior.copied) && !(builtins.all alike met) then
              null
            else
              {
                inherit winners;
                copied = copied || prior.copied;
              };
          exitsOf =
            answer:
            let
              ps = builtins.filter (i: i ? name && paramAt i) answer;
            in
            {
              params = map (i: if i.value.x ? guard then i.value.x else i.key) ps;
              asked = builtins.listToAttrs (
                prelude.imap0 (n: i: {
                  name = i.key;
                  value = (i.value.list.top or i.value.x.pos) ++ [ n ];
                }) ps
              );
            };
        in
        {
          inherit decisions;
          exits = builtins.listToAttrs (
            map (h: {
              inherit (h) name;
              value = exitsOf (if alone then builtins.seq decisions met else walk true decisions.winners [ h ]);
            }) holders
          );
        };
      # ── a vertex: one record per mint, whose body is classified once ──
      # The supplier numbering belongs to the relation. Each path reuses the same digit selectors.
      sourceNames = builtins.attrNames suppliers;
      sourceCount = builtins.length sourceNames;
      pages =
        let
          high = size: if size >= sourceCount then builtins.div size 16 else high (size * 16);
        in
        high 256;
      selectSource = builtins.listToAttrs (
        builtins.genList (i: {
          name = builtins.elemAt sourceNames i;
          value =
            let
              walk =
                place:
                let
                  digit = builtins.bitAnd (builtins.div i place) 15;
                  next = walk (builtins.div place 16);
                in
                if place == 1 then t: builtins.elemAt t digit else t: next (builtins.elemAt t digit);
            in
            walk pages;
        }) sourceCount
      );
      sourceTable =
        leaf:
        let
          build =
            place: base:
            builtins.genList (
              i:
              if place == 1 then
                leaf (builtins.elemAt sourceNames (base + i))
              else
                build (builtins.div place 16) (base + i * place)
            ) 16;
        in
        build pages 0;

      # Recover the common extra coordinates for parts that fold in place.
      common =
        formals:
        let
          groups = map (src: readersOf.${byIdentity.${src}}) (
            builtins.filter (src: byIdentity ? ${src}) (builtins.attrValues formals)
          );
        in
        if groups == [ ] then
          valid everyNode
        else if builtins.length groups == 1 then
          builtins.head groups
        else
          builtins.zipAttrsWith (_: xs: builtins.head xs) groups;
      shared =
        keys: make:
        let
          at =
            rest: ss:
            if rest == [ ] then
              let
                sources = common ss // ss;
                context = builtins.mapAttrs (k: src: suppliers.${src}.${k}) sources;
              in
              make { inherit sources context; }
            else
              let
                k = builtins.head rest;
                more = at (builtins.tail rest);
                table = sourceTable (src: more (ss // { ${k} = src; }));
                absent = more ss;
              in
              actual: if actual ? ${k} then selectSource.${actual.${k}} table else absent;
          root = at keys { };
        in
        actual: builtins.foldl' (step: _: step actual) root keys;

      # The structural firing is shared. Keep the arrival tuple on the edge for nested reader agreement.
      named = builtins.mapAttrs (
        a: v:
        let
          g = GT.checkGuardIn null (v.meta.loc or [ a ]) cnf "aspect `${a}`" v;
          keys = GT.derivedReads cnf (if cnf.nodeKinds == null then suppliedNames.names else { }) g;
        in
        shared keys (mintPart a { } (walkIds.${a} or aspectIdOf.${a}) v)
      ) core.walkNodeData;
      askedMint =
        a: t:
        let
          m = if named ? ${a} then named.${a} t.sources else mintOne a t;
        in
        m
        // {
          fired = m.fired // {
            inherit t;
          };
        };

      mintOne =
        a: mintPart a { } (walkIds.${a} or aspectIdOf.${a}) (core.walkNodeData.${a} or nodeData.${a});
      # `as`: { unlisted = true; } where a priority drops the list of these definitions
      mintPart =
        a: as: id: value: t:
        let
          m = mintAt { } id t.context t.sources value;
          i =
            if as ? unlisted then
              m
              // {
                unlisted = true;
                entry = (if cutting then removeAttrs m.entry core.cutKeys else m.entry) // {
                  includes = [ ];
                };
              }
            else if as ? keeps then
              thinnedBy as m
            else
              m;
          tuple = {
            context = builtins.intersectAttrs i.formals t.context;
            sources = builtins.intersectAttrs i.formals t.sources;
          };
        in
        vertexOf a i tuple
          (
            # what the modules alone write has no declared list
            if as ? place || as ? keeps then
              core.partSites a i.entry
            else if as ? placed then
              core.placedSites a value i.entry
            else
              core.instanceSites a i.entry
          )
          (
            value ? fragments
            || (builtins.isString (value.body.id or null) && GT.isDoorId value.body.id)
            # the modules can write a guard into any list they join
            || (value.__keys.vocab.modules.active or false)
          )
          {
            inherit t value;
            loc = value.meta.loc or [ a ];
          }
        // {
          ${if i ? ranks then "ranks" else null} = i.ranks;
        };
      # Of a list, the elements that are `kept`, each where it stood.
      keptOf = kept: prelude.imap0 (i: e: if builtins.elemAt kept i then e else { });
      # `as.keeps`: which elements of its list a part keeps beside the modules' (`oncePerReader`). Where its own list lost
      # (`as.lost`), what it cut with that list is not cut.
      thinned =
        as: entry:
        (if cutting && as.lost then removeAttrs entry core.cutKeys else entry)
        // {
          includes = keptOf as.keeps entry.includes;
        };
      thinnedBy =
        as: m:
        m
        // {
          thin = as;
          entry = thinned as m.entry;
        };
      # A part that loses elements of its list, all but the functions written at a class key or such a function whose
      # key is forced, has the others beside it, as one more instance that is nothing else. They were applied with it,
      # and what stands in them is the same part as in the whole one (`partsOf`). A function that the whole one answered
      # in place is content of that one: where the scope has it anyway it stands for this (`wider`), so that the content
      # is there once, and the row says that nothing else of it is followed.
      liftedPart =
        a: kept: m:
        let
          i = m.minted;
          # A kept class function alone does not carry the definition's list cuts.
          entry =
            if
              cutting
              && builtins.elem true (prelude.imap0 (n: k: k == null && builtins.elemAt kept n) (m.ranks null))
            then
              builtins.intersectAttrs (set core.cutKeys) i.entry // { includes = keptOf kept i.entry.includes; }
            else
              { includes = keptOf kept i.entry.includes; };
          inPlace = prelude.imap0 (n: s: s.kind == "content" && builtins.elemAt kept n) whole;
          whole = core.instanceSites a i.entry;
          shared = builtins.elem true inPlace;
        in
        vertexOf a (
          i
          // {
            inherit entry kept;
            partsOf = i.id;
            # whether the whole one holds content in place that this one has not
            besideOthers = builtins.elem true (
              prelude.imap0 (n: s: s.kind == "content" && !(builtins.elemAt kept n)) whole
            );
            id = classValues.instanceId "${i.id}/lifted/${builtins.toJSON kept}" i.formals;
          }
        ) m.tuple (core.instanceSites a entry) true { inherit (m.fired) t value loc; }
        // {
          ${if shared then "wider" else null} = m;
        };
      # `i`: the minted instance; `tuple`: the bindings it hands on; `fired`: what it was fired from.
      # The walk under cuts reads the places of a body too.
      vertexOf =
        if cutting then
          a: i: tuple: sites: mayHold: fired:
          vertexAt a i tuple sites mayHold fired
          // {
            inherit sites;
            clear = cut.clear i.entry sites;
          }
        else
          vertexAt;
      vertexAt =
        a: i: tuple: sites: mayHold: fired:
        let
          targets = localsWith false sites;
          params = builtins.filter (
            r: mintable (core.walkNodeData.${r} or (nodeData.${r} or (missingTarget r)))
          ) targets;
          plain = builtins.filter (
            r: !(isGuardLeaf (core.walkNodeData.${r} or (nodeData.${r} or (missingTarget r))))
          ) targets;
          plainSites = builtins.filter (
            x: !(isGuardLeaf (core.walkNodeData.${x.key} or (nodeData.${x.key} or (missingTarget x.key))))
          ) localSites;
          localSites = localsWith true sites;
          directPlaces = builtins.listToAttrs (
            map (x: {
              name = x.key;
              value = x.pos;
            }) localSites
          );
        in
        {
          inherit (i)
            id
            formals
            entry
            scope
            ;
          inherit
            tuple
            params
            fired
            ;
          minted = i;
          parts =
            if mayHold && sites != [ ] then
              map (partCell {
                inherit fired tuple;
                id = i.partsOf or i.id;
                aspect = a;
              }) (partsOf [ ] sites (i.entry.includes or [ ]))
            else
              [ ];
          aspect = a;
          # the parametric targets this vertex's tuple decided, admitted or not
          walked = unique params;
          # What its static includes lead to, each asked for at the reaching meet: an aspect by its id, and a function
          # written in a plain aspect's list (a placed guard) as it stands there. Both are for whom the instance is.
          statics =
            if plain == [ ] then
              [ ]
            else if cutting && builtins.any (x: builtins.seq (x.edited or null) false) localSites then
              null
            else if builtins.length plain == 1 then
              closureOf.${builtins.head plain} or (paramsFrom true plain)
            else
              paramsFrom true plain;
          inherit plain plainSites directPlaces;
        };
      argumentDoor =
        n: aspect: loc: scope: id: value: class:
        let
          # The tuple with those arguments bound. The source of one is an identity of its own, minted
          # over the argument's name, the declared position of the function that names it and the node
          # that asks. The refusal names all three, so two instances that differ in one share no id,
          # nor does one with an instance that is supplied.
          withAbsent = absent: t: {
            sources =
              t.sources
              // prelude.genAttrs absent (
                argument:
                identity.hashIdentity "absent-argument" [ "argument" "node" "position" ] (
                  l:
                  {
                    inherit argument;
                    node = n;
                    position = builtins.toJSON loc;
                  }
                  .${l}
                )
              );
            context =
              t.context
              // prelude.genAttrs absent (
                k:
                throw "${rdoor} (node '${n}'): class-argument-absent: aspect `${aspect}` writes a function at class key `${class}` that takes `${k}`, which nothing supplies there. Supply `${k}` at the node or above it, ${
                  if builtins.elem k demanded.own then
                    "or give the argument a default."
                  else
                    "give the argument a default, or write the function in `includes`, where a part whose argument nothing supplies gives nothing."
                }"
              );
          };
          # A class value as a module that takes the absent arguments from the module system it is
          # evaluated in, where that has them (`specialArgs`, then `_module.args`), else the refusal:
          # the function is applied there. Whether one is there is asked where the argument is read.
          servedByModules =
            absent: t: k: v:
            if v == null then
              null
            else
              {
                imports = [
                  {
                    __functionArgs.config = false;
                    __functor =
                      _: args:
                      (mintAt scope id (
                        t.context
                        // prelude.genAttrs absent (a: args.${a} or (args.config._module.args.${a} or t.context.${a}))
                      ) t.sources value).entry.${k};
                  }
                ];
                ${if builtins.isAttrs v && v ? _file then "_file" else null} = v._file;
              };
          # A class value that no tuple can take, its kinds being held apart: content that is refused.
          heldApart =
            kinds: _: v:
            if v == null then
              null
            else
              {
                imports = [
                  (throw "${rdoor} (node '${n}'): class-kinds-separated: aspect `${aspect}` writes a function at class key `${class}` that takes `${builtins.concatStringsSep "`, `" kinds}`, and no entity below holds them together: entities of these kinds stand beside each other there. Write one function for each kind, or mark a name that is an argument `false` in `cnf.nodeKinds`.")
                ];
              };
        in
        {
          inherit withAbsent;
          # The entry of a copy `q` (`classAsks`) minted at the tuple `filled`, its class values put behind
          # the module that takes the absent arguments, or behind the refusal.
          classEntry =
            q: filled: entry:
            entry
            // builtins.mapAttrs (if q ? apart then heldApart q.apart else servedByModules q.absent filled) (
              builtins.intersectAttrs (set classKeysHere) entry
            );
        };
      # WHAT A CLASS MODULE DOES WITH A NAME ITS READER LACKS (den-hoag-zdhzk). One decision, for a function at
      # a class key of a plain aspect (`mintsAt`, `partsAt`) and for one inside a function (`innerAt`).
      #
      # A name is a KIND or an ARGUMENT. A module is content of its class for each entity of the kinds it takes,
      # so a kind that is lacking is a fan over no entity, and the module gives nothing; an argument that is
      # lacking is a hole in a module that is delivered, a refusal by name where it is read. The framework's
      # declaration says which is which (`cnf.nodeKinds`), alone: every name of a list is a kind, an attrset
      # marks each. Whether the fleet happens to hold the name is never asked there.
      classAsks =
        let
          # What a module asks for: the names its condition tests. A name it reads under a default is no demand.
          askOf =
            g:
            let
              names = GT.readsNotTaken cnf { } [ ] (g // { body = g.condition; });
            in
            {
              inherit names;
              guard = g;
            }
            // (
              if cnf.nodeKinds == null then
                { }
              else
                sorted (k: builtins.isList cnf.nodeKinds || cnf.nodeKinds.${k} or true) names
            );
          sorted =
            isKind: names:
            let
              p = builtins.partition isKind names;
            in
            {
              kinds = p.right;
              arguments = p.wrong;
            };
          # With no declaration the records are all there is, read once for the reader: a name an entity below it
          # has as its key is a kind; else one that an entity the module crosses to binds is an argument, and
          # so is one nobody supplies; any other is a kind.
          undeclared =
            names: reaches: s:
            sorted (
              k:
              s.context ? ${k}
              || builtins.any (d: builtins.elem k d.levels) s.descendants
              || (
                suppliedNames.names ? ${k}
                && !(builtins.any (
                  d: d ? original && chains.${d.original}.sources ? ${k} && reaches d
                ) s.descendants)
              )
            ) names;
          byAspect = builtins.mapAttrs (_: askOf) core.walkNodeData;
          byDefinition = builtins.mapAttrs (_: map (g: if g == null then null else askOf g)) defsOf;
          # THE DECISION: `[ { t; absent; } … ]`, the tuples a module is handed to, each with the arguments it
          # lacks there; `[ ]`, for nobody; or one copy `{ t; absent; apart; }` at the reader, whose class is refused.
          # `own`: the reader's tuples, nearest first; `s` is the last of them and holds the descendants;
          # `reaches`: whether a descendant is crossed to. A tuple is taken only where it holds every kind,
          # so no copy has a hole that is not an argument.
          copies =
            asked: own: reaches: s:
            let
              ask = if asked ? kinds then asked else asked // undeclared asked.names reaches s;
              found = copiesWith ask.kinds ask.arguments own reaches s.descendants;
              apart = if s.descendants == [ ] then [ ] else copiesApart ask reaches s;
            in
            if found != [ ] then
              found
            else if apart != [ ] then
              apart
            else
              copiesDemanding ask own reaches s;
          # `class` and `tags` are in no framework's declaration, so none says that they are kinds: a formal
          # that no tuple has and nobody holds is an argument, a hole in a module that is delivered.
          copiesDemanding =
            ask: own: reaches: s:
            let
              holes = builtins.filter (k: builtins.elem k ask.kinds && !(s.context ? ${k})) (
                demanded.requires ask.guard
              );
              handed = copiesWith (builtins.filter (k: !(builtins.elem k holes)) ask.kinds) (
                ask.arguments ++ holes
              ) own reaches s.descendants;
            in
            if holes != [ ] && handed != [ ] && builtins.all demanded.unheld holes then handed else [ ];
          # The reader's own tuple where it holds the kinds, else the descendants that do; a tuple that lacks
          # fewer arguments comes first, so an argument somebody holds there is never a hole.
          copiesWith =
            kinds: arguments: own: reaches: descendants:
            let
              holds = t: builtins.all (k: t.context ? ${k}) kinds;
              here = builtins.filter holds own;
              below = builtins.filter (d: holds d && reaches d) descendants;
            in
            if arguments == [ ] then
              map (t: {
                inherit t;
                absent = [ ];
              }) (if here == [ ] then below else [ (builtins.head here) ])
            else
              let
                copy = t: {
                  inherit t;
                  absent = builtins.filter (k: !(t.context ? ${k})) arguments;
                };
                lacks = q: builtins.length q.absent;
                fewest =
                  qs:
                  let
                    n = builtins.foldl' (n: q: if lacks q < n then lacks q else n) (lacks (builtins.head qs)) qs;
                  in
                  if builtins.length qs < 2 then qs else builtins.filter (q: lacks q == n) qs;
                first = copy (builtins.head here);
                nearer = builtins.filter (q: lacks q < lacks first) (map copy below);
              in
              if here == [ ] then
                fewest (map copy below)
              else if first.absent == [ ] || nearer == [ ] then
                [ first ]
              else
                fewest nearer;
          # Kinds whose entities stand beside each other: a fan over their product, which no tuple holds. It is
          # refused where that product has a member, and gives nothing where it has none.
          copiesApart =
            ask: reaches: s:
            let
              lacking = builtins.filter (k: !(s.context ? ${k}));
              apart = lacking ask.kinds;
            in
            if
              builtins.length ask.kinds > 1
              && builtins.length apart > 1
              && builtins.all (k: builtins.any (d: d.context ? ${k}) s.descendants) apart
              && standTogether apart (builtins.filter reaches s.descendants)
            then
              [
                {
                  t = s;
                  absent = lacking ask.names;
                  inherit apart;
                }
              ]
            else
              [ ];
          # Whether one entity of each of `kinds` can be taken from `tried` so that they agree on every entity
          # above them. `below p` are the sets of kinds that can be taken together under the entity `p` (`""`: the
          # reader), at most one entity to a kind; each entity is visited once.
          standTogether =
            kinds: tried:
            let
              keyOf = d: builtins.head d.levels;
              idOf = d: d.sources.${keyOf d};
              entitiesHere = set (map idOf tried);
              under = builtins.groupBy (
                d:
                let
                  up = d.sources.${builtins.elemAt d.levels 1} or "";
                in
                if builtins.length d.levels > 1 && entitiesHere ? ${up} then up else ""
              ) tried;
              distinct =
                xs:
                builtins.attrValues (
                  builtins.listToAttrs (
                    map (x: {
                      name = builtins.toJSON (builtins.attrNames x);
                      value = x;
                    }) xs
                  )
                );
              below =
                p:
                builtins.foldl' (
                  taken: ds:
                  let
                    more = distinct (builtins.concatMap (d: map (x: x // { ${keyOf d} = null; }) (below (idOf d))) ds);
                  in
                  distinct (
                    taken
                    ++ builtins.concatMap (
                      x: map (y: x // y) (builtins.filter (y: builtins.intersectAttrs x y == { }) more)
                    ) taken
                  )
                ) [ { } ] (builtins.attrValues (builtins.groupBy keyOf (under.${p} or [ ])));
            in
            builtins.any (x: builtins.all (k: x ? ${k}) kinds) (below "");
        in
        {
          inherit
            askOf
            byAspect
            byDefinition
            copies
            ;
        };
      # THE INNER PARTS (den-hoag-m4ows). An instance's entry is a function of its id, so an inner function
      # that reads a coordinate its readers differ in (`alike`) is no content of it: it is an instance of its
      # own, minted for each tuple the holder is reached at (`t`, the one it was fired in before) and an
      # edge of the holder at that node. It is one more instance of the declaration it is written in,
      # as one of several definitions is (`partsAt`), and its id names its place in the holder. What it
      # includes is resolved at the holder's bindings (`tuple`), so a part binds nothing below it
      # that the text written in place did not.
      partsOf =
        pos: sites: elems:
        builtins.concatLists (
          prelude.imap0 (
            i: s:
            let
              at = pos ++ [ i ];
              e = builtins.elemAt elems i;
            in
            if s.kind == "sealed" && e ? __part then
              [
                {
                  inherit at;
                  part = e.__part;
                }
              ]
            else if s.kind != "content" then
              [ ]
            else
              partsOf at s.sites (e.includes or [ ])
          ) sites
        );
      # The part is read as its named spelling is: at the tuple the holder was reached at or at the meet,
      # where it holds; else for each descendant of the meet it crosses to (`mintsAt`); else, decided FALSE
      # everywhere, for nobody. `open`: null, or why the part has no instance here though something is owed:
      # some condition has no decision (`{ }`), so the reader refuses; or the part is a function written at a
      # class key (`writtenAtClassKey`, the mark the door's lowering sets) that is owed with an argument absent
      # (`classAsks`): `unsupplied n` are its instances at node n (`withUnsupplied`). The same function
      # written in `includes` is a part that gives nothing there.
      partCell =
        holder: s:
        let
          place = builtins.concatMap (i: [
            "includes"
            (toString i)
          ]) s.at;
          loc = holder.fired.loc ++ place;
          id = "${holder.id}/${builtins.concatStringsSep "/" place}";
          inherit (s.part) scope;
          value = s.part.guard // {
            meta =
              let
                place' = {
                  inherit loc;
                  file =
                    (core.walkNodeData.${holder.aspect} or (nodeData.${holder.aspect} or (missingTarget holder.aspect)))
                    .meta.file or "<unknown-file>";
                };
              in
              # A part is an aspect of its own, which the modules write into as into any other. Under a property of the list
              # its guard is checked without a vocabulary, so it takes its holder's.
              if
                (holder.fired.value.meta.vocab.modules or holder.fired.value.__keys.vocab.modules or null) != null
                && (s.part.guard.__keys.vocab.modules or null) == null
              then
                place'
                // {
                  vocab = types.moduleAccount.vocabOf holder.fired.value // {
                    nesting = null;
                  };
                }
              else
                place';
          };
          # Handed on below the part: what the holder hands on, and what the part took.
          handedOn = i: t: {
            sources = holder.tuple.sources // i.formals;
            context = holder.tuple.context // builtins.intersectAttrs i.formals t.context;
          };
          build =
            t:
            let
              i = mintAt scope id t.context t.sources value;
            in
            vertexOf holder.aspect i (handedOn i t) (core.partSites holder.aspect i.entry) true {
              inherit t value loc;
            };
          # the same of another reading of the part (`oncePerReader`)
          buildAs =
            as: id: value: t:
            let
              m = mintAt scope id t.context t.sources value;
              i = if as ? keeps then thinnedBy as m else m;
            in
            vertexOf holder.aspect i (handedOn i t) (core.partSites holder.aspect i.entry) true {
              inherit t value loc;
            };
        in
        {
          inherit
            id
            loc
            scope
            value
            handedOn
            build
            buildAs
            ;
          pos = s.at;
          selected = shared (GT.derivedReads cnf (
            if cnf.nodeKinds == null then suppliedNames.names else { }
          ) value) build;
        };
      innerAt =
        local: n: holder: t: meet:
        map (
          s:
          let
            inherit (s)
              id
              loc
              scope
              value
              handedOn
              ;
            made =
              t:
              if !local || cutting && cut.isOwn.${holder.aspect} or false then
                s.build t
              else
                let
                  m = s.selected t.sources;
                in
                m
                // {
                  fired = m.fired // {
                    inherit t;
                  };
                };
            holdsHere = t: holdsAt t.context value;
            # reach follows the names the part itself writes, never those its holder took (T1); a pattern that
            # reads the whole context writes none
            written =
              if GT.isDoorId (value.body.id or "") then
                (builtins.fromJSON value.body.id).nested.reads or null
              else
                null;
            reaches =
              d:
              crosses meet d {
                formals = set (if written != null then written else GT.derivedReads cnf d.context value);
              };
            tried = builtins.filter reaches meet.descendants;
            isClass = value ? writtenAtClassKey;
            copies = classAsks.copies (classAsks.askOf value) [
              t
              meet
            ] reaches meet;
            mints = standing meet (
              once (
                if holdsHere t then
                  [ (made t) ]
                else if isClass then
                  map (q: made q.t) (builtins.filter (q: q.absent == [ ]) copies)
                else if holdsHere meet then
                  [ (made meet) ]
                else
                  map made (builtins.filter holdsHere tried)
              )
            );
            here = sc.${n};
            once =
              if
                isClass
                || !(value.meta.vocab.modules.active or value.__keys.vocab.modules.active or false)
                || holdsHere here
              then
                ms: ms
              else
                oncePerReader n {
                  inherit id value;
                  entities = builtins.filter (
                    d:
                    holdsHere d
                    && crosses here d {
                      formals = set (if written != null then written else GT.derivedReads cnf d.context value);
                    }
                    # the holder's own entity, where it has one
                    && builtins.all (k: !(d.sources ? ${k}) || d.sources.${k} == holder.formals.${k}) (
                      builtins.attrNames holder.formals
                    )
                  ) here.descendants;
                  build = s.buildAs;
                };
          in
          {
            inherit id mints;
            inherit (s) pos;
            open =
              if mints != [ ] || isClass && copies == [ ] then
                null
              else if isClass then
                {
                  inherit loc;
                  unsupplied =
                    n:
                    let
                      inherit (argumentDoor n holder.aspect loc scope id value value.writtenAtClassKey)
                        withAbsent
                        classEntry
                        ;
                    in
                    map (
                      q:
                      let
                        filled = withAbsent q.absent q.t;
                        i = mintAt scope id filled.context filled.sources value;
                        entry = classEntry q filled i.entry;
                      in
                      {
                        inherit loc;
                        inherit (q) absent;
                        m = builtins.head (
                          standing meet [
                            (vertexOf holder.aspect
                              (
                                i
                                // {
                                  inherit entry;
                                  finishClass = classEntry q filled;
                                }
                              )
                              (handedOn (i // { formals = removeAttrs i.formals q.absent; }) q.t)
                              (core.partSites holder.aspect entry)
                              true
                              {
                                t = filled;
                                inherit value loc;
                              }
                            )
                          ]
                        );
                      }
                    ) copies;
                }
              else if builtins.all (d: demanded.offAt d value) ([ meet ] ++ tried) then
                null
              else
                {
                  inherit loc;
                  lacks = builtins.filter demanded.unheld (demanded.requires value);
                };
          }
        ) holder.parts;
      # The plain walk is structural. Only its exits depend on the holder's meet.
      # Of each declaration, the parametric aspects and the placed guards its static closure comes to.
      closureOf = builtins.mapAttrs (a: _: paramsFrom true [ a ]) core.walkNodeData;
      # A descendant is tried only when the aspect takes the coordinate of every LEVEL its chain crosses
      # below what the reading node binds (den-hoag-8g2rn T1, den v1's fan-out): a {dot} aspect does not
      # fan through the user level from a host node, a co-destructured {user, dot} one fans over pairs.
      crosses =
        s: t: m:
        !(t ? levels) || builtins.all (k: s.bound ? ${k} || m.formals ? ${k}) t.levels;
      triedAt = s: a: builtins.filter (t: crosses s t ((a.apply or (mintOne a)) t)) s.descendants;
      classMint =
        a: as: q:
        let
          inherit (q) id value absent;
          loc = value.meta.loc or [ a ];
          inherit (argumentDoor q.reader a loc { } id value q.class) withAbsent classEntry;
          filled = withAbsent absent q.t;
          m = mintPart a as id value filled;
        in
        m
        // {
          entry = classEntry q filled m.entry;
          finishClass = classEntry q filled;
          tuple = {
            sources = removeAttrs m.tuple.sources absent;
            context = removeAttrs m.tuple.context absent;
          };
        };
      # A walked first-order guard with no edge whose condition was decided FALSE at every tuple it was
      # tried at (lib/guard-term.nix `decide`); a refused condition is in neither set (THE DECISION).
      # One of several definitions is judged as a guard of its own, and all of them must be false.
      falseAt = t: a: termGuard (guardValue a) && demanded.offAt t (guardValue a);
      # A function written at a class key is decided wherever it was tried (`classAsks`), under the open
      # world too: with no edge, it is for nobody.
      falseFor =
        s: g:
        g != null
        && (
          g ? writtenAtClassKey
          || builtins.all (t: demanded.offAt t g) (
            [ s ] ++ builtins.filter (t: crossesFor s t g) s.descendants
          )
        );
      declinedOf =
        edges: s: walked:
        builtins.filter (
          a:
          !(edges ? ${a.key or a})
          && (
            if (guardValue a) ? fragments then
              builtins.all (falseFor s) defsOf.${a}
            else
              (guardValue a) ? writtenAtClassKey || builtins.all (t: falseAt t a) ([ s ] ++ triedAt s a)
          )
        ) walked;
      # the scope's tuple when it admits, else each tried descendant that does (one mint per tuple)
      guardValue = a: a.guard or (core.walkNodeData.${a} or nodeData.${a});
      admits = t: v: !(termGuard v) || holdsAt t.context v;
      mintWith =
        mintOne: local: n: s: target:
        if (target.guard or core.walkNodeData.${target} or nodeData.${target}) ? fragments then
          let
            p =
              if
                (target.guard or core.walkNodeData.${target} or nodeData.${target}).meta.vocab.modules.active
                  or false
              then
                spokenParts n s target
              else
                partsAt n s target;
            ms =
              if cutting then
                cut.agreed (target.key or target) (rivals local target p)
              else
                rivals local target p;
          in
          ms
          ++ prelude.optional (
            p.heldByNone
            && ((target.guard or core.walkNodeData.${target} or nodeData.${target}).meta.vocab.modules.active
              or false
            )
            # Definitions that read nothing but what the scope binds, and hold there for nobody, are switched off: the
            # aspect is not there, and nothing of the modules is lost.
            && (
              p.parts != [ ]
              || builtins.any (
                g: builtins.any (k: !(s.context ? ${k})) (GT.derivedReads cnf s.context g)
              ) defsOf.${target}
            )
            && !(demanded.open s target)
          ) (unheldPart s target ms p.parts)
        else
          let
            value = guardValue target;
          in
          if value ? writtenAtClassKey then
            # Its condition asks for names and nothing else, so a tuple that lacks none admits it. Where none
            # does, `classAsks.copies` says who is handed the module with a hole.
            let
              placed = target ? guard;
              a = target.key or target;
              ask = classAsks.byAspect.${a} or (classAsks.askOf value);
              lacksNone = t: builtins.all (k: t.context ? ${k}) ask.names;
              served = builtins.concatMap (
                t:
                if lacksNone t then
                  let
                    m = mintOne target t;
                  in
                  if crosses s t m then [ m ] else [ ]
                else
                  [ ]
              ) s.descendants;
            in
            if lacksNone s then
              [ (mintOne target s) ]
            else if served != [ ] then
              served
            else
              map (
                q:
                classMint a (if placed then { placed = true; } else { }) (
                  q
                  // {
                    id = if placed then types.aspectId origin value else walkIds.${a} or aspectIdOf.${a};
                    inherit value;
                    class = value.writtenAtClassKey;
                    reader = n;
                  }
                )
              ) (classAsks.copies ask [ s ] (d: crossesFor s d value) s)
          else if
            !(value.meta.vocab.modules.active or value.__keys.vocab.modules.active or false)
            || admits sc.${n} value
          then
            # written out, as every aspect without a module takes it
            if admits s value then
              [ (mintOne target s) ]
            else if
              builtins.intersectAttrs guardFields value != { }
              && !(target ? guard)
              && declaredGuard target value == null
            then
              [ ]
            else
              builtins.concatMap (
                t:
                let
                  m = mintOne target t;
                in
                if admits t value && crosses s t m then [ m ] else [ ]
              ) s.descendants
          else
            let
              a = target.key or target;
            in
            oncePerReader n {
              id = if target ? guard then types.aspectId origin value else walkIds.${a} or aspectIdOf.${a};
              inherit value;
              entities = map (m: m.fired.t) (forWhom mintOne target value sc.${n});
              build = as: mintPart a (as // (if target ? guard then { placed = true; } else { }));
            } (forWhom mintOne target value s);
      # A declared guard that does not hold is asked for its fields too: its id, which asks where it holds, is read by nobody.
      forWhom =
        mintOne: target: value: s:
        if admits s value then
          [ (mintOne target s) ]
        else if
          builtins.intersectAttrs guardFields value != { }
          && !(target ? guard)
          && declaredGuard target value == null
        then
          [ ]
        else
          builtins.concatMap (
            t:
            let
              m = mintOne target t;
            in
            if admits t value && crosses s t m then [ m ] else [ ]
          ) s.descendants;
      # EACH OF SEVERAL DEFINITIONS IS FOR WHOM IT SAYS, as a function defined once is, and none is
      # left out because another one holds here. Those that hold at the scope are one instance
      # there. Then, for each entity below it, those that hold for nobody but there are one
      # instance: `{ id; value; t; }`, a definition left out saying nothing in its place.
      # THE MODULES OF AN ASPECT hold for every instance of it, and the firing folds them in (lib/guard.nix). Whether one may
      # write anything, the type says with the aspect's record, for all the modules it mounts (lib/module-account.nix).
      # Where none can, nothing below is asked.
      speaks = v: types.moduleAccount.accountOf v != null;
      # `__silent`: the account that the record had, for the aspects written in its list
      silent =
        v:
        let
          vocab = types.moduleAccount.vocabOf v // {
            modules = null;
          };
        in
        v
        // {
          __silent = types.moduleAccount.accountOf v;
          meta = v.meta // {
            inherit vocab;
          };
          ${if v ? __keys then "__keys" else null} = v.__keys // {
            inherit vocab;
          };
        };
      # The cut keys that a module of `v` may write, where anything is cut at all.
      cutsSpoken =
        v: if cutting then builtins.filter (types.moduleAccount.accountOf v).writes core.cutKeys else [ ];
      withCuts =
        v: cutsAt: bare:
        let
          keys = cutsSpoken v;
        in
        if keys == [ ] then bare else bare // { __cuts = prelude.genAttrs keys cutsAt; };
      # ONE ASPECT FOR SEVERAL ENTITIES. Where a node reads an aspect that holds for entities below it and not for the node,
      # what the modules write belongs to the aspect at that node, once, and not to each entity's instance: they stand in
      # an instance of their own there, and the entities' instances are their definitions alone. With one entity the two
      # are one. It is decided for the node (`entities`: the tuples the aspect holds at below it), not for the way it was
      # reached by, so that two ways to it bring one. `build as id value tuple` mints; `ms`: what this way brings.
      oncePerReader =
        n:
        {
          id,
          value,
          entities,
          build,
        }:
        ms:
        let
          here = sc.${n};
          bare = withCuts value (k: placed.entry.${k} or [ ]) (silent value);
          of = build { } "${id}/bare" bare;
          # as written, and so without what the modules cut, which is told from it
          each = map (build { } "${id}/bare" (silent value)) entities;
          bared = if cutsSpoken value == [ ] then each else map of entities;
          # the entities' instances are minted once where this way brings them all
          parts =
            if
              builtins.length ms == builtins.length entities
              && builtins.all (x: x) (
                prelude.imap0 (i: m: m.fired.t.sources == (builtins.elemAt entities i).sources) ms
              )
            then
              bared
            else
              map (m: of m.fired.t) ms;
          placed =
            build { place = true; } "${id}/place/${builtins.hashString "sha256" (builtins.toJSON here.sources)}"
              (value // { __place = map (m: m.minted.fired.written) each; })
              here;
          rankOf = m: m.minted.ranks;
          least =
            k:
            builtins.foldl' (
              acc: m:
              let
                p = rankOf m k;
              in
              if acc == null || p != null && p < acc then p else acc
            ) null;
          # A list and a class are one contest over the aspect, the modules' and the entities' together.
          before = a: b: a != null && b != null && a < b;
          own = rankOf placed "includes";
          # An entity's list yields to a stronger one of the modules. A function written at a class key only stands in that list
          # (lib/class-functions.nix): it goes where the modules force its class.
          beside =
            b:
            let
              marks = rankOf b null;
              lost = before own (rankOf b "includes");
              keeps = map (k: if k == null then !lost else !(isForced (rankOf placed k))) (
                if marks == null then map (_: null) (b.entry.includes or [ ]) else marks
              );
            in
            if marks == null && !lost || builtins.all (k: k) keeps then
              b
            else
              build { inherit keeps lost; } "${id}/bare/kept/${builtins.toJSON keeps}" bare b.fired.t;
          all = [ placed ] ++ map beside parts;
          against = prelude.genAttrs classKeysHere (k: least k all);
        in
        if ms == [ ] || entities == [ ] || builtins.tail entities == [ ] then
          ms
        else
          map (
            m:
            m
            // {
              inherit against;
              ranks = rankOf m;
            }
          ) all;
      # THEY SPEAK ONCE, WHERE THE ASPECT STANDS. Where the node holds a part of its own, the modules are in that one, and the
      # parts for the entities below it are their definitions alone. Where it holds none, each part is the aspect as its
      # entity has it, modules and all. A part that is not the whole aspect says so in its id, so that one id is one
      # content. The part held at the node is one of that node's: it knows what the definitions below it say (`__beside`), for
      # the modules that ask.
      spokenParts =
        n: s: a:
        let
          p = partsAt n s a;
          v = guardValue a;
          id = walkIds.${a} or aspectIdOf.${a};
          here = sc.${n};
          atNode = builtins.any (holdsIn here) defsOf.${a};
          # what the modules alone write at this node
          modulesHere =
            let
              heldHere = ((bareCarriers.${a} { }).listed here.sources).minted.fired.written or [ ];
            in
            mintPart a { place = true; } id (
              v
              // {
                __place = if besides == [ ] then [ heldHere ] else map (ds: heldHere ++ ds) besides;
              }
            ) here;
          masked = is: "${id}/definitions/${builtins.concatStringsSep "," (map toString is)}";
          held = q: !(q ? absent) && !(q ? keep) && !(q.t ? levels) && q.t.open or { } == { };
          # Whether what the module functions say stands, asked of the parts that fold them. The other parts leave them out, and
          # none of the aspect is given out where they are refused (`vertices`).
          stands = builtins.all (
            q:
            (((if atNode then carriers else spokenCarriers).${a} q).listed q.t.sources).minted.fired.judged
              or true
          ) (builtins.filter (q: !(q ? absent) && (!atNode || held q)) p.parts);
          below =
            q:
            if q ? absent then
              q // { value = silent q.value; }
            else if atNode then
              (
                let
                  keep = q.keep or p.all;
                in
                q
                // {
                  id = masked keep;
                  value = withCuts v (k: modulesHere.entry.${k} or [ ]) (onlyThese keep (silent v));
                  ${if cutsSpoken v == [ ] then null else "own"} = true;
                  inherit keep;
                  bare = true;
                }
              )
            else if q ? keep then
              q
              // {
                id = "${masked q.keep}/with-modules";
                bare = false;
              }
            else
              q;
          # what the parts below the node's own say, at the node itself: for an occurrence there too, since the part is the
          # node's
          beside = map below (
            builtins.filter (q: !(held q)) (if s.open or { } != { } then (partsAt n here a).parts else p.parts)
          );
          writtenOf =
            b:
            if b ? absent then
              [
                {
                  file = v.meta.file or "<unknown-file>";
                  value.${b.class} = _: { };
                }
              ]
            else
              (((cellOf b).${a} b).listed b.t.sources).minted.fired.written or [ ];
          entityOf = t: t.sources.${builtins.head t.levels};
          split = builtins.partition (b: b.t ? levels) beside;
          atEntity = builtins.groupBy (b: entityOf b.t) split.right;
          # For each entity that a definition not held here is for, what it says there, with what those above the entity say;
          # of one entity within another the inner one. Nothing, where its condition does not hold.
          besides =
            let
              away = builtins.filter (g: !(holdsIn here g)) defsOf.${a};
              asked = builtins.filter (d: builtins.any (crossesFor here d) away) here.descendants;
              outer = set (builtins.concatMap (d: map (k: d.sources.${k}) (builtins.tail d.levels)) asked);
            in
            map (
              d:
              builtins.concatMap writtenOf (
                split.wrong
                ++ builtins.concatMap (k: atEntity.${d.sources.${k}} or [ ]) (
                  builtins.tail d.levels ++ [ (builtins.head d.levels) ]
                )
              )
            ) (builtins.filter (d: !(outer ? ${entityOf d})) asked);
          part =
            q:
            (
              if !(held q) then
                below q
              else if
                beside == [ ]
                || (
                  let
                    account = types.moduleAccount.accountOf v;
                  in
                  !(account.listens || account.writes "includes")
                )
              then
                q
              else
                q
                // {
                  id = "${id}/beside/${builtins.hashString "sha256" (builtins.toJSON here.sources)}";
                  own = true;
                  value = v // {
                    __beside = besides;
                  };
                }
            )
            // (if q ? wider then { wider = part q.wider; } else { });
        in
        p
        // {
          parts = map part p.parts;
          ${if v ? meta.moduleFunctions && !(builtins.all held p.parts) then "stands" else null} = stands;
        };
      cellOf =
        q:
        if !(q ? bare) then
          carriers
        else if q.bare then
          bareCarriers
        else
          spokenCarriers;
      classKeysHere = builtins.filter (k: cnf.keySemantics.${k}.category == "class") (
        builtins.attrNames cnf.keySemantics
      );
      # Each definition's checked guard, the record its fragment was built with (`readsOf`, above), or
      # `null` for an unconditional definition.
      defsOf = builtins.mapAttrs (
        _: v: map (f: if f.kind == "record" then f.guard else null) v.fragments
      ) (prelude.filterAttrs (_: v: mintable v && v ? fragments) core.walkNodeData);
      holdsIn = t: g: g == null || holdsAt t.context g;
      crossesFor =
        s: t: g:
        !(t ? levels)
        || (
          let
            reads = set (GT.derivedReads cnf t.context g);
          in
          builtins.all (k: s.bound ? ${k} || reads ? ${k}) t.levels
        );
      onlyThese =
        is: v:
        v
        // {
          fragments = prelude.imap0 (
            i: f:
            if builtins.elem i is then
              f
            else
              {
                kind = "unconditional";
                body = null;
              }
          ) v.fragments;
        };

      # Masked rank probes deliberately keep the mint id. The definition choices precede the source path.
      selectedDefinitions =
        count: make:
        let
          makeAt =
            i: kept:
            if i == count then
              make (prelude.reverseList kept)
            else
              {
                keep = makeAt (i + 1) ([ i ] ++ kept);
                drop = makeAt (i + 1) kept;
              };
          root = makeAt 0 [ ];
          indices = builtins.genList (i: i) count;
        in
        is: builtins.foldl' (p: i: if builtins.elem i is then p.keep else p.drop) root indices;
      readsFor =
        v:
        unique (
          builtins.concatMap (
            f:
            if f.kind == "record" then
              GT.derivedReads cnf (if cnf.nodeKinds == null then suppliedNames.names else { }) f.guard
            else
              [ ]
          ) v.fragments
        );
      carriers = builtins.mapAttrs carrierOf core.walkNodeData;
      # the same of definitions without the modules, and of some of the definitions with them (`spokenParts`)
      bareCarriers = builtins.mapAttrs (a: v: carrierOf a (silent v)) core.walkNodeData;
      spokenCarriers = builtins.mapAttrs (
        a: v: carrierOf a (v // { __partly = true; })
      ) core.walkNodeData;
      carrierOf =
        a: v:
        let
          original = walkIds.${a};
          select = selectedDefinitions (builtins.length v.fragments);
          variant = id: value: {
            listed = shared (readsFor value) (mintPart a { } id value);
            unlisted = shared (readsFor value) (mintPart a { unlisted = true; } "${id}/unlisted" value);
            rank = select (
              is:
              let
                masked = onlyThese is value;
              in
              shared (readsFor masked) (t: (mintAt { } id t.context t.sources masked).ranks "includes")
            );
          };
          entire = variant original v;
          partial = select (
            is:
            variant "${original}/definitions/${builtins.concatStringsSep "," (map toString is)}${if v ? __partly then "/with-modules" else ""}" (
              onlyThese is v
            )
          );
        in
        q: if q ? keep then partial q.keep else entire;
      # Of each scope, its descendants by the identity of the entity that each one is.
      entityBelow = builtins.mapAttrs (
        _: s:
        builtins.listToAttrs (
          map (d: {
            name = d.sources.${builtins.head d.levels};
            value = d;
          }) s.descendants
        )
      ) sc;
      partsAt =
        n: s: a:
        let
          defs = defsOf.${a};
          v = (core.walkNodeData.${a} or nodeData.${a});
          # the aspect with the definitions `is` alone: a definition left out says nothing in its place
          whole = {
            id = (walkIds.${a} or aspectIdOf.${a});
            value = v;
            t = s;
          };
          all = builtins.genList (i: i) (builtins.length defs);
          heldAt = t: builtins.filter (i: holdsIn t (builtins.elemAt defs i));
          said = builtins.partition (i: holdsIn s (builtins.elemAt defs i)) all;
          held = said.right;
          away = said.wrong;
          crossing = s: t: builtins.filter (i: crossesFor s t (builtins.elemAt defs i));
          # An unconditional fragment already needs masking at every descendant.
          hasPlain = builtins.elem null defs;
          # the definitions `is`, one instance at `t`; it names those it holds where the whole aspect says more there
          partOf =
            is: t:
            if hasPlain || builtins.any (i: !(builtins.elem i is)) (heldAt t all) then
              {
                id = "${whole.id}/definitions/${builtins.concatStringsSep "," (map toString is)}";
                value = onlyThese is v;
                keep = is;
                inherit t;
              }
            else
              whole // { inherit t; };
          # ASKED FOR BY AN OCCURRENCE that stands for entities the node does not hold, each definition is for
          # those of them that it takes, as if it were an aspect of its own: one instance for the definitions
          # that take the same ones, and the one the node itself gets where it asks. `wider`: that one, where
          # it says more. The first is the node's, if some definition takes none of them.
          open = s.open or { };
          byTaken = builtins.groupBy (
            i:
            let
              g = builtins.elemAt defs i;
              keys =
                if g == null then [ ] else builtins.filter (k: open ? ${k}) (GT.derivedReads cnf s.context g);
              above =
                k: if byIdentity ? ${open.${k}} then builtins.tail chains.${byIdentity.${open.${k}}}.up else [ ];
            in
            builtins.toJSON (
              builtins.filter (
                k: !(builtins.any (j: builtins.elem (byIdentity.${open.${k}} or null) (above j)) keys)
              ) (builtins.sort builtins.lessThan keys)
            )
          ) held;
          taken = builtins.concatMap (
            key:
            let
              is = byTaken.${key};
              ks = builtins.fromJSON key;
              k = builtins.head ks;
              t =
                if ks == [ ] then
                  sc.${n}
                else if builtins.tail ks == [ ] && entityBelow.${n} ? ${open.${k}} then
                  entityBelow.${n}.${open.${k}}
                else
                  s;
              atNode = heldAt sc.${n} all;
              # the instance the node has at `t` where it asks itself, and the definitions that speak in it
              own =
                if ks == [ ] then
                  whole // { inherit t; }
                else
                  partOf (crossing sc.${n} t (builtins.filter (i: !(builtins.elem i atNode)) all)) t;
              spoken = if t ? open then [ ] else heldAt t (own.keep or all);
              both = builtins.partition (i: builtins.elem i spoken) is;
            in
            map
              (
                q:
                q
                // {
                  held = true;
                  depth =
                    if ks == [ ] then
                      0
                    else if t ? levels then
                      builtins.length t.levels
                    else
                      1000;
                }
              )
              (
                prelude.optional (both.right != [ ]) (
                  if both.right == spoken then
                    own
                  else
                    partOf both.right t
                    // {
                      wider = own // {
                        held = true;
                      };
                    }
                )
                ++ prelude.optional (both.wrong != [ ]) (partOf both.wrong t)
              )
          ) (builtins.attrNames byTaken);
          # those that lack nothing are among `further`
          owed = builtins.concatMap (
            i:
            let
              g = builtins.elemAt defs i;
            in
            map
              (
                q:
                q
                // {
                  class = g.writtenAtClassKey;
                  reader = n;
                  id = "${whole.id}/definitions/${toString i}";
                  value = v // {
                    fragments = prelude.imap0 (
                      j: f:
                      if i == j then
                        f
                      else
                        {
                          kind = "unconditional";
                          body = null;
                        }
                    ) v.fragments;
                  };
                }
              )
              (
                builtins.filter (q: q.absent != [ ]) (
                  classAsks.copies (builtins.elemAt classAsks.byDefinition.${a} i) [ s ] (d: crossesFor s d g) s
                )
              )
          ) (builtins.filter (i: (builtins.elemAt defs i) ? writtenAtClassKey) away);
          further = builtins.concatMap (
            t:
            let
              is = crossing s t away;
            in
            prelude.optional (heldAt t is != [ ]) (partOf is t)
          ) s.descendants;
        in
        {
          parts =
            if away == [ ] && open == { } then
              [ whole ]
            # one of several definitions is undecided, so the reach is: none of them is served without it
            else if demanded.among.${a} != [ ] && demanded.open s a then
              [ ]
            else if open == { } then
              prelude.optional (held != [ ]) whole ++ further ++ owed
            else
              builtins.sort (x: y: x.depth < y.depth) taken ++ further ++ owed;
          inherit all;
          inherit (s) bound;
          heldByNone = held == [ ];
          heldHere = if open == { } then held != [ ] else byTaken ? "[]";
          asOccurrence = open != { };
        };
      # WHAT AN ASPECT MODULE WRITES INTO AN ASPECT NO DEFINITION HOLDS AT THE SCOPE. A carrier is no
      # aspect submodule (lib/types.nix `carrierSub`), so what `cnf.aspectModules` write into the
      # aspect itself reaches none of its instances. Where some definition holds at the scope, or the
      # aspect is defined once, that is the reading main has always given. Where every definition is
      # a function of a coordinate the scope does not bind, main refused the reach; each definition is
      # now served for whom it says, so the module's content would go missing with no message. There,
      # and only there, the aspect modules are asked what they make of the aspect AS THE DEFINITIONS
      # THERE MAKE IT (`seen`: every instance's entry at the scope, as definitions of the one aspect, as
      # the module system has them), so a module that writes because of what a definition says
      # (`mkIf (config.description == ..)`) is seen with what it says. A class read of the reach
      # refuses for a surviving class or a lost list, except an outranked default.
      # A descendant can outrank a class here, but its list ranks only at that descendant.
      # THE QUESTION IS ASKED PER CLASS, WHERE THE CLASS IS READ. Whether to ask is structural: every
      # such reach, wherever there are aspect modules at all, carries one more instance of an id of
      # its own, which reaches nothing, lists nothing, and whose class `k` is `null` unless the
      # modules' `k` (or their list) would be dropped, where it refuses. Reading nixos asks about
      # nixos and the list, never about home. The walk and the readers that list every vertex's
      # sites read only its empty `includes`.
      # ITS BOUND: the modules see the definitions without their classes and their `includes` (those
      # are the definitions' own content, and an instance's list is already resolved), so a module
      # whose condition reads `config.<a class>` or `config.includes` is asked without them. Asked
      # so, one evaluation answers every class (`fromModules`). Where no instance at the scope says
      # anything but its classes and its list, that evaluation is the aspect's, shared by every such
      # scope (`bareOf`). Where they say more (any key but a class and `includes`: a `description`,
      # `meta`, a facet, a nested key), scopes whose instances say the same, as first-order data, share
      # one (`byResidual`); a scope whose instances say something else, or something no value can key
      # (a function, a path, a float), is asked alone.
      mergedWith =
        a: vs:
        ((types.moduleAccount.accountOf (guardValue a)).typeAt (types.moduleAccount.vocabOf (guardValue a)))
        .merge
          ((core.walkNodeData.${a} or nodeData.${a}).meta.loc or [ "<guard-carrier>" ])
          (
            map (value: {
              file = (core.walkNodeData.${a} or nodeData.${a}).meta.file or "<unknown-file>";
              inherit value;
            }) vs
          );
      overriding = priority: content: {
        _type = "override";
        inherit priority content;
      };
      # what the instances at the scope say, but for their classes and their lists
      seen =
        ms: map (m: removeAttrs (m.minted.fired.said or m.entry) ([ "includes" ] ++ classKeysHere)) ms;
      # how many of the modules' definitions of `k` stand among themselves, beside what the instances
      # say: `e` is the one evaluation of the scope
      fromModules =
        e: k:
        let
          v = e.${k} or null;
        in
        if k == "includes" then
          builtins.length (if v == null then [ ] else v)
        else if types.hasClassContent v then
          builtins.length (v.imports or [ v ])
        else
          0;
      # whether they survive beside one at `priority` (null: none): beside n + 1 empty definitions at
      # that priority, n module definitions leave n + 1 standing only when all of them are outranked
      survives =
        a: ms: k: n: priority:
        priority == null
        || (
          let
            e = mergedWith a (
              (if sayNothing ms then [ ] else seen ms)
              ++ (
                if k == "includes" then
                  [ { includes = overriding priority [ ]; } ]
                else
                  builtins.genList (_: { ${k} = overriding priority { }; }) (n + 1)
              )
            );
          in
          if k == "includes" then e.includes != [ ] else builtins.length (e.${k}.imports or [ ]) != n + 1
        );
      # The strongest descendant list matters only to the unheld default check.
      strongestOf =
        ms: k:
        builtins.foldl' (
          acc: m:
          let
            p = if m ? ranks then m.ranks k else null;
          in
          if p != null && (acc == null || p < acc) then p else acc
        ) null ms;
      # One evaluation, and the list's answer shared by every class. Where every instance at the scope
      # says nothing but its classes and its list (each `seen` entry is `{ }`), the aspect as they make
      # it is the aspect alone: a `{ }` definition defines no option, so the modules are asked about
      # the aspect once (`bareOf`), and every such scope reads that one answer. Testing it forces only
      # the entries' spines, which the relation has already forced to class them. Otherwise the
      # modules are asked about the aspect as the scope's instances make it.
      bareOf = builtins.mapAttrs (a: _: mergedWith a [ { } ]) core.walkNodeData;
      sayNothing = ms: builtins.all (x: x == { }) (seen ms);
      # What the instances at the scope say beyond their classes and their lists, with the entries that
      # say nothing dropped (a `{ }` definition defines nothing). The evaluation is a function of the
      # aspect and of this alone, so scopes whose instances say the same ask the same question.
      residualOf = ms: builtins.filter (x: x != { }) (seen ms);
      # WHAT THE AUTHORS WROTE THERE, as a key no value is read for. An instance's entry is its part's
      # surviving fragments fired at its tuple, merged by the position's law. A fragment whose body the
      # check served as written (its checked guard's `__served`: plain data, no authored term, nothing
      # nested but module slots) fires to that same data at every context, and an unconditional one to
      # its body; so where every surviving fragment is such, the entry beyond its classes and its list
      # is a function of WHICH fragments survive, in order, and nothing else. The key is that structure: per instance,
      # the indices of its surviving fragments. It is built from the guards' conditions, which the
      # relation decides at every scope already, and from facts of the check, so no field of any body
      # is forced, no string loses its context, and two scopes share an evaluation only where their
      # instances are the same definitions. Where any fragment has an authored term (a read of the
      # context, a door's answer), surviving there or not, the scope has no key and is asked alone. A
      # split part's masked fragments (bodies `null`) survive nowhere, so they enter no key.
      authoredKey =
        a: qs:
        let
          defs = defsOf.${a};
          served = builtins.all (
            q: builtins.all (f: f.kind != "record" || (f.guard.__served or null) != null) q.value.fragments
          ) qs;
          held =
            q:
            let
              fs = q.value.fragments;
            in
            builtins.filter (
              i:
              let
                f = builtins.elemAt fs i;
              in
              if f.kind == "record" then holdsIn q.t (builtins.elemAt defs i) else f.body != null
            ) (builtins.genList (i: i) (builtins.length fs));
        in
        if served then
          builtins.concatStringsSep ";" (map (q: builtins.concatStringsSep "," (map toString (held q))) qs)
        else
          null;
      # per aspect, one evaluation per distinct residual key, over the refusing instances the relation
      # holds; equal keys name one entry, so every scope with that residual reads the same thunk
      byResidual =
        builtins.mapAttrs
          (
            a: vs:
            builtins.listToAttrs (
              map (v: {
                name = v.residual.key;
                value = mergedWith a (v.residual.value ++ [ { } ]);
              }) vs
            )
          )
          (
            builtins.groupBy (v: v.aspect) (
              builtins.filter (v: v ? residual && v.residual.key != null) (builtins.attrValues final.seen)
            )
          );
      lostAtScope =
        a: ms: key:
        let
          e =
            if sayNothing ms then
              bareOf.${a}
            else if key != null then
              byResidual.${a}.${key}
            else
              mergedWith a (seen ms ++ [ { } ]);
          dropped =
            k:
            let
              n = fromModules e k;
            in
            n > 0 && survives a ms k n (strongestOf ms k);
          # None of the descendants receives the module's own list here.
          list =
            let
              n = fromModules e "includes";
              p = strongestOf ms "includes";
            in
            # a list no weaker than an ordinary one is lost whatever a descendant forces
            n > 0 && survives a ms "includes" n (if p != null && p < 100 then 100 else p);
        in
        k:
        if dropped k then
          true
        else if list then
          throw (
            unheldRefusal ((core.walkNodeData.${a} or nodeData.${a}).meta.loc or [ a ])
            + " For `includes`, write the list in a definition at this scope or in an aspect listed by the descendant."
          )
        else
          false;
      unheldPart =
        s: a: ms: qs:
        let
          # an id of its own and of this scope's: what it refuses depends on the instances here, so no
          # instance of the aspect's definitions, nor its refusal at another scope, stands for it
          # Its formals are what `mint` gives such an instance: the coordinates the definitions' guards
          # read (as `defsOf` checked them, once per aspect) that the scope binds, each by the identity
          # that supplied it; its id is the mint's formula over them. Nothing is fired, so the
          # definitions are not checked a second time.
          received = builtins.attrNames (
            set (
              builtins.filter (k: s.context ? ${k}) (
                builtins.concatMap (g: GT.derivedReads cnf s.context g) (builtins.filter (g: g != null) defsOf.${a})
              )
            )
          );
          m = rec {
            formals = prelude.genAttrs received (k: s.sources.${k});
            id = classValues.instanceId "${(walkIds.${a} or aspectIdOf.${a})}/unheld/${builtins.hashString "sha256" (builtins.toJSON s.sources)}" formals;
          };
          refusal = throw (unheldRefusal ((core.walkNodeData.${a} or nodeData.${a}).meta.loc or [ a ]));
          residual = {
            value = residualOf ms;
            key = if sayNothing ms then null else authoredKey a qs;
          };
          lostAt = lostAtScope a ms residual.key;
        in
        {
          inherit (m) id formals;
          inherit residual;
          entry = {
            includes = [ ];
          }
          // prelude.genAttrs classKeysHere (k: if lostAt k then refusal else null);
          scope = { };
          tuple = {
            context = builtins.intersectAttrs m.formals s.context;
            sources = builtins.intersectAttrs m.formals s.sources;
          };
          params = [ ];
          parts = [ ];
          aspect = a;
          walked = [ ];
          statics = [ ];
          plain = [ ];
        };
      unheldRefusal =
        loc:
        "${rdoor}: aspect `${prelude.concatStringsSep "." loc}`: every definition of it is a function of a "
        + "coordinate this scope does not bind, so each is applied for the entities below it, and a module "
        + "mounted into every aspect (`cnf.aspectModules`, a keySemantics facet's `module`, or the schema's "
        + "definitions module) writes content into the aspect itself. That content reaches no "
        + "definition's instance and would be dropped; write it as a definition of the aspect instead.";
      # Classes share a receiving module evaluation. Lists compete only along
      # the receiver's own chain. A class copy with absent arguments has no list.
      rivals =
        local: a: ps:
        let
          qs = ps.parts;
          mint =
            as: q:
            if q ? absent then
              classMint a as q
            # a part of an occurrence is one for all who ask, so it is taken from the shared table
            else if q ? own || !(q ? held) && (!local || cutting && cut.isOwn.${a} or false) then
              mintPart a as q.id q.value q.t
            else
              let
                cell = (if q ? bare then cellOf q else carriers).${a} q;
                instance = (if as ? unlisted then cell.unlisted else cell.listed) q.t.sources;
              in
              instance
              // {
                fired = instance.fired // {
                  inherit (q) t;
                };
              };
        in
        if ps ? stands then
          map (m: m // { inherit (ps) stands; }) (rivals local a (removeAttrs ps [ "stands" ]))
        else if qs == [ ] || builtins.tail qs == [ ] then
          map (q: mint { } q // (if q ? wider then { wider = mint { } q.wider; } else { })) qs
        else
          let
            minted = map (
              q:
              let
                m = mint { } q;
              in
              rec {
                inherit q m;
                ${if q ? wider then "wider" else null} = mint { } q.wider;
                # Only a new coordinate can change a guard below its origin.
                guards = builtins.filter (
                  i:
                  let
                    f = builtins.elemAt q.value.fragments i;
                  in
                  f.kind == "record"
                  && holdsIn q.t f.guard
                  && builtins.any (k: !(q.t.context ? ${k})) (GT.derivedReads cnf q.t.context f.guard)
                ) ps.all;
                p = m.ranks "includes";
                # Share the stable rank and each conditional list rank across receivers.
                own =
                  is:
                  if (local || q ? held) && !(q ? absent) then
                    ((if q ? bare then cellOf q else carriers).${a} q).rank is q.t.sources
                  else
                    (mintAt { } q.id q.t.context q.t.sources (onlyThese is q.value)).ranks "includes";
                kept = own (builtins.filter (i: !(builtins.elem i guards)) ps.all);
                leaving = map (i: {
                  inherit i;
                  p = own [ i ];
                }) guards;
              }
            ) qs;
            strongest =
              k:
              builtins.foldl' (
                acc: x:
                let
                  p = x.m.ranks k;
                in
                if acc == null || p != null && p < acc then p else acc
              ) null minted;
            against = prelude.genAttrs classKeysHere strongest;
            # partsAt places the scope first when it holds a definition. An occurrence can hold more than one part at
            # an entity, the one the node itself gets there and one of the other definitions: each of them speaks.
            here = builtins.head minted;
            placed = builtins.groupBy (x: x.q.t.sources.${builtins.head x.q.t.levels}) (
              builtins.filter (x: !(x.q ? absent) && x.q.t ? levels) minted
            );
            before = r: p: r != null && r < p;
            ranksBefore =
              t: p: x:
              before x.p p
              && (
                x.guards == [ ]
                || before x.kept p
                || builtins.any (g: before g.p p && holdsIn t (builtins.elemAt defsOf.${a} g.i)) x.leaving
              );
            unlisted =
              {
                q,
                m,
                p,
                ...
              }:
              !(q ? absent)
              && q.t ? levels
              && p != null
              && (
                (ps.heldHere && ranksBefore q.t p here)
                || builtins.any (
                  k:
                  let
                    y = q.t.sources.${k};
                  in
                  !(ps.bound ? ${k}) && builtins.any (ranksBefore q.t p) (placed.${y} or [ ])
                ) (builtins.tail q.t.levels)
              )
              && m.entry.includes != [ ];
            barePart = q: mint { unlisted = true; } (q // { id = "${q.id}/unlisted"; }) // { inherit against; };
            # what each part is where the others stand beside it
            ranked =
              if !ps.asOccurrence then
                (x: if unlisted x then barePart x.q else x.m // { inherit against; })
              else
                let
                  held = occurrence.inOccurrence barePart against minted;
                in
                x:
                if unlisted x then
                  x.m
                  // {
                    inherit against;
                    barred = true;
                    bare = barePart x.q;
                  }
                else
                  held x;
            plainly = x: x.q ? absent || x.m.ranks null == null;
          in
          if builtins.all plainly minted then
            map ranked minted
          else
            builtins.concatMap (
              x:
              if plainly x then
                [ (ranked x) ]
              else
                # What a part still says of its list: all but the functions at a class key is gone where the list lost,
                # and such a function where a part that speaks for the same one forces the key.
                let
                  m = ranked x;
                  lost = m.barred or false || m ? minted.unlisted;
                  speak =
                    if ps.asOccurrence || !(x.q.t ? levels) then
                      minted
                    else
                      [ x ]
                      ++ prelude.optional ps.heldHere here
                      ++ builtins.concatMap (k: placed.${x.q.t.sources.${k}} or [ ]) (
                        builtins.filter (k: !(ps.bound ? ${k})) (builtins.tail x.q.t.levels)
                      );
                  kept = map (k: if k == null then !lost else !(builtins.any (y: isForced (y.m.ranks k)) speak)) (
                    x.m.ranks null
                  );
                in
                if !lost && builtins.all (l: l) kept then
                  [ m ]
                else
                  [
                    (
                      if lost then
                        m
                      else if ps.asOccurrence then
                        m
                        // {
                          barred = true;
                          bare = barePart x.q;
                        }
                      else
                        barePart x.q
                    )
                  ]
                  ++ prelude.optional (builtins.any (l: l) kept) (liftedPart a kept x.m)
            ) minted;
      # Source identities determine the context. The receiver indexes the table outside this key.
      # THE MEET. An occurrence read at node n fans its nested parametric targets out at the meet of what it stands
      # for and n's tuple: what n binds is bound before any fan-out is tried, so an instance inconsistent with n's
      # coordinates is never minted on n's account. The vertex's value is shared (one id, one application); its
      # nested EDGES are per reading node and occurrence. Before any cut, an edge depends only on the reading node's own
      # coordinates and on the identity of the occurrence that includes it, which is its instance and the entities it
      # stands for, and never on the path by which that occurrence was reached; a cut acts on the way it stands on.
      askedAt =
        n:
        if sc.${n}.inner == [ ] then null else byIdentity.${sc.${n}.sources.${builtins.head sc.${n}.inner}};
      meetAt =
        n: v:
        let
          # what the occurrence stands for: what the instance received, and what the occurrences it was
          # included by stand for
          received = if v ? carry then v.carry // v.tuple.sources else v.tuple.sources;
          t = {
            # Keep the actual received coordinate distinct from the meet. R10
            # permits a descendant to re-declare an argument supplied by the node.
            inherit received;
            sources = sc.${n}.sources // received;
            context =
              if v ? carry then
                sc.${n}.context // builtins.mapAttrs (k: src: suppliers.${src}.${k}) v.carry // v.tuple.context
              else
                sc.${n}.context // v.tuple.context;
          };
        in
        t
        // {
          # of it, what the node does not hold itself
          open = occurrence.openAt n received;
          # the levels already crossed are the reading node's, never the vertex's
          bound = sc.${n}.bound;
          descendants = neighbourhood "${rdoor} (vertex of '${v.aspect}' at node '${n}')" (askedAt n) t (
            # One vertex can be read at nodes with different holds. Use this
            # receiver's declared roles even if the vertex read a lookup itself.
            innerOf (
              if sc.${n} ? lookupOnly then builtins.removeAttrs t.sources sc.${n}.lookupOnly else t.sources
            )
          );
        };
      owedIn = builtins.mapAttrs (
        _: hs:
        prelude.filterAttrs (_: open: open != [ ]) (
          builtins.mapAttrs (
            _: hs:
            if builtins.any (h: h.open != [ ]) hs then
              let
                made = builtins.concatMap (h: map (x: x.m.fired.loc) h.made) hs;
              in
              builtins.filter (o: !(o ? unsupplied && builtins.elem o.loc made)) (
                builtins.concatMap (h: h.open) hs
              )
            else
              [ ]
          ) (builtins.groupBy (h: h.holder) hs)
        )
      );
      ids = map (m: m.id);
      # The aspects whose condition some tuple can leave undecided: one that tests a name nobody supplies, where
      # no set is declared, or a name of this library's own.
      canOpen = builtins.mapAttrs (
        a: v:
        builtins.any (
          g:
          g != null
          && (
            demanded.requires g != [ ]
            ||
              cnf.nodeKinds == null
              && builtins.any (k: !(suppliedNames.names ? ${k})) (T.readCtxHeads (g.condition or { }))
          )
        ) (defsOf.${a} or [ (guardValue a) ])
      ) (prelude.filterAttrs (_: mintable) core.walkNodeData);
      # WHAT NOBODY CAN DECIDE FOR ONE WHO ASKS IS NO EDGE OF THE OTHERS. Several static aspects can ask for one
      # aspect at a scope, each at its own tuple. Where one of them leaves it undecided, the scope does not list it,
      # so its reader refuses it by name, as where that one asks alone. One that is false there changes nothing.
      settled =
        st:
        st
        // {
          edges = builtins.mapAttrs (
            n: ms:
            let
              tried = builtins.filter (r: r.mints == [ ] && canOpen.${r.aspect} or true) (
                builtins.attrValues st.handled.${n}
              );
            in
            # nobody left one without an instance that a condition can leave open
            if tried == [ ] then
              ms
            else
              let
                listed = builtins.groupBy (m: m.aspect) ms;
                open = set (
                  map (r: r.aspect) (
                    builtins.filter (
                      r: listed ? ${r.aspect} && declinedOf { } r.meet [ (r.placed or r.aspect) ] == [ ]
                    ) tried
                  )
                );
              in
              if open == { } then ms else builtins.filter (m: !(open ? ${m.aspect})) ms
          ) st.edges;
        };
      # FOR WHOM AN INCLUDED ASPECT IS (lib/occurrence.nix).
      occurrence = import ./occurrence.nix {
        inherit
          prelude
          core
          cnf
          GT
          sc
          cut
          cutting
          suppliedNames
          set
          unique
          once
          mintable
          guardValue
          readsFor
          defsOf
          declinedOf
          canOpen
          rdoor
          ;
      };
      inherit (occurrence)
        asksOf
        keyIn
        leadsOn
        listed
        occAt
        standing
        standingAt
        ;
      placedRequests = builtins.mapAttrs (_: requestsOf) core.localTargets;
      requestsOf =
        targets:
        map (
          x:
          if !(x ? guard) then
            x
          else
            let
              g = x.guard;
              id = types.aspectId origin g;
              select = shared (GT.derivedReads cnf (
                if cnf.nodeKinds == null then suppliedNames.names else { }
              ) g) (mintPart x.key { placed = true; } id g);
            in
            x
            // {
              apply =
                t:
                let
                  m = select t.sources;
                in
                m
                // {
                  fired = m.fired // {
                    inherit t;
                  };
                };
            }
        ) targets;
      leaf = builtins.mapAttrs (
        key: v: !(isGuardLeaf v) && core.localTargets.${key} == [ ]
      ) core.walkNodeData;
      emptyDecisions = {
        winners = [ ];
        copied = false;
      };
      expanded =
        local: mintOne:
        let
          mintsAt =
            let
              made = mintWith (if local then (target: target.apply or (mintOne target)) else mintOne) local;
            in
            n: s: target:
            if s.open or { } == { } then made n s target else standing s (made n s target);
          request =
            n: meet: aspect:
            if local && aspect ? guard then
              {
                name = builtins.toJSON [
                  aspect.key
                  meet.sources
                ];
                value = {
                  inherit meet;
                  aspect = aspect.key;
                  mints = mintsAt n meet aspect;
                  placed = aspect;
                };
              }
            else
              {
                name = builtins.toJSON [
                  aspect
                  meet.sources
                ];
                value = {
                  inherit aspect meet;
                  mints = mintsAt n meet aspect;
                };
              };
          # What an instance leads to through its static includes. `own`: a function written in a plain aspect's list
          # that the scope itself asks for there, so that its place can be named where no condition decides it.
          exitOf =
            n: meet: x:
            if x ? guard then
              let
                r = request n meet (if local then x else x.key);
              in
              if meet.open != { } then
                r
              else
                r
                // {
                  value = r.value // {
                    own = true;
                  };
                }
            else
              request n meet x;

        in
        nodeNames: active:
        let
          # nodeNames is already ascending, so first occurrence selects the least reaching receiver.
          index =
            at:
            builtins.listToAttrs (
              builtins.concatMap (
                n:
                map (m: {
                  name = m.id;
                  value = occurrence.instanceOf m;
                }) (at n)
              ) nodeNames
            );

          # `known`: the aspects below that read only what the node holds, each with its instance (`lookAhead`).
          mintsKnown =
            known: n: meet:
            if known == { } || meet.open == { } then
              mintsAt n meet
            else
              a:
              if known ? ${a} then
                standing meet [
                  (
                    known.${a}
                    // {
                      fired = known.${a}.fired // {
                        t = meet;
                      };
                    }
                  )
                ]
              else
                mintsAt n meet a;
          plainHolder =
            known: n: name: v: statics: exitPlaces:
            let
              meet = meetAt n v;
              requests = map (a: {
                mints = mintsKnown known n meet a;
                pos = v.directPlaces.${a} or [ ];
              }) v.params;
            in
            {
              inherit name meet;
              direct = builtins.concatMap (r: r.mints) requests;
              exits = map (x: exitOf n meet x // { pos = exitPlaces.${targetId x} or [ ]; }) statics;
              ordered = builtins.concatMap (
                r:
                map (m: {
                  inherit m;
                  inherit (r) pos;
                }) r.mints
              ) requests;
            }
            // (if cutting then { } else { asked = once (v.walked ++ statics); });
          step =
            st:
            let
              perNode = builtins.mapAttrs (
                n: fr:
                let
                  # the pass that meets the first cut makes the state it goes on with
                  state =
                    if st.cuts.${n} != null then
                      st.cuts.${n}
                    else
                      cut.met {
                        reached = st.reached.${n};
                        inner = st.inner.${n} or [ ];
                        holding = st.holding.${n} or [ ];
                        inherit (st) seen;
                        keyOf = occurrence.occurrenceIn (occAt st n).alike;
                        # what was found holds for the empty set alone
                        known = occAt st n // {
                          inherit (occurrence.noOccurrence) alike once;
                        };
                      };
                  round =
                    if cutting then
                      null
                    else
                      plainWalk local n st.decisions.${n} (
                        builtins.filter (h: h.kids != [ ]) (
                          map (
                            key:
                            let
                              v = standingAt st n key;
                            in
                            {
                              name = key;
                              holder = v.id;
                              kids = v.plainSites or [ ];
                            }
                          ) st.turn.${n}
                        )
                      );
                  holders = map (
                    key:
                    let
                      v = standingAt st n key;
                      meet = meetAt n v;
                    in
                    if cutting && (st.cuts.${n} != null || !(v.clear or true)) && cut.isLoud n st.cuts.${n} v then
                      cut.holder n {
                        inherit state v;
                        mint = mintsKnown state.shared n meet;
                        requestOf = exitOf n meet;
                      }
                      // {
                        inherit meet;
                      }
                    else if !cutting && (v.plainSites or [ ]) != [ ] then
                      plainHolder (st.occ.${n}.shared or { }) n key v round.exits.${key}.params round.exits.${key}.asked
                    else if st.occ ? ${n} then
                      st.occ.${n}.made.${key} or (plainHolder st.occ.${n}.shared n key v v.statics { })
                    else
                      plainHolder { } n key v v.statics { }
                  ) fr;
                  arrivals = builtins.concatMap (h: h.exits) holders;
                  previous = st.handled.${n};
                  pending = builtins.listToAttrs (builtins.filter (r: !(previous ? ${r.name})) arrivals);
                  handled = if arrivals == [ ] then previous else previous // pending;
                  ms = builtins.concatMap (r: r.mints) (builtins.attrValues pending);
                  kids = builtins.listToAttrs (
                    map (h: {
                      inherit (h) name;
                      value = {
                        inherit (h) meet;
                        children = h.direct ++ builtins.concatMap (r: handled.${r.name}.mints) h.exits;
                      }
                      // (
                        if cutting && h ? asked then
                          { asked = once (h.asked.direct ++ h.asked.exits); }
                        else if !cutting && h ? asked then
                          { inherit (h) asked; }
                        else
                          { }
                      );
                    }) holders
                  );
                  cs = builtins.concatMap (h: h.direct) holders;
                  inner = if st.holding == { } then [ ] else heldAt st n;
                  ps = builtins.concatMap (h: map (x: x.m) h.made) inner;
                  came = ms ++ cs ++ ps;
                  orderedCame =
                    if builtins.length came < 2 then
                      came
                    else
                      let
                        parts = builtins.groupBy (h: h.by) inner;
                        from = h: map (x: x.m) h.made;
                        inPlace =
                          h:
                          asWritten (
                            h.ordered
                            ++ builtins.concatMap (
                              e:
                              map (m: {
                                inherit m;
                                inherit (e) pos;
                              }) (pending.${e.name}.mints or [ ])
                            ) h.exits
                            ++ builtins.concatMap (p: p.made) (parts.${h.name} or [ ])
                          );
                        main = set (map (h: h.name) holders);
                        # `holders` stand in the order of their ids, and what is written first is asked for first
                        byName = builtins.groupBy (h: h.name) holders;
                        inTurn =
                          if cutting || builtins.tail holders == [ ] then
                            holders
                          else
                            builtins.concatMap (name: byName.${name}) st.turn.${n};
                      in
                      builtins.concatMap inPlace inTurn
                      ++ builtins.concatMap from (builtins.filter (h: !(main ? ${h.by})) inner);
                  byVisits =
                    cutting
                    && (st.cuts.${n} != null || builtins.any (h: h ? under) holders || builtins.any (m: m ? also) came);
                  # Of the instances that have a second occurrence now, whether who asked matters below. A scope
                  # that has met a cut does not ask: what stands below a visit depends on its set there.
                  told =
                    if byVisits || !(builtins.any (m: m ? at) came) then
                      null
                    else
                      occurrence.askedOf n (occAt st n) seen (
                        known: key: v:
                        plainHolder known.shared n key v (if cutting then v.statics else [ ]) { }
                      ) came;
                in
                {
                  inherit
                    came
                    ms
                    kids
                    handled
                    inner
                    ;
                  decisions = if cutting then emptyDecisions else round.decisions;
                  # The holders of the next pass as they are written: whose copy of an aspect is first. Edges keep the order
                  # of the ids, as in a tree with cuts.
                  ${if cutting then null else "turn"} =
                    let
                      next = perNode.${n}.frontier;
                    in
                    if next == [ ] || builtins.tail next == [ ] then
                      next
                    else
                      builtins.filter (key: !(st.reached.${n} ? ${key})) (
                        inOrder (
                          map (occurrence.occurrenceIn (told.below.alike or (occAt st n).alike) seen) (listed orderedCame)
                        )
                      );
                  # What the node knows of occurrences from here on, or null where nothing new came. A part of an occurrence
                  # that says less than the node's own names no other entity (`wider`).
                  occ =
                    if
                      told == null
                      && !byVisits
                      && !(
                        occurrence.several
                        && (st.kids.${n} != { } && builtins.any (m: m ? wider) came || builtins.any (m: m ? barred) came)
                      )
                    then
                      null
                    else
                      occurrence.knownWith (occAt st n) told (
                        if byVisits then perNode.${n}.frontier.keyed else null
                      ) came;
                  # what the pass leads on to; under a cut, visits (lib/cuts.nix)
                  frontier =
                    if byVisits then
                      cut.arrive n {
                        inner = st.inner.${n} or [ ] ++ inner;
                        inherit state holders handled;
                        inherit (st) seen;
                        bring = m: mintsAt n (meetAt n m);
                      }
                    else
                      builtins.filter (key: !(st.reached.${n} ? ${key})) (
                        unique (occurrence.keysOf (told.keys or [ ]) (listed came))
                      );
                }
              ) st.frontier;
              fresh = removeAttrs (index (
                n:
                let
                  first = if cutting && st.cuts.${n} != null then st.cuts.${n}.first else (occAt st n).first;
                in
                if first == { } then perNode.${n}.came else map (m: first.${m.id} or m) perNode.${n}.came
              )) (builtins.attrNames st.seen);
              seen = st.seen // fresh;
              next = {
                inherit seen;
                occ =
                  st.occ
                  // prelude.genAttrs (builtins.filter (n: perNode.${n}.occ != null) nodeNames) (n: perNode.${n}.occ);
                holding = holdingIn seen (
                  n:
                  if cutting && !(builtins.isList perNode.${n}.frontier) then
                    map (q: q.m) perNode.${n}.frontier.arrivals
                  else if perNode.${n}.occ == null then
                    perNode.${n}.came
                  else
                    listed perNode.${n}.came
                );
                inner =
                  if st.holding == { } then
                    st.inner
                  else
                    builtins.mapAttrs (n: p: st.inner.${n} or [ ] ++ p.inner) perNode;
                fresh = builtins.attrNames fresh;
                frontier =
                  if cutting then
                    builtins.mapAttrs (_: p: cut.idsOf p.frontier) perNode
                  else
                    builtins.mapAttrs (_: p: p.frontier) perNode;
                reached =
                  if cutting then
                    builtins.mapAttrs (n: r: r // set (cut.idsOf perNode.${n}.frontier)) st.reached
                  else
                    builtins.mapAttrs (n: r: r // set perNode.${n}.frontier) st.reached;
                handled = builtins.mapAttrs (_: p: p.handled) perNode;
                edges = builtins.mapAttrs (n: e: e ++ perNode.${n}.ms) st.edges;
                kids = builtins.mapAttrs (n: k: k // perNode.${n}.kids) st.kids;
              }
              // (
                if cutting then
                  { cuts = builtins.mapAttrs (_: p: cut.stateOf p.frontier) perNode; }
                else
                  {
                    decisions = builtins.mapAttrs (_: p: p.decisions) perNode;
                    turn = builtins.mapAttrs (_: p: p.turn) perNode;
                  }
              );
            in
            if next.holding == { } && builtins.all (n: next.frontier.${n} == [ ]) nodeNames then
              next
            else
              step next;
          # Per node, the mints of a pass whose instance holds inner parts, read off the one kept for the id;
          # `{ }` where none does.
          holdingIn =
            seen: at:
            let
              holds = m: seen.${m.id}.parts != [ ];
            in
            if builtins.any (n: builtins.any holds (at n)) nodeNames then
              prelude.genAttrs nodeNames (n: builtins.filter holds (at n))
            else
              { };
          # The inner parts of the holders a node was reached by, in minting order: one mint per part and tuple.
          firstBy =
            held: keyOf: xs:
            map (x: x.x) (
              builtins.filter (x: !(held ? ${x.key})) (
                builtins.genericClosure {
                  startSet = map (x: {
                    key = keyOf x;
                    inherit x;
                  }) xs;
                  operator = _: [ ];
                }
              )
            );
          partsHeld =
            holder: n: m:
            let
              meet = meetAt n {
                ${if m ? carry then "carry" else null} = m.carry;
                inherit (holder) aspect;
                tuple = {
                  sources = holder.formals;
                  context = builtins.intersectAttrs holder.formals holder.fired.t.context;
                };
              };
            in
            innerAt local n holder (if m ? carry then meet else m.fired.t) meet;
          heldAt =
            st: n:
            let
              before = st.inner.${n} or [ ];
              keyOf =
                m:
                builtins.toJSON [
                  m.id
                  m.fired.t.sources
                  (m.carry or { })
                ];
              now = map (m: {
                key = keyOf m;
                holder = m.id;
                by = keyIn st n m;
                # a part that stands in two instances is an edge of each
                parts =
                  let
                    held = partsHeld st.seen.${m.id} n m;
                  in
                  if st.seen.${m.id}.minted ? partsOf then
                    map (p: p // { under = "${m.id}/${p.id}"; }) held
                  else
                    held;
              }) (firstBy (set (map (h: h.key) before)) keyOf st.holding.${n});
              made = firstBy (set (builtins.concatMap (h: map (x: x.key) h.made) before)) (x: x.key) (
                builtins.concatMap (
                  h:
                  builtins.concatMap (
                    p:
                    map (m: {
                      key = builtins.toJSON [
                        (p.under or p.id)
                        m.fired.t.sources
                        (m.carry or { })
                      ];
                      inherit (h) holder;
                      inherit (p) pos;
                      inherit m;
                    }) p.mints
                  ) h.parts
                ) now
              );
              byHolder = builtins.groupBy (x: x.holder) made;
              firstOf = builtins.listToAttrs (
                map (h: {
                  name = h.holder;
                  value = h.key;
                }) now
              );
            in
            map (
              h:
              {
                inherit (h) key holder by;
                # said once for a holder, with the first of its occurrences
                made = if firstOf.${h.holder} == h.key then byHolder.${h.holder} or [ ] else [ ];
                # of this occurrence, those another one brought first among them
                led = builtins.concatMap (p: p.mints) h.parts;
                # what is owed is listed only where something is
                open =
                  if builtins.any (p: p.open != null) h.parts then
                    builtins.filter (o: o != null) (
                      if cutting then
                        map (
                          p:
                          if p.open == null then
                            null
                          else
                            p.open
                            // {
                              way = {
                                inherit (h) key;
                                part = p.id;
                              };
                            }
                        ) h.parts
                      else
                        map (p: p.open) h.parts
                    )
                  else
                    [ ];
              }
              // (if cutting then { inherit (h) parts; } else { })
            ) now;

          start =
            let
              written = builtins.mapAttrs (
                n: s:
                let
                  lead = key: {
                    inherit key;
                    pos = [ 0 ];
                    holder = "member ${key}";
                  };
                  key = if builtins.length s.members == 1 then builtins.head s.members else null;
                in
                if key != null && (leaf.${key} or false) then
                  {
                    decisions = {
                      winners = [
                        {
                          size = 1;
                          set.${key}.x = lead key;
                        }
                      ];
                      copied = false;
                    };
                    exits."".params = [ ];
                  }
                else
                  plainWalk local n emptyDecisions [
                    {
                      name = "";
                      kids = map lead s.members;
                    }
                  ]
              ) active;
              p0 =
                if cutting then
                  builtins.mapAttrs (
                    n: s:
                    if cut.rootsOf.${n} == null then paramsFrom local s.members else cut.membersUnder cut.rootsOf.${n}
                  ) active
                else
                  builtins.mapAttrs (_: s: s.exits."".params) written;
              roots = builtins.mapAttrs (n: map (request n sc.${n})) p0;
              m0 = builtins.mapAttrs (_: builtins.concatMap (r: r.value.mints)) roots;
              seen = index (n: m0.${n});
              f0 = builtins.mapAttrs (_: ms: unique (ids ms)) m0;
            in
            {
              inherit seen;
              occ = { };
              fresh = builtins.attrNames seen;
              frontier = f0;
              reached = builtins.mapAttrs (_: set) f0;
              handled = builtins.mapAttrs (_: builtins.listToAttrs) roots;
              edges = m0;
              holding = holdingIn seen (n: m0.${n});
              inner = { };
              kids = builtins.mapAttrs (_: _: { }) m0;
            }
            // (
              if cutting then
                {
                  cuts = builtins.mapAttrs (
                    n: rs:
                    if cut.rootsOf.${n} == null then
                      null
                    else
                      cut.begin n cut.rootsOf.${n} seen (
                        builtins.concatMap (
                          e:
                          map
                            (m: {
                              inherit m;
                              inherit (e) cuts;
                            })
                            (builtins.listToAttrs rs).${(request n sc.${n} (if e.x ? guard then e.x else e.x.key)).name}.mints
                        ) cut.rootsOf.${n}.exits
                      )
                  ) roots;
                }
              else
                {
                  decisions = builtins.mapAttrs (_: s: s.decisions) written;
                  turn = builtins.mapAttrs (_: ms: inOrder (ids ms)) m0;
                }
            );
          # The holders with a part that has no instance at a node though something is owed, and why (`innerAt`). A
          # function written at a class key that one of the node's ways to its holder serves is served.
          # The holders with a part no condition decides at a node: the node refuses their parts, all of them, as it
          # refuses a function left in a body.
          # The parts nothing supplies, minted once the fixpoint is reached: only there is it known that no way to
          # the holder serves one. Of several ways, those that lack the fewest arguments are taken.
          withUnsupplied =
            st:
            # asked before anything is grouped: a relation that owes nothing pays for the question alone
            if builtins.all (builtins.all (h: h.open == [ ])) (builtins.attrValues st.inner) then
              st
            else
              let
                owed = owedIn st.inner;
                at = builtins.mapAttrs (
                  n: hs:
                  builtins.concatMap (
                    holder:
                    let
                      late = builtins.concatMap (
                        if cutting then (o: map (x: x // { inherit (o) way; }) (o.unsupplied n)) else (o: o.unsupplied n)
                      ) (builtins.filter (o: o ? unsupplied) hs.${holder});
                      lacks = x: builtins.length x.absent;
                      fewest = x: builtins.all (y: y.loc != x.loc || lacks x <= lacks y) late;
                    in
                    map (
                      x:
                      {
                        inherit holder;
                        inherit (x) m;
                      }
                      // (if cutting then { inherit (x) way; } else { })
                    ) (builtins.filter fewest late)
                  ) (builtins.attrNames hs)
                ) owed;
                msAt = n: map (x: x.m) (at.${n} or [ ]);
                lateKeys = n: occurrence.keyed (occAt st n).alike seen (msAt n);
                fresh = removeAttrs (index msAt) (builtins.attrNames st.seen);
                seen = st.seen // fresh;
                frontier = prelude.genAttrs nodeNames (
                  n:
                  if cutting && st.cuts.${n} != null then
                    cut.late n st.cuts.${n} seen (at.${n} or [ ])
                  else
                    builtins.filter (key: !(st.reached.${n} ? ${key})) (
                      unique (occurrence.keysOf (lateKeys n) (msAt n))
                    )
                );
              in
              step (
                st
                // {
                  inherit seen frontier;
                  occ =
                    st.occ
                    // prelude.genAttrs (builtins.filter (n: builtins.any (m: m ? at) (msAt n)) nodeNames) (
                      n: occAt st n // { far = occurrence.farOf (lateKeys n) // (occAt st n).far; }
                    );
                  fresh = builtins.attrNames fresh;
                  reached = builtins.mapAttrs (n: r: r // set frontier.${n}) st.reached;
                  ${if cutting then null else "turn"} = builtins.mapAttrs (
                    n: next:
                    if next == [ ] || builtins.tail next == [ ] then
                      next
                    else
                      builtins.filter (key: !(st.reached.${n} ? ${key})) (
                        inOrder (occurrence.keysOf (lateKeys n) (msAt n))
                      )
                  ) frontier;
                  holding = holdingIn seen msAt;
                  inner = builtins.mapAttrs (
                    n: hs:
                    map (
                      h: if h.open == [ ] then h else h // { open = builtins.filter (o: !(o ? unsupplied)) h.open; }
                    ) hs
                    ++ map (x: {
                      key = "unsupplied";
                      inherit (x) holder;
                      made = [
                        {
                          key = x.m.id;
                          inherit (x) holder m;
                        }
                      ];
                      open = [ ];
                    }) at.${n}
                  ) st.inner;
                }
                // (
                  # under a cut, the visits of those parts
                  if cutting then
                    {
                      frontier = builtins.mapAttrs (_: cut.idsOf) frontier;
                      reached = builtins.mapAttrs (n: r: r // set (cut.idsOf frontier.${n})) st.reached;
                      cuts = builtins.mapAttrs (_: cut.stateOf) frontier;
                    }
                  else
                    { }
                )
              );
          final =
            let
              # Where something can be cut each scope is walked alone, so that what was cut there is read without
              # the others, and the walk of all of them is their states side by side.
              f = if cutting && !local then cut.sideBySide else told walked;
              told =
                st:
                let
                  whole = if st.occ == { } then st else occurrence.joined st;
                in
                settled whole
                // {
                  occurrences = n: occurrence.occurrencesOf n st (whole.instead.${n} or { });
                };
              walked = withUnsupplied (if !cutting && start.fresh == [ ] then start else step start);
              own =
                if !local then
                  set (builtins.attrValues aspectIdOf)
                else
                  set (map (m: types.aspectId origin m.fired.value) (builtins.attrValues f.seen))
                  // set (builtins.attrValues aspectIdOf);
              # `aspectId` mints under the one kind `aspect`, so a source minted under any other kind is
              # no node id, and `own`, which forces every node's id, is read only for an `aspect` source.
              isOwn = s: f.seen ? ${s} || (builtins.head (kindOf s) == "aspect" && own ? ${s});
              bad = builtins.filter (id: builtins.any isOwn (builtins.attrValues f.seen.${id}.formals)) (
                builtins.attrNames f.seen
              );
              m = f.seen.${builtins.head bad};
              ks = builtins.filter (k: isOwn m.formals.${k}) (builtins.attrNames m.formals);
            in
            if bad == [ ] then
              f
            else
              throw "${rdoor}: aspect `${
                if local then types.aspectId origin m.fired.value else aspectIdOf.${m.aspect}
              }` was handed, for formal(s) ${names (map (k: "`${k}`") ks)}, the identity of a node of this relation's own graph, which supplies no argument; hand the identity of the entity or argument binding that supplied it. An instance's reaching node is an edge, never a formal's source.";
        in
        final;
      # THE CUTS (lib/cuts.nix). Asked once per relation: without a declared cut key and without cuts of a
      # scope, the walk above is the walk, and nothing here is read again.
      cutting = core.cutKeys != [ ] || cuts != { };
      cut = import ./cuts.nix {
        inherit
          prelude
          core
          rdoor
          cuts
          sc
          nodeData
          set
          unique
          mintable
          isGuardLeaf
          missingTarget
          placedRequests
          paramsFrom
          names
          byIdentity
          nodeNames
          byNode
          once
          occurrence
          ;
        # what each parametric aspect reads of its context
        readsOf = builtins.mapAttrs (
          a: v:
          let
            names = if cnf.nodeKinds == null then suppliedNames.names else { };
          in
          if v ? fragments then
            readsFor v
          else
            GT.derivedReads cnf names (GT.checkGuardIn null (v.meta.loc or [ a ]) cnf "aspect `${a}`" v)
        ) (prelude.filterAttrs (_: mintable) core.walkNodeData);
        walkOf = n: asked [ n ] { ${n} = sc.${n}; };
      };
      final = expanded false mintOne nodeNames sc;
      all = project null final nodeNames;
      # Two scopes share a mint only where both can reach it. Asked where the full maps are the scopes' own
      # walks, so that a function which no two of them can share is minted as it is in one walk of all.
      asked =
        if cutting then
          expanded true (a: t: if cut.isOwn.${a} or false then mintOne a t else askedMint a t)
        else
          expanded true askedMint;
      inertSites = map (
        site:
        if site.kind == "local" && (site ? given || site ? edited) then
          removeAttrs site [
            "edited"
            "given"
            "sites"
          ]
        else if site.kind == "content" then
          site // { sites = inertSites site.sites; }
        else
          site
      );
      # where each copy among the decided bodies was written, with its sites
      copiesOf =
        winners: builtins.mapAttrs (_: copyOf) (builtins.foldl' (all: w: all // givenIn w.set) { } winners);
      copyOf = { x, list, ... }@e: copyAt e list x;
      copyAt =
        e:
        {
          holder ? holderOf e,
          ...
        }:
        { pos, sites, ... }:
        if sites == [ ] then
          {
            inherit holder pos sites;
          }
        else
          {
            inherit holder;
            inherit pos;
            sites = inertSites sites;
          };
      givenIn =
        set: removeAttrs set (builtins.filter (key: !(set.${key}.x ? given)) (builtins.attrNames set));
      # The includes of a declaration, each copy with its refusal unread: one that a cut stops is not compared.
      writtenLocals = builtins.mapAttrs (_: localsWith true) core.localSites;
      # THE COPIES OF A RECEIVER WHERE SOMETHING IS CUT. The cuts are decided from the lists, and a copy with another list is
      # refused where it is followed. So what is left to say is whose class values an aspect has here: of the includes that
      # were followed the first counts, in the order of `plainWalk`. Asked only where one of them is by value (`cut.copiesIn`).
      suppliedUnder =
        n: walk:
        let
          inherit (cut.published.${n}) decided;
          followed =
            holder: xs:
            if decided == { } || xs == [ ] then
              xs
            else
              builtins.filter (
                x:
                !(
                  let
                    at =
                      if builtins.tail x.pos == [ ] then
                        holder
                      else
                        holder
                        + builtins.concatStringsSep "" (
                          map (i: "/includes/${toString i}") (
                            builtins.genList (builtins.elemAt x.pos) (builtins.length x.pos - 1)
                          )
                        );
                  in
                  decided ? ${at} && builtins.elem x.key decided.${at}
                )
              ) xs;
          isParam =
            x: !(core.walkNodeData ? ${x.key}) || (core.walkNodeData.${x.key}.__guard or false) == true;
          # One round of holders, each `{ holder; root; kids; }` with what it includes: the edges followed, in the order they are
          # written, and what `seen` holds after them, each static address with the edge that first led to it.
          walkOf =
            seen: lists:
            let
              met = import ./preorder.nix {
                ends =
                  x:
                  isParam x
                  || (if x ? given then x.edited == null && x.sites == [ ] else writtenLocals.${x.key} == [ ]);
                below =
                  x: list: up:
                  if decidedIn seen x then
                    null
                  else
                    {
                      kids = followed x.key (if x ? given then localsWith true x.sites else writtenLocals.${x.key});
                      holder = x.key;
                      inherit (list) root;
                      top = list.top or x.pos;
                      inherit up;
                    };
              } lists;
              new = builtins.filter (i: i ? name && !(decidedIn seen i) && !(paramAt i)) met;
            in
            {
              seen = if new == [ ] then seen else joined seen (builtins.length new) (builtins.listToAttrs new);
              # by holder, the edges to the functions it leads to
              asked = builtins.groupBy (e: e.list.root) (builtins.filter (e: e ? x && paramOf e) met);
            };
          paramAt = { value, ... }: paramOf value;
          paramOf = { x, ... }: isParam x;
          keysOf = es: inOrder (map (e: e.x.key) es);
          childrenOf = childrenIn walk (owedIn walk.inner) n;
          # A holder's instances in the order of its functions, and behind them what stands for none of those.
          idsOf =
            keys: rest: ms:
            let
              by = builtins.groupBy (m: m.aspect) ms;
            in
            map (m: m.id) (
              builtins.concatMap (a: by.${a} or [ ]) keys
              ++ (if rest then builtins.concatLists (builtins.attrValues (removeAttrs by keys)) else [ ])
            );
          # The same where functions are written in the holder's list: each at its place.
          idsBeside =
            es: both:
            let
              by = builtins.groupBy (m: m.aspect) both.own;
              first = builtins.listToAttrs (
                map (e: {
                  name = e.x.key;
                  value = e.list.top or e.x.pos;
                }) es
              );
            in
            map (m: m.id) (
              asWritten (
                builtins.concatLists (
                  prelude.imap0 (
                    i: key:
                    map (m: {
                      inherit m;
                      pos = first.${key} ++ [ i ];
                    }) (by.${key} or [ ])
                  ) (keysOf es)
                )
                ++ both.placed
              )
              ++ builtins.concatLists (builtins.attrValues (removeAttrs by (builtins.attrNames first)))
            );
          below =
            id: es:
            let
              k = walk.kids.${n}.${id} or { children = [ ]; };
              both = childrenOf id k;
            in
            if both == null then idsOf (keysOf es) true k.children else idsBeside es both;
          rounds =
            seen: done: next:
            if next == [ ] then
              seen
            else
              let
                round = walkOf seen (
                  map (id: {
                    holder = id;
                    root = id;
                    kids = followed id (localsWith true (walk.seen.${id}.sites or [ ]));
                  }) next
                );
                reached = joined done (builtins.length next) (set next);
              in
              rounds round.seen reached (
                builtins.filter (key: !(decidedIn reached { inherit key; })) (
                  inOrder (builtins.concatMap (id: below id (round.asked.${id} or [ ])) next)
                )
              );
          start =
            walkOf
              [ ]
              [
                {
                  holder = "";
                  root = "";
                  kids = followed "" (
                    map (key: {
                      inherit key;
                      pos = [ 0 ];
                    }) sc.${n}.members
                  );
                }
              ];
        in
        copiesOf (
          rounds start.seen [ ] (inOrder (idsOf (keysOf (start.asked."" or [ ])) false walk.edges.${n}))
        );
      byNode = builtins.mapAttrs (
        n: coordinate:
        let
          walk = if cutting then cut.walks.${n} else asked [ n ] { ${n} = coordinate; };
          local = project n walk [ n ];
          classify = publicCore.sitesOfInstances local.vertices local.instantiates;
        in
        {
          inherit (local) vertices instantiates;
          supplied =
            if cutting then
              if cut.copiesIn n walk then suppliedUnder n walk else { }
            else if walk.decisions.${n}.copied then
              copiesOf walk.decisions.${n}.winners
            else
              { };
          sites = builtins.mapAttrs (iid: v: classify iid v.entry) local.vertices;
          reaches = local.reaches.${n};
          nestedAt = local.nestedAt.${n};
          declined = {
            reaches = local.declined.reaches.${n};
            nestedAt = local.declined.nestedAt.${n};
          };
          undecided = {
            reaches = local.undecided.reaches.${n};
            nestedAt = local.undecided.nestedAt.${n};
          };
          openParts = builtins.mapAttrs (_: _: true) (local.openAt.${n} or { });
          occurrences = walk.occurrences n;
          outranked = local.outranked.${n} or { };
        }
      ) sc;
      firstOf =
        ms:
        map (x: x.key) (
          builtins.genericClosure {
            startSet = map (m: { key = m.id; }) ms;
            operator = _: [ ];
          }
        );
      groupIds =
        ms:
        if ms == [ ] then
          { }
        else if builtins.length ms == 1 then
          let
            m = builtins.head ms;
          in
          {
            ${m.aspect} = [ m.id ];
          }
        else
          builtins.mapAttrs (_: xs: if builtins.length xs == 1 then ids xs else firstOf xs) (
            builtins.groupBy (m: m.aspect) ms
          );
      # every entity's record, identity, coordinate and descendant tuple is checked at every call,
      # reached or not, so a malformed record, an aliased identity, a repeated entity key or an
      # unsupplied coordinate refuses whichever nodes are read
      containmentChecked = builtins.seq byIdentity (
        builtins.foldl' (_: x: builtins.seq chains.${x}.sources (builtins.seq dTuple.${x} null)) null (
          builtins.attrNames chains
        )
      );
      project =
        receiver: final: nodeNames:
        let
          openAt = owedIn final.inner;
          reaches = builtins.mapAttrs (_: groupIds) final.edges;
          # Keep every arrival, including a second route to an already expanded id.
          childrenAt = builtins.mapAttrs (
            n: ks:
            let
              childrenOf = childrenIn final openAt n;
            in
            builtins.mapAttrs (
              id: k:
              let
                both = childrenOf id k;
              in
              if both == null then k.children else both.own ++ map (x: x.m) both.placed
            ) ks
          ) final.kids;
          nestedAt =
            if final.inner == { } then
              builtins.mapAttrs (_: ks: builtins.mapAttrs (_: k: groupIds k.children) ks) final.kids
            else
              builtins.mapAttrs (_: builtins.mapAttrs (_: groupIds)) childrenAt;
          arrivals = builtins.groupBy (m: m.id) (
            builtins.concatMap (
              n:
              let
                roots = final.edges.${n};
                children = key: childrenAt.${n}.${key} or [ ];
                keys = map (m: {
                  key = m.id;
                });
                expanded = builtins.genericClosure {
                  startSet = keys roots;
                  operator = x: keys (children x.key);
                };
              in
              roots ++ builtins.concatMap (x: children x.key) expanded
            ) nodeNames
          );
          projected = builtins.mapAttrs public final.seen;
          public =
            id: m:
            let
              i = m.minted or { };
              v = m.fired.value;
              exposed = i.fired.project {
                tuples = map (a: a.fired.t) ((if receiver == null then arrivals else all.arrivals).${id} or [ ]);
                path = m.fired.loc;
                owner = m.fired.loc;
                taken = m.formals;
                carrier = v ? fragments;
              };
              placed = classValues.labelEntry cnf true i.aspect v exposed.value;
              listed =
                if i.unlisted or false then
                  (if cutting then removeAttrs placed core.cutKeys else placed) // { includes = [ ]; }
                else if i ? partsOf then
                  if cutting then
                    builtins.intersectAttrs (removeAttrs i.entry [ "includes" ]) placed
                    // {
                      includes = keptOf i.kept placed.includes;
                    }
                  else
                    { includes = keptOf i.kept placed.includes; }
                else if i ? thin then
                  thinned i.thin placed
                else
                  placed;
            in
            {
              entry = (m.finishClass or (i.finishClass or (x: x))) listed;
              inherit (exposed) scope;
            };
          # The holders whose parts are decided at some node.
          servedParts = set (
            builtins.concatMap (
              n: builtins.filter (id: !(openAt.${n} ? ${id})) (map (h: h.holder) final.inner.${n})
            ) (builtins.attrNames final.inner)
          );
          # decided over the stored meet, never a rebuilt one
          declinedNestedAt = builtins.mapAttrs (
            n:
            builtins.mapAttrs (
              id: e:
              let
                v = final.seen.${id};
                kid = final.kids.${n}.${id};
                # false for each occurrence that asked
                all = map (
                  k:
                  let
                    asks = asksOf v k;
                  in
                  {
                    asks = set (map targetId asks);
                    off = set (map targetId (declinedOf e k.meet asks));
                  }
                ) kid.all;
                of =
                  if kid ? all then
                    builtins.filter (a: builtins.all (k: k.off ? ${a} || !(k.asks ? ${a})) all) (
                      unique (map targetId (builtins.concatMap (asksOf v) kid.all))
                    )
                  else
                    map targetId (declinedOf e kid.meet (asksOf v kid));
              in
              if v.parts == [ ] then
                of
              else
                # its own declaration names its parts: an empty reach is no edge where they are decided
                builtins.sort builtins.lessThan (
                  builtins.filter (a: a != v.aspect) of
                  ++ prelude.optional (!(openAt.${n} ? ${id}) && !(e ? ${v.aspect})) v.aspect
                )
            )
          ) nestedAt;
          # WHY A REACH HAS NO DECISION where a name of this library's own is what it lacks: the text of the
          # refusal, which the reader of the reach raises. One text for every spelling of the function. A reach
          # undecided for another reason has no entry.
          undecided =
            let
              text =
                n: aspect: loc: lacks:
                "${rdoor} (node '${n}'): part-argument-absent: aspect `${aspect}` writes a function at `${builtins.concatStringsSep "." loc}` that takes `${builtins.concatStringsSep "`, `" lacks}`, which nothing supplies. Write it at a class key, as a module function, where the module system of the class hands it the argument (`cnf.moduleArgs`), give the argument a default, or supply it: an entry of `suppliers`, bound at the node or above it.";
              # the text for an aspect with no edge among `edges`, asked for at each of `meets`, or null
              why =
                n: edges: meets: a:
                let
                  id = a.key or a;
                  v = guardValue a;
                  asked =
                    s:
                    if edges ? ${id} || declinedOf edges s [ a ] != [ ] then
                      [ ]
                    else if v ? fragments then
                      builtins.filter (demanded.openFor s) demanded.among.${id}
                    else if termGuard v && !(v ? writtenAtClassKey) then
                      [ v ]
                    else
                      [ ];
                  lacks = unique (
                    builtins.concatMap (g: builtins.filter demanded.unheld (demanded.requires g)) (
                      builtins.concatMap asked meets
                    )
                  );
                in
                if lacks == [ ] then null else text n id (v.meta.loc or [ id ]) lacks;
              said = prelude.filterAttrs (_: t: t != null);
              # A function in a static list that a way of the node's own reaches through an instance: with no
              # edge and not false, no condition decides it, and its place alone names it.
              open =
                n: id: rs:
                let
                  own = builtins.filter (r: r.own or false) rs;
                  r = builtins.head own;
                  g = guardValue (r.placed or id);
                  tests = if g ? condition then unique (T.readCtxHeads g.condition) else [ ];
                in
                if
                  own == [ ] || reaches.${n} ? ${id} || declinedOf reaches.${n} r.meet [ (r.placed or id) ] != [ ]
                then
                  null
                else
                  "${rdoor} (node '${n}'): function-undecided: no condition decides the function at '${id}', which is reached through an instance that received only what this node holds: it tests `${builtins.concatStringsSep "`, `" tests}`, and no entry of `suppliers` supplies what decides it. Correct a misspelt name, or supply the one left out.";
            in
            {
              reaches = builtins.mapAttrs (
                n: h:
                said (
                  builtins.mapAttrs (
                    a: rs:
                    let
                      lacks = why n reaches.${n} (map (r: r.meet) rs) ((builtins.head rs).placed or a);
                    in
                    if lacks != null then lacks else open n a rs
                  ) (builtins.groupBy (r: r.aspect) (builtins.attrValues h))
                )
              ) final.handled;
              nestedAt = builtins.mapAttrs (
                n:
                builtins.mapAttrs (
                  id: e:
                  let
                    v = final.seen.${id};
                    parts = builtins.filter (o: o.lacks or [ ] != [ ]) (openAt.${n}.${id} or [ ]);
                    o = builtins.head parts;
                  in
                  said (
                    let
                      kid = final.kids.${n}.${id};
                    in
                    if kid ? all then
                      # asked for at the meet of each occurrence that did
                      builtins.mapAttrs (_: xs: why n e (map (x: x.meet) xs) (builtins.head xs).a) (
                        builtins.groupBy (x: targetId x.a) (
                          builtins.concatMap (
                            k:
                            map (a: {
                              inherit a;
                              inherit (k) meet;
                            }) (asksOf v k)
                          ) kid.all
                        )
                      )
                    else
                      builtins.listToAttrs (
                        map (a: {
                          name = targetId a;
                          value = why n e [ kid.meet ] a;
                        }) (asksOf v kid)
                      )
                  )
                  // (if parts == [ ] then { } else { ${v.aspect} = text n v.aspect o.loc o.lacks; })
                )
              ) nestedAt;
            };
        in
        {
          inherit undecided;
          vertices = builtins.mapAttrs (id: m: {
            inherit (m) formals;
            # The one place where the relation gives an entry out, and so where it is asked whether that stands (lib/guard.nix, THE
            # QUESTION). Everything above reads lists and names of it for who leads where, without asking.
            entry =
              assert m.minted.fired.asks.__judged or null == null;
              assert (m.minted.fired.judged or true) && m.stands or true;
              if m.minted.fired.keyed or false then projected.${id}.entry else m.entry;
            scope = if m.minted.fired.keyed or false then projected.${id}.scope else m.scope;
            ${if m.parts != [ ] && servedParts ? ${id} then "parts" else null} = true;
          }) final.seen;
          instantiates = builtins.mapAttrs (_: m: [ m.aspect ]) final.seen;
          inherit
            reaches
            nestedAt
            openAt
            servedParts
            declinedNestedAt
            arrivals
            ;
          # Per handed scope and class key, the instances whose content a priority drops there: another
          # definition of the same aspect defines the class under a stronger one, wherever the instance
          # is reached. Asked only where the class is read.
          outranked =
            if builtins.catAttrs "ranks" (builtins.attrValues final.seen) == [ ] then
              { }
            else
              builtins.mapAttrs (
                n: ks:
                let
                  ms = final.edges.${n} ++ builtins.concatMap (k: k.children) (builtins.attrValues ks);
                  contested = builtins.filter (m: m ? against) ms;
                in
                if contested == [ ] then
                  { }
                else
                  prelude.genAttrs classKeysHere (
                    c:
                    let
                      loses =
                        m:
                        let
                          p = m.ranks c;
                        in
                        m ? against && p != null && p > m.against.${c};
                      lost = builtins.filter loses contested;
                    in
                    if lost == [ ] then { } else removeAttrs (set (ids lost)) (ids (builtins.filter (m: !(loses m)) ms))
                  )
              ) final.kids;
          declined = {
            reaches = builtins.mapAttrs (
              n: h:
              let
                attempts = builtins.groupBy (r: r.aspect) (builtins.attrValues h);
              in
              builtins.filter (
                a:
                !(reaches.${n} ? ${a})
                && builtins.all (r: declinedOf reaches.${n} r.meet [ (r.placed or a) ] != [ ]) attempts.${a}
              ) (builtins.attrNames attempts)
            ) final.handled;
            nestedAt = declinedNestedAt;
          };
        };
    in
    builtins.seq containmentChecked {
      inherit (all)
        vertices
        instantiates
        reaches
        nestedAt
        declined
        undecided
        outranked
        ;
      cut = if cutting then cut.published else null;
      inherit byNode containment;
      # THE INNERMOST VIEW (den-hoag-esbvg §2.3–2.4): per handed scope, the identifiers of its innermost
      # entities, in identifier order. A named derived view over `innerOf`, so it agrees with the
      # neighbourhood's `inner` by construction (ADR-0012, "where the result lives").
      innermost = builtins.mapAttrs (
        _: s: builtins.sort builtins.lessThan (map (k: byIdentity.${s.sources.${k}}) s.inner)
      ) sc;
    };
in
{
  inherit classValues;
  instanceOf = cnfDoor prelude "gen-aspects.instanceOf" (
    cnf:
    let
      mintAt = mint null cnf null;
    in
    instanceOptions (
      o:
      instanceRecord (
        r: value:
        removeAttrs (mintAt (o.scope or { }) r.aspect r.context r.sources value) [
          "ranks"
          "fired"
          "aspect"
        ]
      )
    )
  );

  # THE INSTANCE RELATION (den-hoag-0cmbt spec §2.6, owner-ruled C1; den-hoag-8g2rn): `instancesFor cnf
  # aspects { suppliers; containment; cuts; } scopes`,
  #   suppliers   = { <source identity> = { <key> = <value>; … }; … }
  #   scopes      = { <node> = { members; sources; lookup ? {}; }; }
  #   containment = { <identifier> = { parent; key; identity; marked; bindings; }; }
  #   cuts        = { <node> = [ <facts id> … ]; }     what a scope itself does not visit, `{ }` for nothing;
  #               | { <node> = { <place> = [ <facts id> … ]; }; }   the same at places inside its aspects
  #   ⇒ { vertices.<iid> = { formals; entry; scope; };          one content cell per instance id
  #                                                            (`parts = true` where a node is served
  #                                                            its inner parts, below)
  #       instantiates.<iid> = [ <aspect> ];               instance → declaration, exactly one
  #       reaches.<node>.<aspect> = [ <iid> … ];           scope → instance edges
  #       nestedAt.<node>.<iid>.<aspect> = [ <iid> … ];    reaching edges FROM vertices, per reading node
  #       declined = { reaches.<node> = [ <aspect> … ];    the walked guards decided FALSE, per
  #                    nestedAt.<node>.<iid> = [ … ]; };   handed scope and per (node, vertex), ascending
  #       undecided = { reaches.<node>.<aspect> = <why>;   the reaches a name of this library's own leaves
  #                     nestedAt.<node>.<iid>.<aspect> = <why>; };   undecided, each with its refusal
  #       cut = null | { <node> = { decided; pending; }; };  what a cut stopped, by place (lib/cuts.nix)
  #       containment = <the handed one-step record>;     carried unchanged, checked
  #       innermost.<node> = [ <identifier> … ]; }         per handed scope, identifier order
  # the materialised view (ADR-0012 clause 2) gen-delivery's `project` reads. Instances are nodes: the
  # reaching node is an edge, never a field of a vertex (ADR-0010 §4(a)). `<aspect>` is the facts id of
  # the parametric node. `instantiates` is an adjacency map (`id → [ids]`, the adjacency shape
  # gen-graph's classical doors read); `reaches` and `nestedAt` are grouped by `<aspect>` (`id → aspect
  # → [ids]`), their ids in minting order, each at its first occurrence. Never by id: ADR-0016 r5 lets
  # nothing durable depend on an `id_hash`, and an instance id moves when its aspect is renamed. A
  # vertex is shared by every node reaching it (one id, one application); its nested EDGES are per
  # reading node and occurrence, because a nested include fans out at the meet of what the including occurrence
  # stands for and the node (lib/occurrence.nix). `nestedAt` is their union by instance.
  # ORDER IS CANONICAL (ruling 13, den-hoag-8g2rn). A fan-out's siblings are the descendants in the
  # order of their IDENTIFIERS, `containment`'s attribute names (ADR-0016 r5's readable vertex names),
  # so ADR-0029's invariance under presentation is discharged here, by construction: the order reads
  # only the attribute names, never an identity and never an instance id.
  #
  # THE CONTAINMENT. `containment` is the entity graph's ONE-STEP containment, handed as data: one
  # record per entity under its identifier, its parent's identifier (null at a root), the key it
  # binds, its identity, whether it carries the isolation mark (ADR-0026: every entity is a boundary,
  # and a marked one is entered by no walk), and the argument bindings declared AT it. The closure is DERIVED, never handed (gate C1): an entity's
  # COORDINATE is its own key and bindings and every ancestor's; its descendants are every entity whose
  # upward walk reaches it without leaving a marked entity. An argument binding inherits down the
  # chain, and one re-declared below SHADOWS the ancestor's for the re-declaring entity and its
  # descendants, as a new binding id (owner-ruled 2026-10-05, gen-scope `argumentBinding` R10). It is read
  # by what is asked for there or below: a part asked for above reads the arguments of the entity it was
  # asked for, whichever entities it fans out over (owner-ruled 2026-12-29); an
  # ENTITY key is a level and is bound once along a chain.
  #
  # ONE HAND-OFF (den-hoag-esbvg §2.4). The relation carries `containment` unchanged and publishes
  # `innermost`, so a reader of the relation (gen-delivery's `forward`, through `project`) reads the
  # entity graph from the one value it was minted over and never takes it a second time. A node's
  # ENTITIES are the containment entities whose identity its sources bind, BY IDENTITY, never by the
  # node's name (the node and identifier namespaces are disjoint, linked only by identity); its
  # INNERMOST ones are those no other bound entity is contained in, the neighbourhood's `inner`.
  #
  # THE INSTANTIATION EDGE (ADR-0010 §4(a) clauses 1–3; van Antwerpen 2018 §2.5, (F-TApp), Fig. 11).
  # An instance is its own scope (one vertex per id); its `I` edge, `instantiates`, points at its
  # declaration, whose members stay reachable through it (`instantiates · includes`, the members
  # `graphFacts.includeSitesOf` publishes from the checked body term); the substitution σ is the
  # vertex's `formals`, a datum on the node and never a payload on the edge (ADR-0016 r3), applied to
  # each field where it is read (`entry` is resolved per field, gen-algebra `resolveFields`), so one
  # unsound member refuses at its own read and nothing else. The query returns the RESOLVED members
  # only: a context-dependent element is a `deferred` site (ADR-0010 §4(b)'s σ-dependent target), found
  # in `unresolvedIncludesOf` and, per instance, in `nested`.
  # Clause 4, reverse-order normalisation along a projection path, is VACUOUS by construction: no term
  # former binds a coordinate (gen-algebra cell `known-formers-bind-no-coordinate`), a nested
  # instance's σ restricts its parent's meet with the reading node, extended by one containment
  # descendant's coordinate whose crossed levels it takes; a descendant extends its ancestors'
  # coordinate (an entity key bound twice refuses), a node never binds against its entities'
  # coordinates, and a descendant rebinding an entity key a tuple binds refuses at a node and at a
  # meet; and the one place a path could carry two substitutions for one key, a nested door rebinding
  # an outer source, is refused (gen-rules `mkApply`). Cells `instance-scope.test-rebound-refused-whichever-scope` and the path-consistency
  # cells in `instances.nix` hold each premise.
  #
  # ONLY REACHED PAIRS ARE EDGES. A node's `members` (facts ids) are walked over `graphFacts`' local
  # include sites, through static nodes and inline `content`, stopping at parametric ones; those are
  # minted at the node's scope. A slot per (scope, parametric node) would be an edge where no scope
  # reaches, which a query following instance edges would deliver.
  #
  # A TUPLE'S CONTEXT IS DERIVED, never handed: `context = mapAttrs (k: src: suppliers.${src}.${k})
  # sources`. One source names one value per key by attrset construction, so two scopes sharing a
  # source cannot carry two values for it, and one scope never reads another's content (gate C-1). The
  # value lives on the node its source names (ADR-0016 r6); how several emissions of one supplier
  # compose is its assembler's, under the minting phase spec R§4.4 (spec §4.1 O4), never this relation's.
  #
  # THE DECISION (den-hoag-n8wb5). The edges are the reaches whose condition was decided TRUE. A
  # walked first-order guard with no edge is DECLINED, listed in `declined.reaches.<node>` (or
  # `declined.nestedAt.<node>.<iid>`), iff its condition was decided FALSE at every tuple tried: the
  # node's tuples for roots and each reaching meet's tuples for plain and nested exits. The
  # third outcome is the evaluator's REFUSAL R (quf7g OQ1, design Section 2): under the open world a
  # condition testing a coordinate no supplier supplies is refused by name, and `GT.decide` carries that
  # refusal as `null`, which is neither TRUE nor FALSE, so the guard is in neither set and the consumer
  # refuses the reach. Under a declared coordinate set the absence is FALSE (Clark completion), and so it
  # is under the open world where some supplier supplies the name (`suppliedNames`): the set is derived
  # from the suppliers, so what they hold must be known before the relation, and a scope handed without a
  # value bound on it reads that value as FALSE. `eq` over an absent coordinate does not fire, FALSE in
  # both worlds. `class` and `tags` are in no framework's declaration, so under a declared set too a function
  # that requires one no supplier holds is undecided where the rest of its condition holds
  # (`demanded`), in every spelling, and for one of several definitions as for the only one. `undecided`
  # says why for such a reach and no other, in the words its reader refuses with; only a refusal reads it.
  # A carrier is declined where each of its definitions is. A guard never walked at a scope is
  # in neither set too. `declined` selects only between "no edge" and "refuse" for an empty reach:
  # a declined reach is no edge (ADR-0019), so a reader never folds, counts or orders over it. Each
  # decline reads only its own scope's or vertex's tuples. A
  # function written at a class key is decided by names (`classAsks`), so with no edge it is declined.
  #
  # FAN-OUT (design §3; ruling 7, T1). `admits` decides whether a tuple can mint at all: a
  # first-order guard where its condition holds at the tuple's context (`holdsAt`), and so each
  # definition of a carrier for itself (`partsAt`): one aspect can have instances at both.
  # At a tuple (a node's, or a meet): the tuple when it admits; otherwise each descendant of its
  # innermost held entities whose coordinate admits AND whose chain crosses, below the entities the
  # reading node binds, only levels whose key the minted instance takes (`crosses`); otherwise no edge,
  # and the consumer's door names it. A descendant's tuple is its coordinate, a function of the entity
  # alone, so a nested instance minted from it shares the direct instance's id.
  #
  # THE PASSES (spec §2.5's depth passes). Pass d+1 reads only the MEMBERS of pass-d vertices, through
  # each vertex's `instantiates` edge: its declaration's published sites (`graphCore`'s
  # `instanceSites`, the classification `project` descends, inline `content` included), each `deferred`
  # one classified at its own position of the vertex's fired `includes` and no other field read. Its
  # parametric targets are minted, per node and occurrence of the vertex there, at THE MEET of what the occurrence
  # stands for and the node's tuple: what the node binds is bound before any
  # fan-out is tried, so an instance inconsistent with the node is never minted on its account, and the
  # levels already crossed are the node's, never the vertex's. The meet is built once per (node,
  # occurrence), in the pass that reaches the pair, and the decision reads that stored meet. Its STATIC
  # targets resolve at NODE
  # scope (htfv3 Open 4): their parametric includes become `reaches.<node>` edges for every node
  # reaching the vertex, never `nested` ones. One vertex index over all depths at once diverges
  # (ADR-0033 clause 1), so each pass's index is built from the previous pass's alone.
  #
  # TERMINATION. Containment is a finite forest (a cycle refuses). Every vertex's aspect is a node of
  # this finite tree, and its formals are a sub-map of a node's tuple, a meet or a containment
  # coordinate, so the id space is finite. A pass that mints no new id and reaches no new (node, vertex) pair ends the
  # loop, and every other pass adds one of the two. A self-including aspect re-mints its own id.
  #
  # THE INNER PARTS (den-hoag-m4ows). A function written in an instance's `includes` that reads a
  # coordinate the instance does not take is no content of the shared entry: it is one more instance of
  # the declaration, an edge `nestedAt.<node>.<iid>.<aspect>` of its holder, minted where its named spelling
  # is: for each entity the holder is reached with at that node, else for each descendant it crosses to,
  # else for nobody. A holder with an undecided part lists none and declines none, so the reader refuses
  # it. A function that reads only what the instance takes stays content. At a NESTED KEY, the bare entry
  # can give only one answer. Its surviving readers must agree on each free source the function
  # reads. A missing required source or a disagreement refuses at the field, never at the id.
  #
  # WHAT IS MINTED WHERE. A first-order guard is minted where its condition holds at the tuple's
  # context (`holdsAt`), keyed on its derived reads (den-hoag-lwbb1). A sealed or foreign include site
  # is not walked.
  #
  # THE SOURCE DOOR (den-hoag-fkkzk, owner-ruled 2026-10-05, arm (d)). A source is refused iff it is
  # a node id of THIS relation's own graph: an aspect node's id (`aspectIdOf`) or one of its vertices.
  # Such a node supplies no argument: the reaching instance is an edge, never a formal's source
  # (design §3), and a vertex id as a source is a same-pass relatum, which r7 forbids. Every other id is
  # admitted, whatever its kind tag spells (ADR-0035): membership is by the exact id string, so an
  # honest framework kind `aspect` is never taken for a node, and only an identical preimage, the
  # forger's case, matches. STATED DIVERGENCES (ADR-0025 item 1), the limbs the retired spelling list
  # covered and membership cannot: an instance id minted by an EARLIER relation, not a vertex of this
  # one, is admitted; and `instanceOf` alone holds no graph, so it refuses no source by kind.
  # Checked once over the final vertices, so a vertex is minted before its source is read against them.
  # The kind tag only EXCLUDES: `aspectId` mints every node id under the kind `aspect`, so a source of
  # another kind cannot be one and is admitted without reading the node ids, while a source of kind
  # `aspect` is admitted or refused by membership alone.
  #
  # WHAT IT FORCES. Reading any field forces every pass: each reached instance is applied once (its
  # body decides the next pass) and hashed once, so a mint refusal (a non-identity source), the source
  # door or the supplier door fires on any read, shared by every node, as `realize`'s `_contentCheck`
  # already shares it. The source door forces no unreached node unless a minted formal's source is
  # of kind `aspect` (den-hoag-biefe). Only then does it force every node's `aspectIdOf`, once per
  # relation, because a digest is one-way: a source can be shown to differ from a node's id only by
  # minting that id. ITS BOUND, enumerated (ADR-0025 item 1): with such a source, a node with no
  # identity (an unchecked first-order guard, never placed at an aspect position) refuses the
  # relation even where no scope reaches it.
  #
  # ONE ID, SEVERAL CONTRIBUTIONS. Equal ids from several reaching identifiers (nodes, or parent
  # vertices) are one vertex, whose content is the contribution of the earliest pass and, within a
  # pass, of the least reaching identifier under string order (spec §2.5, obligation 2). Equal ids
  # mean equal formals, so the same source per received key, so the same `suppliers` value: the
  # contributions are one declaration applied to one input, identical by construction, and the order
  # picks among identical structural values. A nested field uses all surviving reader tuples.
  # No content rule is exercised (ADR-0016 OPEN 2.C is not reached).
  #
  # THE DOORS, each a catchable `throw` naming the node, containment entity or include position:
  # a placed guard has no node at a repeated sighting of a named include; the input is not
  # `{ suppliers; containment; cuts; }`; `suppliers`, `scopes`, `containment` or `cuts` is not an attrset; a
  # scope is not `{ members; sources; lookup ? {}; }` (the retired `context` and `descendants` are unknown fields);
  # `members` is not a list or names an id that is not a node of this tree; `sources` is not an
  # attrset; a containment record is not exactly `{ parent; key; identity; marked; bindings; }`, its
  # `parent` neither null nor an identifier, its `key` not a string, its `bindings` not an attrset, its
  # `marked` not a bool, or it is keyed by its own identity; two identifiers carry one identity; a
  # parent chain is a cycle; an entity key is bound twice along a chain; a node binds an entity under
  # another key than its own, or binds a key against the coordinate of an entity it binds (the
  # override belongs on a containment record, where it shadows); a descendant rebinds an entity key a
  # node or a meet binds; a tuple key whose source is not a string, is not a name in `suppliers`, or
  # names an entry that is not an attrset holding that key. The containment doors and the supplier
  # door over every coordinate refuse at every call, whichever nodes are read. The supplier door reads
  # key names only, so no supplied value is forced.
  #
  # COST (derived; spec §3b G1 measures it): one application and one hash per distinct reached
  # instance, one attribute lookup per (tuple, key), the static walk per node, the members'
  # classification once per DECLARATION, and per vertex only its `deferred` positions. Two routes: the whole relation is O(Σ reach) over every handed scope,
  # and a reader of one node pays all of it, the price of sharing a vertex across nodes; handed ONE
  # scope, it is O(reach(n)), constant in N. Restriction applies to structural reach. Dropping a
  # reader can change a shared entry's nested fields. The first marked read indexes arrivals once
  # for the relation. Only readers of that vertex participate in a field's source check.
  #
  # THE STEPS (den-hoag-7gp66 P2 L5, rules 4 and the keyed-record ruling): the aspect tree is
  # configuration (the registry the relation resolves against, built once when partially applied);
  # `suppliers`, `containment` and `cuts`, what the scopes are read against, with no natural order
  # between them, are one keyed open record (R5: a missing field refused by name at its application, an extra one admitted); the
  # SCOPES are the subject, positional and last, since the restriction property below makes the
  # relation a function of the scopes handed: `instancesFor cnf aspects env` maps over scope sets.
  instancesFor = cnfDoor prelude "gen-aspects.instancesFor" (
    cnf: aspects:
    let
      core = factsModule.graphCore true cnf aspects;
      # where scopes cut, though no aspect can say so
      coreUnderCuts = factsModule.graphCore "cuts" cnf aspects;
      publicCore = factsModule.graphCore false cnf aspects;
    in
    instancesForRecord (
      {
        suppliers,
        containment,
        cuts,
        ...
      }:
      scopes:
      instancesForCore cnf aspects (
        if cuts == { } then core else coreUnderCuts
      ) publicCore suppliers containment cuts scopes
    )
  );
}
