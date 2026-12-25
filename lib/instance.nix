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
  cnfDoor,
  hashIdentity,
  guardVocabOf,
  GT,
  graphCore,
  aspectId,
  labelEntry,
}:
let
  inherit (import ./cnf.nix) nodeKindsOf;
  inherit (import ./walk.nix) isGuardLeaf;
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
  memberKey = m: "${m.at}|${builtins.toJSON m.told}";
  mint =
    cnf:
    let
      inherit (guardVocabOf cnf) fireInstance openInstance canWrite askedAgain;
      labelled = labelEntry cnf;
    in
    # `known`: the names the value reads, where the caller holds them already; null otherwise.
    # `bound`: what the READER binds itself. An aspect module reads the instance's value, the parts inside it included, and
    # what it writes is the instance's own content. So where a module can write and the body holds such parts, the instance
    # takes all its reader binds: they are fired in it, for that reader, and its id says so. Which names they read is not
    # asked, for the parts inside them would have to be opened to tell: a part nobody reads stays closed.
    # `hints`, by the id: the ways the instance was reached at this node, where they are more than the node itself
    # (`settled`). What a part has that reads something the reader does not bind hangs on them, so the id names them.
    # `ask own ways part`: that answer (`askAt`). `first`: by the sources the guard reads, what it opens to and whether its
    # body holds parts (`openedFor`), or { } where nobody keeps it.
    first: hints: ask: bound: known: scope: aspect: context: sources: value:
    let
      guarded = builtins.isAttrs value && (value.__guard or false) == true;
      carrier = guarded && value ? fragments;
      fragments = if carrier then value.fragments else [ ];
      at = "aspect `${prelude.concatStringsSep "." (value.meta.loc or [ "<guard-carrier>" ])}`";
      idOf = aspect: formals: hashIdentity "aspect-instance" [ "aspect" "formals" ] (l: { inherit aspect formals; }.${l});
      base = idOf aspect formals;
      hint = if open then hints.${base} or null else null;
      # where no module can, the id is what the guard reads, and nothing is fired for it
      writes = canWrite value;
      # A first-order guard (or a carrier's record fragment) receives the coordinates it READS, derived
      # from its terms (design Section 3, the instance rule), that the context supplies.
      readsOf =
        g:
        builtins.filter (k: context ? ${k}) (
          GT.derivedReads cnf context (
            GT.checkGuardIn null (value.meta.loc or [ "<guard-carrier>" ]) cnf at (g // { __guard = true; })
          )
        );
      received =
        if known != null then
          builtins.filter (k: context ? ${k}) known
        else if !carrier then
          readsOf value
        else
          builtins.attrNames (
            prelude.genAttrs (builtins.concatMap readsOf (builtins.filter (f: f.kind == "record") fragments)) (
              _: null
            )
          );
      missing = builtins.filter (k: !(sources ? ${k})) received;
      notIdentity = builtins.filter (k: kindOf sources.${k} == null) received;
      own = prelude.genAttrs received (k: sources.${k});
      formals = own // (if open then taken else { });
      # a name another binding overrules here is that binding's, not the reader's
      taken = prelude.filterAttrs (k: src: !(own ? ${k}) && sources.${k} or null == src) bound;
      args = {
        inherit context sources scope;
      };
      # the guard is opened once, here or for all readers that agree on what it reads, however often its parts are fired
      once = first.${builtins.toJSON own} or { opened = openInstance args value; };
      plain = fire { };
      open = writes && once.holds or (plain.holds or false);
      fire =
        extra:
        fireInstance (if writes then once.opened else null) (if known != null && value ? condition then received else null) (builtins.attrNames extra)
          (if ask == null || !writes then null else ask own hint)
          args
          value;
      once' = if open && taken != { } then fire taken else plain;
      # an aspect that stands as an element of a list, given by value: the modules are asked again for the element (lib/guard.nix `elementOf`)
      fired =
        if !writes || !((value.meta or { }) ? listed) || !(builtins.isAttrs once'.value) then
          once'
        else
          let
            again = askedAgain (if ask == null then null else ask own hint) args (value.meta.listed // (if once' ? stated then { inherit (once') stated; } else { })) once';
            was = once'.folded or carrier;
          in
          once'
          // {
            inherit (again) value;
            folded = if was == true then true else k: was != false && was k || again.folded k;
          };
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
      {
        id = if hint == null then base else idOf "${aspect}/for/${builtins.hashString "sha256" (builtins.toJSON (map memberKey hint))}" formals;
        inherit base open own;
        # the fired body with each class value placed and labelled in place (`labelEntry`): a class-root
        # `mkIf` discharged, the aspect's own coordinates as the label (never the instance id), and the
        # static fold's import depth. Identity (`id`) reads none of it.
        entry = labelled {
          loc = value.meta.loc or [ "<instance>" ];
          file = value.meta.file or "<unknown-file>";
          folded = fired.folded or carrier;
          element = value.meta.element or false;
        } fired.value;
        inherit (fired) scope;
        inherit writes;
        inherit formals;
        ranks = fired.ranks or null;
      };
  instancesForRecord = prelude.door {
    name = "gen-aspects.instancesFor";
    required = [
      "suppliers"
      "containment"
    ];
    open = true;
  };
  instancesForCore =
    cnf: aspects: suppliers: containment: scopes:
    let
      core = graphCore cnf aspects;
      inherit (core.facts) nodeData includeSitesOf placedGuards;
      origin = cnf.providerPrefix;
      mintAt = mint cnf;
      rdoor = "gen-aspects.instancesFor";
      inherit (guardVocabOf cnf) applyGuardScopedCore fireInstance openInstance canWrite elementOf takesContent mayReadConfig classKeysHere;
      set =
        xs:
        builtins.listToAttrs (
          map (x: {
            name = x;
            value = null;
          }) xs
        );
      unique = xs: builtins.attrNames (set xs);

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
      scopeOf =
        hints: n: s:
        let
          door = "${rdoor} (node '${n}')";
          r =
            prelude.checkOptions door
              [
                "members"
                "sources"
              ]
              (
                prelude.checkRequired door [
                  "members"
                  "sources"
                ] s
              );
          unknown = builtins.filter (m: !(builtins.isString m && nodeData ? ${m})) r.members;
          m = builtins.head unknown;
        in
        if !(builtins.isList r.members) then
          throw "${door}: `members` must be a list of facts ids, not a ${builtins.typeOf r.members}."
        else if unknown != [ ] then
          throw "${door}: member ${
            if builtins.isString m then "'${m}'" else "of type ${builtins.typeOf m}"
          } is not a node of this tree; a member is a `graphFacts` node id (resolve a local key through `nodeIdOf`)."
        else
          let
            t = tupleOf door { inherit (r) sources; };
            io = innerOf t.sources;
            ds = neighbourhood door t io;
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
              let
                self = t // {
                  inherit (r) members;
                  inherit hints;
                  inherit (io) inner;
                  # crosses asks only which names are bound, never for a winning source.
                  bound = builtins.zipAttrsWith (_: _: true) ([ t.sources ] ++ coordinates);
                  below = { };
                  told = { };
                  descendants = ds;
                  node = self;
                  group = groupOf self [
                    {
                      at = "";
                      below = { };
                      told = { };
                    }
                  ];
                };
              in
              self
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
            # the part of the coordinate that is entities, built on the parent's
            entities =
              (if entities.${x}.parent == null then { } else chains.${entities.${x}.parent}.entities)
              // {
                ${entities.${x}.key} = entities.${x}.identity;
              };
            # the entity keys along the chain, the LEVELS a fan-out from an ancestor crosses
            levels = map (y: entities.${y}.key) up;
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
        x: _: tupleOf (edoor x) { inherit (chains.${x}) sources; } // {
          inherit (chains.${x}) entities;
        }
      ) entities;
      # THE DERIVED VIEW: identity of x → { <identifier of each descendant> = its tuple }, transitive
      # over `parent`, never entering a marked entity; siblings in identifier order by construction.
      dView =
        builtins.mapAttrs
          (
            _: ps:
            builtins.listToAttrs (
              map (p: {
                name = p.y;
                value = dTuple.${p.y};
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
      neighbourhood =
        door: t:
        { held, inner }:
        let
          miskeyed = builtins.filter (k: entities.${byIdentity.${t.sources.${k}}}.key != k) held;
          maps = map (k: dView.${t.sources.${k}} or { }) inner;
          cands = builtins.attrValues (
            builtins.foldl' (acc: m: builtins.intersectAttrs m acc) (builtins.head maps) (builtins.tail maps)
          );
          # The keys the tuple binds that the descendant binds to another source, in name order. Only
          # entity keys can be rebound (a shadowing argument binding is the descendant's own), and the
          # level test, linear in depth, runs last, on a key already found rebound.
          rebinds =
            d:
            builtins.filter (
              k: d.entities ? ${k} && t.sources.${k} != d.sources.${k}
            ) (builtins.attrNames t.sources);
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
        else
          map checked cands;
      sc =
        if !(builtins.isAttrs suppliers) then
          throw "${rdoor}: `suppliers` must be an attrset `<source identity>.<key> = <value>`, not a ${builtins.typeOf suppliers}."
        else if !(builtins.isAttrs scopes) then
          throw "${rdoor}: `scopes` must be an attrset of node scopes, not a ${builtins.typeOf scopes}."
        else
          builtins.mapAttrs (scopeOf { }) scopes;
      nodeNames = builtins.attrNames sc;

      # ── what a node is ──
      # A guard record or carrier: the shapes `instanceOf` mints.
      mintable = v: (v.__guard or false) == true;
      termGuard = v: (v.__guard or false) == true && v ? condition;
      # Whether a tuple can mint the aspect at all: a first-order guard where its condition holds
      # (lib/guard-term.nix `holds`); a carrier's fragments fire at the tuple and decide themselves.
      admits = t: p: !(termGuard p.value) || GT.holds cnf t.context p.value;
      aspectIdOf = builtins.mapAttrs (_: aspectId origin) nodeData;

      # A part to mint: a declaration, or one written inside an instance's body, named by its place there.
      # `outer` is what the function around such a part took: it stays in its scope (lexical capture).
      partOf = builtins.mapAttrs (a: value: {
        inherit value;
        aspect = a;
        id = aspectIdOf.${a};
        scope = { };
        outer = { };
        reads = readsOf value;
        needs = needsOf value;
        ${if value ? fragments then "defs" else null} = defsOf value;
      }) nodeData;
      # what each of several definitions asks: `guard` null where it asks nothing
      defsOf =
        v:
        map (
          f:
          if f.kind != "record" then
            {
              guard = null;
              reads = [ ];
              needs = [ ];
            }
          else
            rec {
              guard = guardOf f;
              reads = GT.derivedReads cnf everyKey guard;
              needs = requiredIn guard.condition;
            }
        ) v.fragments;
      # whether the definition `i` of the part holds at a tuple
      holdsIn =
        t: p: i:
        let
          inherit (builtins.elemAt p.defs i) guard;
        in
        guard == null || GT.holds cnf t.context guard;
      # One the guard check refuses gets no instance: its site stays sealed, and refuses where it is reached.
      innerPart =
        v: x:
        let
          at = "a part written inside aspect `${v.aspect}`";
          guard = GT.checkGuardIn null (x.value.meta.loc or [ "<inline>" ]) cnf at x.value;
          value = elementOf (v.around or { }) (if x.pos == [ ] then 0 else prelude.last x.pos) (
            if x.value ? fragments || x.value ? __checkedUnder then x.value else guard
          );
          reads = builtins.tryEval (readsOf value);
          aspect = v.id + builtins.concatStringsSep "" (map (i: "/includes/${toString i}") x.pos);
        in
        if !reads.success then
          [ ]
        else
          [
            {
              inherit value aspect;
              id = aspect;
              # where in the body, without who holds it
              place = "written at " + builtins.concatStringsSep "/" (map toString x.pos);
              inherit (v) scope;
              outer = v.tuple;
              reads = reads.value ++ builtins.attrNames v.tuple;
              needs = needsOf value ++ map (k: [ k ]) (builtins.attrNames v.tuple);
              ${if value ? fragments then "defs" else null} = defsOf value;
            }
          ];
      readsOf =
        v:
        if v ? fragments then
          builtins.concatMap (f: GT.derivedReads cnf everyKey (guardOf f)) (
            builtins.filter (f: f.kind == "record") v.fragments
          )
        else if mintable v then
          GT.derivedReads cnf everyKey v
        else
          [ ];
      # What a part cannot do without: each requirement is a list of names, one of which must be bound (an
      # `any` in its condition is one requirement with alternatives). A name it reads with a default is not
      # among them, and neither is one that only some of several definitions require.
      requiredIn =
        t:
        if t.__bodyTerm == "Has" then
          [ [ t.name ] ]
        else if t.__bodyTerm == "Eq" then
          [ [ (builtins.head t.path) ] ]
        else if t.__bodyTerm == "All" then
          builtins.concatMap requiredIn t.items
        else if t.__bodyTerm == "Any" && builtins.all (i: requiredIn i != [ ]) t.items then
          [ (builtins.concatLists (builtins.concatMap requiredIn t.items)) ]
        else
          [ ];
      needsOf = v: if termGuard v then requiredIn v.condition else [ ];
      # A part of several definitions, cut to those at `is`. A definition left out keeps its place and says nothing, for what
      # else is told of the definitions (`meta.files`, `depths`, `layout`) goes by the place.
      cutTo =
        p: is:
        let
          v = p.value;
        in
        askedBy p is
        // {
          value = v // {
            fragments = prelude.imap0 (i: f: if builtins.elem i is then f else leftOut // { stated = f.stated or f; }) v.fragments;
          };
          # what the whole opens to is not what a cut does
          first = { };
          needs = builtins.concatMap (i: (builtins.elemAt p.defs i).needs) is ++ map (k: [ k ]) (builtins.attrNames p.outer);
          # an aspect module writes into it by what the whole aspect says (lib/guard.nix `stated`), so it takes what that reads
          ${if canWrite v then "takes" else null} = p.takes or p.reads;
        };
      # a part that reads what its definitions at `is` read
      askedBy =
        p: is: p // { reads = builtins.concatMap (i: (builtins.elemAt p.defs i).reads) is ++ builtins.attrNames p.outer; };
      leftOut = {
        kind = "unconditional";
        body = null;
      };
      # the definitions of a part, each as a part of one definition; a part of one is itself
      lonesOf =
        p:
        if !(p.value ? fragments) then
          [ p ]
        else
          prelude.imap0 (i: d: askedBy p [ i ] // { inherit (d) needs; value = if d.guard == null then { } else d.guard; }) p.defs;
      # EACH OF SEVERAL DEFINITIONS IS FOR WHOM IT SAYS, as a function defined once is: a definition never moves another's
      # scope, and none is left out because another one holds here. Those that share a scope stay together, as one instance.
      # First those that hold in the scope itself, then, for each entity below it, those that hold for nobody but there (`t`).
      partsAt =
        s: p:
        let
          own = bind s p s.below;
          all = builtins.genList (i: i) (builtins.length p.defs);
        in
        if s.below == { } && builtins.all (holdsIn own p) all then
          [ p ]
        else
          let
            alone = map (i: askedBy p [ i ]) all;
            here = builtins.filter (i: holdsIn (bind s (builtins.elemAt alone i) s.below) p i) all;
            away = builtins.filter (i: !(builtins.elem i here)) all;
            further = builtins.concatMap (
              below:
              let
                is = builtins.filter (i: crosses below (builtins.elemAt alone i)) away;
                q = shareAt below is;
                t = bind s q below;
              in
              if builtins.any (holdsIn t p) is then [ (q // { inherit is t; }) ] else [ ]
            ) (if away == [ ] then [ ] else belowsOf s);
            rest = builtins.filter (i: !(builtins.any (q: builtins.elem i q.is) further)) all;
            # A left-out definition that also holds at the scope is content the whole part has there under
            # the same sources, so the cut is another instance and its id names the definitions it holds.
            shareAt =
              below: is:
              let
                q = cutTo p is;
                t = bind s (q // { only = q.reads; }) below;
              in
              if
                builtins.any (i: !(builtins.elem i is) && holdsIn t p i) all
              then
                q // { id = "${p.id}/definitions/${builtins.concatStringsSep "," (map toString is)}"; }
              else
                # nothing left out holds there: it is the whole part, resolved where these definitions are
                p // { inherit (q) needs; seek = q.reads; only = q.reads; };
          in
          (
            if here == [ ] then
              [ ]
            else if s.below == { } then
              [ p ]
            else
              map (shareAt s.below) (
                builtins.filter (builtins.any (i: builtins.elem i here)) (
                  builtins.attrValues (builtins.groupBy (i: (bind s (builtins.elemAt alone i) s.below).from) rest)
                )
              )
          )
          ++ further;
      guardOf = f: GT.checkGuardIn null [ "<fragment>" ] cnf "a definition" (f // { __guard = true; });
      # under an open world a closure over the whole context reads every key a supplier names
      everyKey = builtins.foldl' (acc: s: acc // s) { } (builtins.attrValues suppliers);
      inners = builtins.concatMap (
        s:
        if s.kind == "nested" then
          [ s ]
        else if s.kind == "content" then
          inners s.sites
        else
          [ ]
      );
      locals =
        sites:
        builtins.concatMap (
          s:
          if s.kind == "local" then
            [ s.target ]
          else if s.kind == "content" then
            locals s.sites
          else
            [ ]
        ) sites;
      missingTarget =
        id:
        throw (
          "${rdoor}: gen-aspects could not resolve the placed guard at '${id}'. "
          + "A named include with a guard can have several sightings but only one guard declaration. "
          + "Declare the guard separately and include it by key."
        );
      # The parametric nodes reached from `ids` through static nodes, never entering a parametric one.
      paramsFrom =
        ids:
        builtins.filter (a: mintable nodeData.${a}) (
          map (x: x.key) (
            builtins.genericClosure {
              startSet = map (k: { key = k; }) ids;
              operator =
                x:
                if !(nodeData ? ${x.key}) then
                  missingTarget x.key
                else if isGuardLeaf nodeData.${x.key} then
                  [ ]
                else
                  map (k: { key = k; }) (locals includeSitesOf.${x.key});
            }
          )
        );

      plainFrom =
        ids:
        builtins.filter (a: !(mintable nodeData.${a})) (
          map (x: x.key) (
            builtins.genericClosure {
              startSet = map (k: { key = k; }) ids;
              operator =
                x: if isGuardLeaf nodeData.${x.key} then [ ] else map (k: { key = k; }) (locals includeSitesOf.${x.key});
            }
          )
        );

      # The parametric nodes each handed scope reaches by itself, and by such a node the scopes.
      ownParams = builtins.mapAttrs (_: s: paramsFrom s.members) sc;
      readersOf = builtins.groupBy (x: x.part) (
        builtins.concatMap (node: map (part: { inherit part node; }) ownParams.${node}) nodeNames
      );
      # WHAT A DECLARED GUARD OPENS TO, AND WHETHER ITS BODY HOLDS PARTS, by the sources it reads: the same for every node that
      # gives it the same, so it is learnt once for them and not at each. Kept for the nodes that reach the guard by
      # themselves, and at an instance for the guards its body lists (`openedIn`), never for all nodes: that would be one entry
      # per guard and node, whoever reads it. Only where a module can write, for only there does the id depend on it, and not
      # under an open world, where a function over the whole context reads what the node has.
      keepsOpened = p: GT.declaredFor cnf != null && canWrite p.value;
      openedWith =
        p: sources:
        let
          args = {
            context = builtins.mapAttrs (k: src: suppliers.${src}.${k}) sources;
            inherit sources;
            scope = { };
          };
          opened = openInstance args p.value;
        in
        {
          inherit opened;
          holds =
            (fireInstance opened (if p.value ? condition then builtins.attrNames sources else null) [ ] null args p.value)
            .holds or false;
        };
      # a part an instance lists, with what it opens to for the readers of the instance that give it the instance's sources
      openedIn =
        tuple: a:
        let
          p = partOf.${a};
          sources = builtins.intersectAttrs (set p.reads) tuple;
        in
        if keepsOpened p then p // { first.${builtins.toJSON sources} = openedWith p sources; } else p;
      openedFor = builtins.listToAttrs (
        builtins.concatMap (
          p:
          let
            takes = set p.reads;
          in
          if !(keepsOpened p) then
            [ ]
          else
            [
              {
                name = p.id;
                value = builtins.mapAttrs (_: same: openedWith p (builtins.head same)) (
                  # one node alone learns it from its own firing
                  prelude.filterAttrs (_: same: builtins.tail same != [ ]) (
                    builtins.groupBy builtins.toJSON (
                      map (r: builtins.intersectAttrs takes sc.${r.node}.sources) (readersOf.${p.aspect} or [ ])
                    )
                  )
                );
              }
            ]
        ) (builtins.attrValues partOf)
      );
      # ── a vertex: one record per mint, whose body is classified once ──
      mintOne =
        s: p: t:
        let
          i = mintAt (p.first or openedFor.${p.id} or { }) s.node.hints (askAt s p) s.node.sources (p.takes or p.reads) p.scope p.id t.context t.sources p.value;
          entry = if p ? unlisted then i.entry // { includes = builtins.filter isHeld i.entry.includes; } else i.entry;
          sites = core.instanceSites p.aspect entry;
          targets = locals sites;
          # what it was handed, never what it takes for its parts: only that is told to the parts below
          tuple = p.outer // i.own;
          absent = builtins.filter (
            i:
            let
              f = builtins.elemAt p.value.fragments i;
            in
            f.kind == "record" && !(holdsIn t p i)
          ) (builtins.genList (i: i) (builtins.length (p.value.fragments or [ ])));
          params = builtins.filter (r: mintable (nodeData.${r} or (missingTarget r))) targets;
        in
        # Every reader mints its own; of equal ids one is kept, and only its `vertex` is ever read (`index`).
        {
          inherit (i) id base ranks;
          inherit tuple;
          inherit (p) aspect;
          # the same instance at the same node, which has learnt more ways to it (`settleAt`)
          inherit p t;
          vertex =
          let
            # static targets: their parametric reach, resolved at the vertex's meet, as `params` are
            statics = paramsFrom (
              builtins.filter (r: !(isGuardLeaf (nodeData.${r} or (missingTarget r)))) targets
            );
          in
          {
            listed = map (openedIn tuple) params;
            listedStatics = map (openedIn tuple) statics;
            inherit (i)
              id
              formals
              scope
              ;
            inherit entry params;
            inherit (i) writes open base;
            plains = plainFrom (builtins.filter (r: !(isGuardLeaf (nodeData.${r} or (missingTarget r)))) targets);
            inherit tuple;
            inherit (p) aspect;
            inherit absent;
            ${if p.value ? fragments then "several" else null} = true;
            inners = builtins.concatMap (innerPart {
              inherit (i) id scope;
              inherit (p) aspect;
              inherit tuple;
              around = p.value.meta or { };
            }) (inners sites);
            # the parametric targets this vertex's tuple decided, admitted or not
            walked = unique params;
            inherit statics;
          };
        };
      # ONE SCOPE PER PART. `s` is the reading node with the entities selected `below` it: those that the
      # functions around the part were fanned out to, whether or not they are among its own arguments. A part
      # reads at the deepest of them that it reads itself, and at the reading node where it reads none. What
      # those functions took (`told`) is kept, except by a part that newly receives a deeper entity.
      pathOf =
        below:
        builtins.sort (x: y: builtins.length chains.${x}.up < builtins.length chains.${y}.up) (
          map (k: byIdentity.${below.${k}}) (builtins.attrNames below)
        );
      # an instance of some of a part's definitions is given only the names those read
      only = p: sources: if p ? only then builtins.intersectAttrs (set p.only) sources else sources;
      bind =
        s: p: below:
        # at the reading node itself, with nothing selected
        if below == { } then
          rec {
            inherit below;
            sources = only p (s.sources // s.told // p.outer);
            at = "";
            from = "";
            context = builtins.mapAttrs (k: src: suppliers.${src}.${k}) sources;
          }
        else
        let
          down = pathOf below;
          at = if down == [ ] then "" else prelude.last down;
          met = srcs: builtins.any (k: srcs ? ${k});
          own = builtins.filter (k: below ? ${k}) (p.seek or p.reads);
          x =
            if own == [ ] then
              null
            else
              prelude.last (pathOf (builtins.intersectAttrs (set own) below));
          # an entity the function around the part had itself: what that function took stays with the part
          had = x == null || builtins.any (k: s.below.${k} or null == entities.${x}.identity) own;
          sources =
            # below the node only what the entities declare: a value the node alone was handed is its own
            only p (
              (
              if x == null then
                s.sources
                // (if at == "" then { } else chains.${at}.entities)
              else
                chains.${x}.sources
            )
            // (if had then s.told else { })
            // p.outer
            );
        in
        {
          inherit sources below at;
          from = if x == null then "" else x;
          context = builtins.mapAttrs (k: src: suppliers.${src}.${k}) sources;
        };
      # The tuples a part is tried at: the scope's own, and where that does not admit, each descendant's
      # whose every LEVEL below the reading node the part takes (den-hoag-8g2rn T1, den v1's fan-out): a
      # {dot} aspect does not fan through the user level from a host node, a {user, dot} one fans over pairs.
      fanAt =
        s: p:
        map (bind s p) (builtins.filter (below: crosses below p) (belowsOf s));
      belowsOf = s: map (d: removeAttrs d.entities (builtins.attrNames s.bound)) s.descendants;
      crosses = below: p: builtins.all (k: builtins.elem k p.reads) (builtins.attrNames below);
      tuplesAt =
        s: p:
        let
          own = bind s p s.below;
          fan = fanAt s p;
        in
        if admits own p then
          {
            stays = true;
            minted = [ own ];
            tried = [ own ];
          }
        else
          {
            stays = false;
            minted = builtins.filter (t: admits t p) fan;
            tried = [ own ] ++ fan;
          };
      # A GROUP OF SELECTIONS. An occurrence is an instance in one selected scope: the entity selected
      # `at`, the levels crossed `below` the node, and what the functions around it `told`. The occurrences
      # of one instance are walked TOGETHER. `common` is what all of them were told alike; `varying` holds
      # the names on which they differ, so a part that reads none of those has one answer for the group,
      # and one that reads some is walked once per value it reads.
      groupOf =
        s0: ms:
        let
          keyed = builtins.listToAttrs (
            map (m: {
              name = memberKey m;
              value = m;
            }) ms
          );
          full = if builtins.tail ms == [ ] then ms else builtins.attrValues keyed;
          one = builtins.tail full == [ ];
          h = builtins.head full;
          n = builtins.length full;
          alike =
            f:
            builtins.zipAttrsWith (_: vs: builtins.length vs == n && builtins.all (v: v == builtins.head vs) vs) (
              map f full
            );
          told = alike (m: m.told);
          differ = prelude.filterAttrs (_: same: !same);
          common =
            if one then h.told else builtins.intersectAttrs (prelude.filterAttrs (_: same: same) told) h.told;
          of =
            if one then
              [ (h // { told = { }; }) ]
            else
              map (m: m // { told = removeAttrs m.told (builtins.attrNames common); }) full;
          # a name only the node was handed: whether a selected entity's chain declares it
          undeclared =
            k: m:
            m.at != "" && !(chains.${m.at}.sources ? ${k});
          odd = builtins.filter (
            k: builtins.any (m: undeclared k m != undeclared k h) full
          ) (builtins.attrNames s0.sources);
        in
        grow s0 {
          inherit one of;
          varying = if one then { } else differ told // differ (alike (m: m.below)) // set odd;
          base = if one then h.at else "*" + builtins.hashString "sha256" (builtins.toJSON (map memberKey of));
        } common;
      grow =
        s0: g: common:
        let
          self = g // {
            inherit common;
            tag = "${g.base}|${builtins.toJSON common}";
            full = map (m: m // { told = common // m.told; }) g.of;
            first = memberKey (builtins.head self.full);
            scope = meetOf s0 self;
            grown = grow s0 g;
            # the group cut by the value of one varying name, in the order of the least occurrence
            by = builtins.mapAttrs (
              k: _:
              inOrder (
                map (ms: (groupOf s0 ms).scope) (
                  builtins.attrValues (
                    builtins.groupBy (
                      m:
                      builtins.toJSON [
                        (m.below.${k} or null)
                        (m.told.${k} or null)
                        (m.at != "" && s0.sources ? ${k} && !(chains.${m.at}.sources ? ${k}))
                      ]
                    ) self.full
                  )
                )
              )
            ) g.varying;
            singles = map (m: (groupOf s0 [ m ]).scope) self.full;
          };
        in
        self;
      inOrder = builtins.sort (x: y: x.group.first < y.group.first);
      # The scopes a part is resolved in: one for the occurrences that agree on every name it reads.
      splitAt =
        s: p:
        if s.group.one then
          [ s ]
        else
          let
            ks = builtins.filter (k: s.group.varying ? ${k}) p.reads;
            # a fan-out below a selection takes every level already crossed (`fanAt`), so a part that reads
            # no varying level has the same fan-out for the whole group
            cuts = builtins.foldl' (
              ss: k: builtins.concatMap (x: x.group.by.${k} or [ x ]) ss
            ) [ s ] ks;
          in
          if ks == [ ] || builtins.tail ks == [ ] then cuts else inOrder cuts;
      # An occurrence's content is the instance's, one per id; the parts below it are resolved in its scope.
      # What the functions above took lasts, a nearer one over a farther, until a deeper entity is selected.
      mintsAt = s: p: if p.value ? fragments then rivals s (partsAt s p) else mintPart s p;
      # The instances of one aspect in one scope are the definitions of ONE aspect, so a priority on a whole key ranks between
      # them as between definitions that stand together. On `includes` it is settled here, where the lists are read: one that
      # is outranked is not listed, and the id says so. On a class key it is settled where the class is read (`outranked`).
      # What a copy of the aspect wrote over it (`config.aspects.x // { .. }`) stands once, in the first of them.
      rivals =
        s: qs:
        if qs == [ ] then
          [ ]
        else if builtins.tail qs == [ ] then
          mintPart s (builtins.head qs)
        else
          let
            over = builtins.intersectAttrs overKeys (builtins.head qs).value;
            blank = builtins.mapAttrs (k: _: if k == "includes" then [ ] else { }) over;
            minted = map (q: { inherit q; os = mintPart s q; }) (
              if over == { } then
                qs
              else
                [ (builtins.head qs) ] ++ map (q: q // { id = "${q.id}/written-over"; value = q.value // blank; }) (builtins.tail qs)
            );
            strongest = k: least (builtins.concatMap (x: map (o: o.m.ranks k) x.os) minted);
            lists = strongest "includes";
            loses =
              o:
              let
                p = o.m.ranks "includes";
              in
              p != null && p > lists && !(builtins.all isHeld o.m.vertex.entry.includes);
            # the strongest priority on each class key, one record for all of them
            against = prelude.genAttrs classKeysHere strongest;
          in
          builtins.concatMap (
            x:
            map (o: o // { inherit against; }) (
              if builtins.any loses x.os then mintPart s (x.q // { id = "${x.q.id}/unlisted"; unlisted = true; }) else x.os
            )
          ) minted;
      overKeys = prelude.genAttrs ([ "includes" ] ++ classKeysHere) (_: null);
      least = ps: builtins.foldl' (a: p: if a == null || p != null && p < a then p else a) null ps;
      # a class function stands in the list and is content of its class key: no priority on the list drops it
      isHeld = x: builtins.isAttrs x && (x ? lifted || (x.meta or { }) ? holds);
      mintPart =
        s: q:
          let
            ts =
              if q ? t then
                {
                  stays = false;
                  minted = [ q.t ];
                }
              else
                tuplesAt s q;
          in
          map (
            t:
            let
              m = mintOne s q t;
              took = removeAttrs m.tuple (
                builtins.filter (k: byIdentity ? ${m.tuple.${k}}) (builtins.attrNames m.tuple)
              );
              deeper = builtins.any (k: !(s.below ? ${k})) (builtins.attrNames t.below);
              held = s.group.common;
            in
            {
              inherit m took;
              stays = ts.stays;
              group =
                if ts.stays then
                  if builtins.all (k: held.${k} or null == took.${k}) (builtins.attrNames took) then
                    s.group
                  else
                    s.group.grown (held // took)
                else
                  groupOf s.node [
                    {
                      inherit (t) at below;
                      told = (if deeper then { } else s.told) // took;
                    }
                  ];
            }
          ) ts.minted;
      # A name the part requires below the node that only the node was handed, and no entity declares.
      undeclaredAt = s: p: builtins.any (undeclaredOne s) (lonesOf p);
      undeclaredOne =
        s: p:
        let
          at = (bind s p s.below).at;
        in
        at != ""
        && builtins.any (
          ks: builtins.any (k: s.sources ? ${k}) ks && !(builtins.any (k: chains.${at}.sources ? ${k}) ks)
        ) p.needs;
      atNode = s: a: mintsAt s partOf.${a};
      # THE MEET (den-hoag-8g2rn, OQ1 ruled S3c). A vertex read at node n fans its nested parametric
      # targets out at the meet of its tuple and n's: what n binds is bound before any fan-out is tried,
      # so an instance inconsistent with n's coordinates is never minted on n's account. The vertex's
      # value is shared (one id, one application); its nested EDGES are per reading node.
      meetOf =
        s0: g:
        let
          m = builtins.head g.of;
          told = g.common // m.told;
        in
        if m.below == { } then
          s0
          // {
            inherit told;
            group = g;
            node = s0;
          }
        else
          s0
          // {
            inherit (m) below;
            inherit told;
            group = g;
            node = s0;
            # the levels already crossed are the reading node's, never the selection's
            descendants =
              let
                sources = s0.sources // m.below;
              in
              neighbourhood "${rdoor} (a selection of '${m.at}')" { inherit sources; } (innerOf sources);
          };
      # One row per part and scope it was resolved in. An occurrence that may lack a definition stands alone.
      scopesOf = s: v: if v.absent == [ ] then [ s ] else s.group.singles;
      rowsIn =
        s: inner: refused: ps:
        builtins.concatMap (
          p:
          map (x: {
            inherit p inner;
            s = x;
            os = if refused x p then [ ] else mintsAt x p;
          }) (splitAt s p)
        ) ps;
      childRows =
        s: v:
        if v.params == [ ] && v.inners == [ ] then
          [ ]
        else
          builtins.concatMap (
            x:
            rowsIn x false (_: _: false) v.listed
            ++ rowsIn x true (_: _: false) v.inners
          ) (scopesOf s v);
      # A function in a plain aspect's list has what a module writes into it (lib/guard.nix `takesContent`). But a module that reads the plain
      # aspect finds the function there, not what it gives, and its content would be short. Where only a function's body leads there, no reader was
      # served before, and it is refused where a module could read it, never served without that content.
      staticRows =
        s: v:
        if v.statics == [ ] then
          [ ]
        else
          builtins.concatMap (
            x:
            rowsIn x false (y: p: placedGuards ? ${p.aspect} && v.writes && (!(takesContent p.value) || mayReadConfig p.value)) v.listedStatics
          ) (scopesOf s v);
      osOf = builtins.concatMap (r: r.os);
      # rows of several groups of one instance, in the order of their least occurrence
      rowsOf =
        f: ks:
        if ks == [ ] then
          [ ]
        else if builtins.tail ks == [ ] then
          f (builtins.head ks)
        else
          builtins.sort (x: y: x.s.group.first < y.s.group.first) (builtins.concatMap f ks);
      # The canonical record per id: the least reaching identifier (`by`) wins, since `listToAttrs`
      # keeps a name's first occurrence.
      index =
        cands:
        builtins.listToAttrs (
          map (c: {
            name = c.m.id;
            value = c.m.vertex;
          }) (builtins.sort (x: y: x.by < y.by) cands)
        );
      by =
        r:
        map (o: {
          inherit (o) m;
          by = r;
        });
      ids = map (o: o.m.id);
      # The groups of each instance not walked before. Many small ones are walked as one.
      frontierOf =
        s0: seen: os:
        dropEmpty (
          builtins.mapAttrs (
            id: xs:
            if !(seen ? ${id}) && builtins.tail xs == [ ] then
              [ (builtins.head xs).group ]
            else
            let
              was = seen.${id} or [ ];
              tagged = builtins.listToAttrs (
                map (o: {
                  name = o.group.tag;
                  value = o.group;
                }) xs
              );
              new = builtins.attrValues (removeAttrs tagged (map (g: g.tag) was));
              alone = builtins.filter (g: g.one) new;
            in
            if new == [ ] || builtins.tail new == [ ] then
              new
            else if builtins.length alone > 1 || builtins.length new > 4 then
              builtins.filter (g: !(builtins.any (w: w.tag == g.tag) was)) [
                (groupOf s0 (builtins.concatMap (g: g.full) new))
              ]
            else
              new
          ) (builtins.groupBy (o: o.m.id) os)
        );
      dropEmpty = r: removeAttrs r (builtins.filter (id: r.${id} == [ ]) (builtins.attrNames r));
      withGroups = r: f: r // builtins.mapAttrs (id: gs: gs ++ r.${id} or [ ]) f;

      step =
        st:
        let
          nodeNames = builtins.attrNames st.sc;
          guessed =
            k:
            if st.mode != "guess" || readable (osOf k.rows ++ osOf k.static) then
              k
            else
              k
              // {
                rows = [ ];
                static = [ ];
                caught = true;
              };
          perNode' = builtins.mapAttrs (
            n: fr:
            let
              # each (node, group) is in exactly one frontier, so its meet is built once, here
              kids = builtins.mapAttrs (
                id:
                map (g: guessed {
                  inherit g;
                  rows = childRows g.scope st.seen.${id};
                  static = staticRows g.scope st.seen.${id};
                })
              ) fr;
              ks = builtins.attrValues kids;
              cs = builtins.concatMap (builtins.concatMap (k: osOf k.rows)) ks;
              ms = builtins.concatMap (xs: osOf (rowsOf (k: k.static) xs)) ks;
              walks = builtins.filter (rs: rs != [ ]) (builtins.concatMap (map (k: k.static)) ks);
            in
            {
              inherit
                ms
                cs
                kids
                walks
                ;
              frontier = frontierOf st.sc.${n} st.reached.${n} (ms ++ cs);
              caught = st.mode == "guess" && builtins.any (builtins.any (k: k.caught or false)) ks;
            }
          ) st.frontier;
          lost = if st.mode == "all" then builtins.filter (n: !(stands perNode'.${n}.frontier)) nodeNames else [ ];
          perNode = if lost == [ ] then perNode' else perNode' // prelude.genAttrs lost (_: nothing);
          fresh = removeAttrs (index (
            builtins.concatMap (n: by n (perNode.${n}.ms ++ perNode.${n}.cs)) nodeNames
          )) (builtins.attrNames st.seen);
          next = {
            seen = st.seen // fresh;
            fresh = builtins.attrNames fresh;
            frontier = builtins.mapAttrs (_: p: p.frontier) perNode;
            reached = builtins.mapAttrs (n: r: withGroups r perNode.${n}.frontier) st.reached;
            walks = builtins.mapAttrs (n: w: w ++ perNode.${n}.walks) st.walks;
            inherit (st) first sc mode;
            lost = st.lost ++ lost;
            caught = st.caught || builtins.any (n: perNode.${n}.caught) nodeNames;
            edges = builtins.mapAttrs (n: e: e ++ perNode.${n}.ms) st.edges;
            kids = builtins.mapAttrs (n: k: withGroups k perNode.${n}.kids) st.kids;
          };
        in
        if builtins.all (n: next.frontier.${n} == { }) nodeNames then next else step next;

      # `mode`: "all" for the joint walk, where a node whose lists refuse to be read drops out of the rounds and the others go
      # on (`lost`); "guess" for a node by itself while its ways may still change, where such an instance lists nothing yet
      # (`caught`); "node" for a node by itself, where it refuses. `had`: vertices the caller holds already.
      start =
        mode: had: sc:
        let
          nodeNames = builtins.attrNames sc;
          # a node walked again has the members it had
          p0 = builtins.intersectAttrs sc ownParams;
          m' = builtins.mapAttrs (n: builtins.concatMap (atNode sc.${n})) p0;
          f' = builtins.mapAttrs (n: frontierOf sc.${n} { }) m';
          lost = if mode == "all" then builtins.filter (n: !(stands f'.${n})) nodeNames else [ ];
          m0 = m' // prelude.genAttrs lost (_: [ ]);
          seen = index (builtins.concatMap (n: by n m0.${n}) nodeNames) // had;
          f0 = f' // prelude.genAttrs lost (_: { });
        in
        {
          inherit
            seen
            sc
            mode
            lost
            ;
          caught = false;
          fresh = builtins.attrNames seen;
          frontier = f0;
          reached = f0;
          walks = builtins.mapAttrs (n: walked: [
            (map (a: {
              s = sc.${n};
              p = partOf.${a};
            }) walked)
          ]) p0;
          edges = m0;
          first = m0;
          kids = builtins.mapAttrs (_: _: { }) m0;
        };
      # whether what a node goes on to can be read at all, and whether the ids of these occurrences can
      stands = f: (builtins.tryEval (builtins.seq (f == { }) true)).success;
      readable = os: (builtins.tryEval (builtins.all (o: builtins.isString o.m.id) os)).value;
      nothing = {
        ms = [ ];
        cs = [ ];
        kids = { };
        walks = [ ];
        frontier = { };
        caught = false;
      };
      # WHAT A READER HAS OF A PART THAT READS MORE THAN THE READER BINDS. An aspect module at a host may read a function of
      # `user`. Asked when the part is read: over every way the instance was reached here (`ways`),
      # for whom would the relation serve it? For one: it is fired with that one's bindings. For
      # nobody: it is left out. For several: there is no one value, and the reading is refused where it is made (lib/guard.nix
      # `amViewOf`). Nothing of the part's content is asked for it. `ways` null: the node's own way alone, so an id that names
      # no ways has one answer, whoever minted it.
      askAt =
        s: p: own: ways: inner:
        let
          tuple = p.outer // own;
          ps = innerPart {
            id = p.id;
            inherit (p) aspect scope;
            inherit tuple;
          } {
            value = inner;
            pos = [ ];
          };
          served = builtins.concatMap (
            w:
            builtins.concatMap (
              q:
              map (t: {
                inherit (t) sources;
                read = builtins.toJSON (builtins.intersectAttrs (removeAttrs (set q.reads) (builtins.attrNames tuple)) t.sources);
              }) (tuplesAt w q).minted
            ) ps
          ) (if ways == null then s.node.group else groupOf s.node ways).singles;
          one = builtins.head served;
          sources = prelude.filterAttrs (k: src: builtins.all (t: t.sources.${k} or null == src) served) one.sources;
        in
        if ps == [ ] then
          null
        else if served == [ ] then
          # under an open world a name nobody supplies is unknown, not absent, and decides nothing
          if GT.declaredFor cnf == null then null else { nobody = true; sources = { }; context = { }; }
        else if builtins.any (t: t.read != one.read) served then
          null
        else
          {
            inherit sources;
            context = builtins.mapAttrs (k: src: suppliers.${src}.${k}) sources;
          };
      # THE WAYS ARE KNOWN WHEN THE WALK IS DONE, and what an instance lists may hang on them: a module writes `includes` from
      # the value of a part, and who that part is for hangs on the ways to the instance. So a node that reached an instance
      # with parts otherwise than by itself is settled, by itself:
      # - SETTLE. Each instance is held with its ways, each way with those who lead here by it, and with what it leads to. One
      #   whose ways changed is minted again, told its ways now (`hints`), and what it leads to now replaces what it led to
      #   before; whose ways that changes is due. So a round costs what the new answers touch, and a way is gone with the
      #   last one who led by it. Those are taken first that no other due one leads to (`rank`), so an answer is given when
      #   what it hangs on is settled, not once for every guess before that.
      # - CONFIRM. The node is walked once with the ways found (the first walk's at first, for they mostly hold), over the instances minted already. The ways that walk takes must
      #   be the ways it was told: each still there, and none beside them. Then every value and every absence the answers rest
      #   on holds in this very walk, and it is the node's. (Instances that lead only to one another are found here.)
      # - Where the ways come back to any they were before, no walk agrees with its own answers, and the node refuses by name.
      # - ONE ANSWER. That walk may still be one of several that hold. So the ways are narrowed from both sides (`undecided`), and
      #   where the certain ones and the possible ones do not meet, the node refuses.
      # Every other node keeps its walk, and a node that refuses here disturbs none (`settled`).
      wayMap =
        ms:
        builtins.listToAttrs (
          map (m: {
            name = memberKey m;
            value = m;
          }) ms
        );
      # reached by the node itself alone
      byItself = ws: builtins.attrNames ws == [ "|{}" ];
      hinted =
        s: hints:
        let
          self = s // {
            inherit hints;
            node = self;
            group = groupOf self s.group.full;
          };
        in
        self;
      isOpen = v: (builtins.tryEval v.open).value;
      # by the id without them: the ways a walk took to each instance with parts
      waysTaken =
        n: st:
        builtins.listToAttrs (
          builtins.concatMap (
            id:
            let
              v = st.seen.${id};
            in
            if !(if st.caught then isOpen v else v.open) then
              [ ]
            else
              [
                {
                  name = v.base;
                  value = wayMap (builtins.concatMap (g: g.full) st.reached.${n}.${id});
                }
              ]
          ) (builtins.attrNames st.reached.${n})
        );
      byOthers = prelude.filterAttrs (_: ws: !(byItself ws));
      # what occurrences lead to: by the id without ways, the node's own mint and the ways
      leadsTo =
        os:
        builtins.mapAttrs (_: xs: {
          inherit (builtins.head xs) m;
          ws = wayMap (builtins.concatMap (o: o.group.full) xs);
        }) (builtins.groupBy (o: o.m.base) os);
      # What differs between what `from` led to and what it leads to now, one entry per instance and way.
      moves =
        from: old: new:
        let
          only =
            gone: xs: ys:
            builtins.concatMap (
              to:
              prelude.mapAttrsToList (key: way: {
                inherit
                  from
                  to
                  key
                  way
                  gone
                  ;
                inherit (xs.${to}) m;
              }) (if ys ? ${to} then removeAttrs xs.${to}.ws (builtins.attrNames ys.${to}.ws) else xs.${to}.ws)
            ) (builtins.attrNames xs);
        in
        only true old new ++ only false new old;
      # `ways` with one of those: by the way's key, the way and who leads by it
      moved =
        ways:
        {
          key,
          way,
          from,
          gone,
          ...
        }:
        let
          who = ways.${key}.who or { };
          left = removeAttrs who [ from ];
        in
        if !gone then
          ways
          // {
            ${key} = {
              inherit way;
              who = who // {
                ${from} = null;
              };
            };
          }
        else if left == { } then
          removeAttrs ways [ key ]
        else
          ways // { ${key} = { inherit way; who = left; }; };
      waysOf = builtins.mapAttrs (_: w: w.way);
      # `at`: by the id without ways, `{ m; v; ways; next; times; rank; due; }`: the node's own mint, the vertex, the ways, what
      # it leads to, how often it was minted at each set of ways, its place in the order of dependence, and, where its ways
      # changed since it was last looked at, `{ news; }`: the new ones, or null where one is gone. `queue`: by rank, the names
      # that may be due there. `had`: vertices the caller holds. `met`: the states in which an instance was a third time where
      # it had been.
      settle =
        n: had:
        let
          s = sc.${n};
          rankName = r: builtins.toString (1000000000 + r);
          go =
            met: at: queue:
            let
              ranks = builtins.attrNames queue;
              here = builtins.head ranks;
              due = builtins.filter (b: at.${b}.due != null && rankName at.${b}.rank == here) (unique queue.${here});
              done = prelude.genAttrs due (
                b:
                let
                  x = at.${b};
                  inherit (x.due) news;
                  ws = waysOf x.ways;
                  # only one with parts hangs on its ways
                  open = isOpen x.v;
                  s' = if open && !(byItself ws) then hinted s { ${b} = builtins.attrValues ws; } else s;
                  m = if open then mintOne s' x.m.p x.m.t else x.m;
                  v = if open then had.${m.id} or m.vertex else x.v;
                  part = !open && news != null;
                  g = groupOf s' (builtins.attrValues (if part then news else ws));
                  os = osOf (childRows g.scope v ++ staticRows g.scope v);
                  next = leadsTo (if readable os then os else [ ]);
                in
                x
                // {
                  due = null;
                }
                // (
                  if ws == { } then
                    { next = { }; }
                  else
                    {
                      inherit m v;
                      next =
                        if part then
                          x.next // builtins.mapAttrs (to: y: y // { ws = x.next.${to}.ws or { } // y.ws; }) next
                        else
                          next;
                      times = if open then x.times // { ${m.id} = x.times.${m.id} or 0 + 1; } else x.times;
                    }
                )
              );
              changes = builtins.groupBy (c: c.to) (builtins.concatMap (b: moves b at.${b}.next done.${b}.next) due);
              touched = builtins.mapAttrs (
                b: cs:
                let
                  x =
                    done.${b} or at.${b} or (
                      let
                        inherit (builtins.head cs) m;
                      in
                      {
                        inherit m;
                        v = had.${m.id} or m.vertex;
                        ways = { };
                        next = { };
                        times = { };
                        rank = 0;
                        due = null;
                      }
                    );
                  ways = builtins.foldl' moved x.ways cs;
                  fresh = waysOf (removeAttrs ways (builtins.attrNames x.ways));
                  gone = removeAttrs x.ways (builtins.attrNames ways) != { };
                in
                if fresh == { } && !gone then
                  x // { inherit ways; }
                else
                  x
                  // {
                    inherit ways;
                    rank = builtins.foldl' (r: c: if at.${c.from}.rank < r then r else at.${c.from}.rank + 1) x.rank cs;
                    due.news = if gone || x.due != null && x.due.news == null then null else (x.due.news or { }) // fresh;
                  }
              ) changes;
              at' = at // done // touched;
              more = builtins.groupBy (b: rankName touched.${b}.rank) (
                builtins.filter (b: touched.${b}.due != null) (builtins.attrNames touched)
              );
              queue' = removeAttrs queue [ here ] // builtins.mapAttrs (r: bs: (if r == here then [ ] else queue.${r} or [ ]) ++ bs) more;
              again = builtins.any (b: at'.${b}.times.${at'.${b}.m.id} or 0 > 2) due;
              waiting = builtins.filter (b: at'.${b}.due != null) (builtins.attrNames at');
              state = builtins.hashString "sha256" (
                builtins.toJSON [
                  (builtins.mapAttrs (_: x: builtins.attrNames x.ways) at')
                  waiting
                ]
              );
            in
            if ranks == [ ] then
              { inherit at; }
            else if again && met ? ${state} then
              {
                at = at';
                stuck = builtins.filter (b: isOpen at'.${b}.v) due;
              }
            else
              go (if again then met // { ${state} = null; } else met) at' queue';
        in
        go { };
      # The place of each of `at` in the order of dependence, by what it leads to: after all that lead to it. Those that lead
      # to one another in a ring, and what follows them, come last, together.
      ranked =
        at:
        let
          into = builtins.mapAttrs (_: builtins.length) (
            builtins.groupBy (to: to) (builtins.concatMap (x: builtins.attrNames x.next) (builtins.attrValues at))
          );
          go =
            rank: front: left:
            let
              met = builtins.mapAttrs (_: builtins.length) (
                builtins.groupBy (to: to) (builtins.concatMap (b: builtins.attrNames at.${b}.next) front)
              );
              left' = left // builtins.mapAttrs (b: k: left.${b} - k) met;
            in
            if front == [ ] then
              map (b: {
                name = b;
                value = rank;
              }) (builtins.filter (b: left.${b} or 0 > 0) (builtins.attrNames at))
            else
              map (b: {
                name = b;
                value = rank;
              }) front
              ++ go (rank + 1) (builtins.filter (b: left'.${b} == 0) (builtins.attrNames met)) left';
        in
        builtins.listToAttrs (go 0 (builtins.filter (b: !(into ? ${b})) (builtins.attrNames at)) into);
      # THE ANSWER THAT BEGINS AT THE NODE: `{ open; must; same; }`. `open`: the instances for which there is none, by their
      # vertices; `must`: the ways of each; `same`: whether the walk took those. `at` is a walk, `holds` whether each of its
      # instances lists there what it lists by its ways, `had` vertices the caller has. What an instance lists is opaque, so it is asked with sets of ways.
      # Both begin with the ways that come from the node through nothing that has parts: no answer changes those.
      # - POSSIBLE (`may`) grows by all that any answer asked for lists, until nothing comes.
      # - CERTAIN (`must`) grows by what an instance that stands for certain lists in
      #   every answer still allowed: those asked with all its certain ways and none that is not possible. What none of them lists
      #   is possible no longer. Each step allows fewer answers, so it ends.
      # - Where they do not meet, both begin again from the certain ways reached: what was possible only by an answer no longer
      #   allowed, and since then holds itself up, does not come back. Until that adds nothing certain.
      # Where both meet everywhere, every listing is known, and this is the well-founded answer (ADR-0020): any other holds only by
      # ways that bring themselves. Where they do not, there may be two, or none, and the node refuses.
      # Asked are the certain ways, the possible ones, each of these with or without one user's way between them, of four users between
      # them also each two, and, from five on, with or without what one instance with parts brings; where the node's own way is
      # between them, each set with it and without it, for it changes nobody's hearing. That is every set up to four users. A listing
      # that hangs on one exact combination of two or more, of five or more, is not seen: that would be asking for every combination.
      # A part written in a body is reached from that body alone, so what it lists belongs to that body's answer.
      undecided =
        n: had: holds: at:
        let
          s = sc.${n};
          live = prelude.filterAttrs (_: x: x.ways != { }) at;
          keyOf = ws: builtins.toJSON (builtins.attrNames ws);
          same = xs: ys: builtins.attrNames xs == builtins.attrNames ys;
          within = xs: ys: removeAttrs xs (builtins.attrNames ys) == { };
          join = builtins.foldl' (
            a: next: a // builtins.mapAttrs (to: y: if a ? ${to} then y // { ws = a.${to}.ws // y.ws; } else y) next
          ) { };
          meet =
            a: next:
            builtins.mapAttrs (to: y: y // { ws = builtins.intersectAttrs next.${to}.ws y.ws; }) (builtins.intersectAttrs next a);
          # what is listed, with what the parts written there list in their place
          through =
            listed: next:
            let
              inner = builtins.filter (to: next.${to}.m.p ? place) (builtins.attrNames next);
            in
            if inner == [ ] then
              next
            else
              join ([ (removeAttrs next inner) ] ++ map (to: through listed (listed to next.${to})) inner);
          listedAt =
            m0: v0: ws:
            let
              isIt = isOpen v0;
              s' = if isIt && !(byItself ws) then hinted s { ${m0.base} = builtins.attrValues ws; } else s;
              m = if isIt then mintOne s' m0.p m0.t else m0;
              v = if isIt then had.${m.id} or m.vertex else v0;
              g = groupOf s' (builtins.attrValues ws);
              os = osOf (childRows g.scope v ++ staticRows g.scope v);
            in
            leadsTo (if readable os then os else [ ]);
          held =
            known: b: m:
            let
              x = live.${b} or null;
              v = if x == null then had.${m.id} or m.vertex else x.v;
            in
            {
              inherit m v;
              open = isOpen v;
              asked = known.${b}.asked or { };
              may = { };
              must = { };
              lists = { };
              surely = { };
            };
          # `x` with its answers at `sets`; the walk's own is known
          asking =
            b: x: sets:
            x
            // {
              asked =
                builtins.listToAttrs (
                  map (ws: {
                    name = keyOf ws;
                    value = {
                      inherit ws;
                      next =
                        if holds && live ? ${b} && same ws live.${b}.ways then
                          through (to: _: live.${to}.next) live.${b}.next
                        else
                          through (_: y: listedAt y.m (had.${y.m.id} or y.m.vertex) y.ws) (listedAt x.m x.v ws);
                    };
                  }) (builtins.filter (ws: ws != { }) sets)
                )
                // x.asked;
            };
          ends =
            b: x:
            asking b x [
              (waysOf x.may)
              x.must
            ];
          between = x: removeAttrs x.may (builtins.attrNames x.must);
          # what `x` may list and what it lists for certain, by the answers still allowed. Without parts it lists by each way alone.
          heard =
            x:
            let
              allowed = map (q: q.next) (
                if x.open then
                  builtins.filter (q: within x.must q.ws && within q.ws x.may) (builtins.attrValues x.asked)
                else
                  [ x.asked.${keyOf x.may} ]
              );
            in
            if x.may == { } then
              {
                lists = { };
                surely = { };
              }
            else
              {
                lists = join allowed;
                surely =
                  if x.must == { } then
                    { }
                  else if x.open then
                    builtins.foldl' meet (builtins.head allowed) (builtins.tail allowed)
                  else
                    x.asked.${keyOf x.must}.next;
              };
          # the instances with parts, or the node (""), that bring a way, through those without
          broughtBy =
            st: who:
            builtins.filter (b: b == "" || st.${b}.open) (
              map (x: x.key) (
                builtins.genericClosure {
                  startSet = map (key: { inherit key; }) (builtins.attrNames who);
                  operator =
                    x:
                    if x.key == "" || st.${x.key}.open then
                      [ ]
                    else
                      map (key: { inherit key; }) (builtins.concatMap (w: builtins.attrNames w.who) (builtins.attrValues st.${x.key}.may));
                }
              )
            );
          wider =
            st: b:
            let
              x = st.${b};
              all = waysOf x.may;
              free = between x;
              keys = builtins.attrNames free;
              by = builtins.mapAttrs (_: w: broughtBy st w.who) free;
              count = usersOpen x;
              withOwn = sets: sets ++ (if free ? "|{}" then map (q: q // { "|{}" = all."|{}"; }) sets else [ ]);
            in
            asking b x (withOwn (
              builtins.concatMap (key: [
                (x.must // { ${key} = all.${key}; })
                (removeAttrs all [ key ])
              ]) keys
              # of four, by twos as well: with those above that is every set
              ++ (if count != 4 then [ ] else builtins.concatMap (a: map (c: x.must // builtins.intersectAttrs (set [ a c ]) all) keys) keys)
              ++ (
                if count < 5 then
                  [ ]
                else
                  builtins.concatMap (of: [
                    (x.must // builtins.intersectAttrs (prelude.filterAttrs (_: builtins.elem of) by) all)
                    (removeAttrs all (builtins.filter (key: by.${key} == [ of ]) keys))
                  ]) (unique (builtins.concatLists (builtins.attrValues by)))
              )
            ));
          # the instances `changes` touch, with their possible ways as they are then
          touch =
            known: st: changes:
            builtins.mapAttrs (
              b: cs:
              let
                x = st.${b} or (held known b (builtins.head cs).m);
              in
              x // { may = builtins.foldl' moved x.may cs; }
            ) (builtins.groupBy (c: c.to) changes);
          usersOpen = x: builtins.length (builtins.attrNames (removeAttrs (between x) [ "|{}" ]));
          # whether more lies between its certain ways and its possible ones than those two tell
          severalOpen =
            st: b:
            let
              free = builtins.attrNames (between st.${b});
            in
            st.${b}.open && free != [ ] && builtins.tail free != [ ];
          # `early`: only those without parts are asked
          grow =
            early: known: st: due0:
            let
              due = if early then builtins.filter (b: !st.${b}.open) due0 else due0;
              asked = prelude.genAttrs due (b: ends b st.${b});
              wide = prelude.genAttrs (builtins.filter (severalOpen st) (builtins.attrNames st)) (wider st);
              new = if due == [ ] && !early then wide else asked;
              done = builtins.mapAttrs (
                _: x:
                x
                // {
                  lists = join [
                    x.lists
                    (heard x).lists
                  ];
                }
              ) new;
              st' = st // done;
              touched = touch known st' (
                builtins.concatMap (b: moves b st.${b}.lists done.${b}.lists) (builtins.attrNames done)
              );
              due' = builtins.filter (b: !(st' ? ${b}) || !(same st'.${b}.may touched.${b}.may)) (builtins.attrNames touched);
            in
            # a way that was possible already may have got another giver just now
            if due' == [ ] && due == [ ] then st' // touched else grow early known (st' // touched) due';
          narrow =
            from: st: due:
            let
              # With more certain, sets nobody asked for may be the ones that count, where more than four users were open before. So with
              # up to four left, every set between is asked, at once: whoever leaned on less is looked at again (`unheard`).
              asked = prelude.genAttrs due (
                b: ends b (if severalOpen st b && usersOpen st.${b} < 5 then wider st b else st.${b})
              );
              now = builtins.mapAttrs (_: heard) asked;
              done = builtins.mapAttrs (b: x: x // now.${b}) asked;
              # an answer first asked for now that lists what none did before, or not what all did
              unheard = builtins.any (
                b:
                let
                  lacks = xs: ys: builtins.any (to: !(within xs.${to}.ws (ys.${to}.ws or { }))) (builtins.attrNames xs);
                in
                lacks now.${b}.lists st.${b}.lists || lacks st.${b}.surely now.${b}.surely
              ) due;
              st' = st // done;
              fewer = touch { } st' (builtins.concatMap (b: moves b st.${b}.lists now.${b}.lists) due);
              sure = builtins.mapAttrs (_: builtins.foldl' (a: y: a // y.ws) { }) (
                builtins.groupBy (y: y.m.base) (builtins.concatMap (b: builtins.attrValues now.${b}.surely) due)
              );
              touched =
                fewer
                // builtins.mapAttrs (
                  b: ws:
                  let
                    x = fewer.${b} or st'.${b};
                  in
                  x // { must = x.must // ws; }
                ) sure;
              due' = builtins.filter (b: !(same st'.${b}.may touched.${b}.may && same st'.${b}.must touched.${b}.must)) (
                builtins.attrNames touched
              );
            in
            if due == [ ] then
              st
            else if unheard then
              narrowed from st'
            else
              narrow from (st' // touched) due';
          own = prelude.filterAttrs (_: x: x.must != { }) (
            builtins.mapAttrs (_: x: {
              inherit (x) m;
              must = waysOf (prelude.filterAttrs (_: w: w.who ? "") x.ways);
            }) live
          );
          # from the ways `from`, which are certain, knowing the answers of `known`
          narrowed =
            from: known:
            let
              first = builtins.mapAttrs (
                b: x:
                held known b x.m
                // {
                  may = builtins.mapAttrs (_: way: { inherit way; who."" = null; }) x.must;
                  inherit (x) must;
                }
              ) from;
              early = builtins.mapAttrs (_: x: x // { must = waysOf x.may; }) (grow true known first (builtins.attrNames first));
              st = grow false known early (builtins.filter (b: early.${b}.open) (builtins.attrNames early));
            in
            narrow from st (builtins.attrNames st);
          met = x: same x.may x.must;
          founded =
            from: known:
            let
              end = narrowed from known;
              sure = prelude.filterAttrs (_: x: x.must != { }) end;
            in
            if builtins.all met (builtins.attrValues end) || same from sure && builtins.all (b: same from.${b}.must sure.${b}.must) (builtins.attrNames sure) then
              end
            else
              founded sure end;
          end = founded own { };
          loose = builtins.filter (b: !(met end.${b})) (builtins.attrNames end);
          changing = builtins.filter (
            b:
            end.${b}.open
            && builtins.any (to: !(within end.${b}.lists.${to}.ws (end.${b}.surely.${to}.ws or { }))) (
              builtins.attrNames end.${b}.lists
            )
          ) loose;
          # for the message: only one with parts reads anything, so where none of those is loose, the ones that bring what is
          reading = builtins.filter (b: end.${b}.open) loose;
          bringing = builtins.filter (b: b != "") (
            unique (builtins.concatMap (b: builtins.concatMap (w: broughtBy end w.who) (builtins.attrValues end.${b}.may)) loose)
          );
          must = builtins.mapAttrs (_: x: x.must) (prelude.filterAttrs (_: x: x.open && x.must != { }) end);
          took = builtins.mapAttrs (_: x: x.ways) (prelude.filterAttrs (_: x: !(x.m.p ? place) && isOpen x.v) live);
        in
        {
          open = map (b: end.${b}.v) (
            if changing != [ ] then
              changing
            else if reading != [ ] then
              reading
            else if bringing != [ ] then
              bringing
            else
              loose
          );
          inherit must;
          same = same must took && builtins.all (b: same must.${b} took.${b}) (builtins.attrNames took);
        };
      # the walk `st` as `settle` holds it, `wrong` due
      asHeld =
        n: st: wrong:
        let
          here = map (id: {
            inherit id;
            v = st.seen.${id};
            next = leadsTo (builtins.concatMap (k: osOf k.rows ++ osOf k.static) st.kids.${n}.${id});
          }) (builtins.attrNames st.reached.${n});
          leaders = builtins.groupBy (c: c.to) (
            moves "" { } (leadsTo st.first.${n}) ++ builtins.concatMap (x: moves x.v.base { } x.next) here
          );
          changed = set wrong;
          order = ranked at;
          at = builtins.listToAttrs (
            map (x: {
              name = x.v.base;
              value = {
                inherit (builtins.head leaders.${x.v.base}) m;
                inherit (x) v next;
                ways = builtins.foldl' moved { } leaders.${x.v.base};
                times = { };
                rank = order.${x.v.base};
                due = if changed ? ${x.v.base} then { news = null; } else null;
              };
            }) here
          );
        in
        at;
      # whether an instance with parts lists anything there: else no answer leads anywhere, and there is no ring to look for
      listsAny =
        n: st:
        builtins.any (
          id: isOpen st.seen.${id} && builtins.any (k: osOf k.rows != [ ] || osOf k.static != [ ]) st.kids.${n}.${id}
        ) (builtins.attrNames st.reached.${n});
      settleAt =
        n: first:
        let
          walk =
            mode: had: known:
            step (start mode had { ${n} = hinted sc.${n} (builtins.mapAttrs (_: builtins.attrValues) known); });
          refuse =
            vs:
            throw "${rdoor} (node '${n}'): there is no one answer to what an aspect module reads in aspect(s) ${
              names (unique (map (v: "`${prelude.concatStringsSep "." (v.part.value.meta.loc or [ v.aspect ])}`") vs))
            }. The module writes `includes` from the value of an inner function that takes more than the aspect does, and what it lists changes who that function is for here: with the value it lists what takes the value away, or without it what brings it, so there is no answer or more than one. Take that argument in the outer function too (`{ host, user, ... }: ..`): then the value does not hang on what is listed.";
          # the instances whose ways a walk took (`all`) are not those it was told
          refuted =
            known: all:
            builtins.filter (
              b:
              let
                ws = all.${b};
              in
              (if byItself ws then [ ] else builtins.attrNames ws) != builtins.attrNames (known.${b} or { })
            ) (builtins.attrNames all);
          # a walk that holds; what it could not read is refused now
          answer = known: st: if st.caught then walk "node" st.seen known else st;
          # one that holds, told `known` by others than the node: it is the answer where there is no other
          # one that rests on what holds only itself up is walked again, with the ways of that answer
          confirmed =
            tried: known: had: st:
            let
              held = asHeld n st [ ];
              one = undecided n (had // st.seen) true held;
            in
            if !(listsAny n st) || one.open == [ ] && one.same then
              answer known st
            else
              begun tried (had // st.seen) one one.open (map (x: x.v) (builtins.filter (x: isOpen x.v) (builtins.attrValues held)));
          # walked with the ways of the answer `one`, where there is one and no walk refuted it: else the node refuses, for `open` or `vs`
          begun =
            tried: had: one: open: vs:
            let
              known = byOthers one.must;
              key = builtins.toJSON (builtins.mapAttrs (_: builtins.attrNames) known);
            in
            if one.open != [ ] then
              refuse open
            else if tried ? ${key} then
              refuse vs
            else
              pass (tried // { ${key} = null; }) known (walk "guess" had known);
          # `known`: the ways `st` was told. `tried`: those a walk has refuted.
          pass =
            tried: known: st:
            let
              all = waysTaken n st;
              taken = byOthers all;
              wrong = refuted known all;
              # most often nothing an instance lists hangs on the ways, and those of the first walk hold
              quick = walk "guess" (builtins.mapAttrs (id: _: st.seen.${id}) st.reached.${n}) taken;
              at = asHeld n st wrong;
              r = settle n st.seen at (builtins.groupBy (b: toString (1000000000 + at.${b}.rank)) wrong);
              live = builtins.filter (x: x.ways != { }) (builtins.attrValues r.at);
              known' = byOthers (
                builtins.listToAttrs (
                  map (x: {
                    name = x.v.base;
                    value = waysOf x.ways;
                  }) (builtins.filter (x: isOpen x.v) live)
                )
              );
              seen = builtins.listToAttrs (
                map (x: {
                  name = x.m.id;
                  value = x.v;
                }) live
              );
              key = builtins.toJSON (builtins.mapAttrs (_: builtins.attrNames) known');
            in
            if wrong == [ ] then
              if known == { } then answer known st else confirmed tried known { } st
            else if tried == { } && refuted taken (waysTaken n quick) == [ ] then
              confirmed tried taken st.seen quick
            else if r ? stuck then
              let
                vs = map (b: r.at.${b}.v) r.stuck;
              in
              begun tried st.seen (undecided n st.seen false at) vs vs
            else if tried ? ${key} then
              let
                vs = map (b: at.${b}.v) wrong;
              in
              begun tried st.seen (undecided n st.seen false at) vs vs
            else
              pass (tried // { ${key} = null; }) known' (walk "guess" seen known');
        in
        pass { } { } (if builtins.elem n first.lost then walk "guess" { } { } else first);
      # The joint walk, with the nodes in it that have to be settled in their places. One that refuses keeps its refusal, and
      # whoever reads the node meets it. The instances it met on the way stay in `seen`, named in `refused`.
      settled =
        f:
        let
          lost = set f.lost;
          open = builtins.filter (n: lost ? ${n} || byOthers (waysTaken n f) != { }) nodeNames;
          own = prelude.genAttrs open (n: settleAt n f);
          refusing = builtins.filter (n: !(builtins.tryEval (builtins.seq own.${n} true)).success) open;
          answered = removeAttrs own refusing;
          both = k: f.${k} // builtins.mapAttrs (n: st: st.${k}.${n}) own;
          idsAt =
            st: n:
            map (name: {
              inherit name;
              value = st.seen.${name};
            }) (builtins.attrNames st.reached.${n});
          # the instances of every node that answers
          stood = builtins.listToAttrs (
            builtins.concatMap (n: idsAt answered.${n} n) (builtins.attrNames answered)
            ++ builtins.concatMap (idsAt f) (builtins.attrNames (removeAttrs f.reached open))
          );
        in
        if open == [ ] then
          f // { refused = { }; }
        else
          f
          // {
            refused = prelude.genAttrs refusing (
              n: builtins.filter (id: !(stood ? ${id})) (builtins.attrNames f.reached.${n})
            );
            seen = if refusing == [ ] then stood else builtins.listToAttrs (builtins.concatMap (idsAt f) refusing) // stood;
            sc = f.sc // builtins.mapAttrs (n: st: st.sc.${n}) own;
            reached = both "reached";
            walks = both "walks";
            edges = both "edges";
            first = both "first";
            kids = both "kids";
          };
      final =
        let
          f = settled (step (start "all" { } sc));
          own = set (builtins.attrValues aspectIdOf);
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
          throw "${rdoor}: aspect `${aspectIdOf.${m.aspect} or m.aspect}` was handed, for formal(s) ${names (map (k: "`${k}`") ks)}, the identity of a node of this relation's own graph, which supplies no argument; hand the identity of the entity or argument binding that supplied it. An instance's reaching node is an edge, never a formal's source.";
      # Each id at its first occurrence, in minting order: `listToAttrs` keeps a name's first index, as
      # in `index`. One `mintsAt` call mints a (tuple, aspect) list, its siblings in identifier order.
      firstOf =
        xs:
        if xs == [ ] || builtins.tail xs == [ ] then
          xs
        else
          map (x: x.key) (
            builtins.genericClosure {
              startSet = map (key: { inherit key; }) xs;
              operator = _: [ ];
            }
          );
      groupIds = ms: builtins.mapAttrs (_: xs: firstOf (ids xs)) (builtins.groupBy (o: o.m.aspect) ms);
      # A part that one walk serves and another finds nobody for has no edge, so it refuses: the edges are
      # one list per node and would hide who is missing. Where the node's own lists reach it, they decide.
      reaches = builtins.mapAttrs (
        n: ms:
        let
          ws = final.walks.${n};
          own = set (map (r: r.p.aspect) (builtins.head ws));
          missed = builtins.concatMap (
            rs:
            map (r: r.p.aspect) (
              builtins.filter (
                r:
                !(own ? ${r.p.aspect})
                && r.os == [ ]
                && (undeclaredAt r.s r.p || placedGuards ? ${r.p.aspect} && !(declines r.s r.p))
              ) rs
            )
          ) (builtins.tail ws);
        in
        removeAttrs (groupIds ms) missed
      ) final.edges;
      # per reading node: the nested edges of every vertex it reaches, built at the meet
      # An instance with several occurrences there has the edges of each, in the order of their entities.
      nestedRows = builtins.mapAttrs (_: builtins.mapAttrs (_: rowsOf (k: k.rows))) final.kids;
      nestedAt = builtins.mapAttrs (
        n:
        builtins.mapAttrs (
          id: ks:
          let
            rows = nestedRows.${n}.${id};
            edges = groupIds (osOf rows);
            # A part written inside the body that one occurrence serves and another finds nobody for has no
            # edge, so its site refuses: an instance's site is one, and it would hide who is missing.
            unserved = builtins.filter (
              r: r.os == [ ] && (if r.inner then !(declines r.s r.p) else undeclaredAt r.s r.p)
            ) rows;
          in
          if rows == [ ] then
            { }
          else if builtins.tail ks == [ ] && (builtins.head ks).g.one then
            edges
          else
            removeAttrs edges (map (r: r.p.aspect) unserved)
        )
      ) final.kids;
      # ── THE RECORDS ──
      # An instance's id says WHAT is delivered. An EDGE hangs on a RECORD, one binding situation of an instance at a
      # node. A record's id is its instance's id, extended (`given`) by the selected entities and told values that
      # something below it read, where they differ from what the reading node gives anyway and the instance's own
      # arguments do not say them. So one record id has one list of edges at a node, whichever path reached it.
      contributed =
        v: r:
        let
          inherit (r) s p;
          outer = p.outer or { };
          # each of several definitions is resolved in its own scope (`partsAt`), so each is judged in its own
          defs =
            if s.told != { } && s.below != { } && p.value ? fragments && builtins.length p.value.fragments > 1 then
              builtins.genList (i: cutTo p [ i ]) (builtins.length p.value.fragments)
            else
              [ p ];
          at = if s.below == { } then "" else prelude.last (pathOf s.below);
          toldTo =
            q:
            let
              own = builtins.filter (k: s.below ? ${k}) (q.seek or q.reads);
              x = if own == [ ] then null else prelude.last (pathOf (builtins.intersectAttrs (set own) s.below));
              anyway = if x == null then s.sources else chains.${x}.sources;
            in
            builtins.filter (k: s.told ? ${k} && !(outer ? ${k}) && anyway.${k} or null != s.told.${k}) q.reads;
          whole = v.absent != [ ];
          selected = builtins.filter (k: s.below ? ${k}) p.reads;
          told = builtins.concatMap toldTo defs;
          undeclared =
            if r.os != [ ] || at == "" then
              [ ]
            else
              builtins.filter (k: s.sources ? ${k} && !(chains.${at}.sources ? ${k})) (builtins.concatLists p.needs);
        in
        if s.below == { } && s.told == { } then
          noGives
        else if whole then
          {
            below = builtins.attrNames s.below;
            told = builtins.attrNames s.told;
            inherit undeclared;
          }
        else if selected == [ ] && told == [ ] && undeclared == [ ] then
          noGives
        else
          {
            below = selected;
            inherit told undeclared;
          };
      # names only: an occurrence itself holds the values
      kinds = [
        "below"
        "told"
        "undeclared"
      ];
      noGives = {
        below = [ ];
        told = [ ];
        undeclared = [ ];
      };
      records = builtins.mapAttrs (
        n: ks:
        let
          # an instance that holds nothing has one record, its own, without edges
          holds = id: builtins.any (k: k.rows != [ ] || k.static != [ ]) ks.${id};
          bare = builtins.listToAttrs (
            map (name: {
              inherit name;
              value = { };
            }) (builtins.filter (id: !(holds id)) (builtins.attrNames ks))
          );
          kidsAt = builtins.mapAttrs (
            id:
            map (
              k:
              let
                v = final.seen.${id};
                rows = prelude.imap0 (pos: r: r // { inherit pos; gives = contributed v r; }) (
                  k.rows ++ (if k.static == [ ] then [ ] else map (r: r // { through = true; }) k.static)
                );
                # the rows by the group they were resolved for, and for each occurrence the smaller groups it is in
                byGroup = builtins.groupBy (r: r.s.group.tag) rows;
                everyone = byGroup.${k.g.tag} or [ ];
                groupsOf = builtins.groupBy (x: x.key) (
                  builtins.concatMap (
                    tag:
                    map (m: {
                      key = memberKey m;
                      inherit tag;
                    }) (builtins.head byGroup.${tag}).s.group.full
                  ) (builtins.attrNames (removeAttrs byGroup [ k.g.tag ]))
                );
              in
              {
                inherit (k) g;
                inherit rows;
                # what the rows give, less what the instance's own arguments say
                names = unique (
                  builtins.concatMap (
                  r:
                  if r.gives == noGives then
                    [ ]
                  else
                    builtins.filter (k: v.tuple.${k} or null != r.s.below.${k}) r.gives.below
                    ++ builtins.filter (k: v.tuple.${k} or null != r.s.told.${k}) r.gives.told
                    ++ r.gives.undeclared
                ) rows
                );
                # the instances below that hold something, each once, however many rows lead there
                next = unique (map (o: o.m.id) (builtins.concatMap busy rows));
                of =
                  if k.g.one then
                    _: rows
                  else
                    m:
                    let
                      parts = map (x: byGroup.${x.tag}) (groupsOf.${memberKey m} or [ ]);
                    in
                    if parts == [ ] then
                      everyone
                    else if everyone == [ ] && builtins.tail parts == [ ] then
                      builtins.head parts
                    else
                      builtins.sort (a: b: a.pos < b.pos) (everyone ++ builtins.concatLists parts);
              }
            )
          ) (removeAttrs ks (builtins.attrNames bare));
          busy = r: builtins.filter (o: kidsAt ? ${o.m.id}) r.os;
          calm = builtins.all (builtins.all (k: k.names == [ ])) (builtins.attrValues kidsAt);
          # WHAT A RECORD NAMES. A name read somewhere counts for every occurrence above that read, up to where a part
          # took the name itself. So names are carried UPWARDS once, from the reads to the occurrences, never looked for
          # again from each occurrence: linear in the links, whatever the depth, and cycles end by themselves.
          above = builtins.groupBy (e: e.of) (
            builtins.concatMap (id: map (of: { inherit id of; }) (builtins.concatMap (k: k.next) kidsAt.${id})) (
              builtins.attrNames kidsAt
            )
          );
          reads =
            if calm then
              { }
            else
              builtins.mapAttrs (_: map (x: x.name)) (
                builtins.groupBy (x: x.id) (
                  builtins.genericClosure {
                    startSet = builtins.concatMap (
                      id:
                      map (name: {
                        key = "${id}|${name}";
                        inherit id name;
                      }) (builtins.concatMap (k: k.names) kidsAt.${id})
                    ) (builtins.attrNames kidsAt);
                    operator =
                      x:
                      map (e: {
                        key = "${e.id}|${x.name}";
                        inherit (e) id;
                        inherit (x) name;
                      }) (above.${x.id} or [ ]);
                  }
                )
              );
          kidOf =
            id: m:
            let
              xs = kidsAt.${id};
            in
            if builtins.tail xs == [ ] then builtins.head xs else kidIndex.${id}.${memberKey m};
          kidIndex = builtins.mapAttrs (
            _: xs:
            builtins.listToAttrs (
              builtins.concatMap (
                k:
                map (m: {
                  name = memberKey m;
                  value = k;
                }) k.g.full
              ) xs
            )
          ) kidsAt;
          # the member of the child's group that `m` becomes
          below = m: o: if o.stays then m // { told = m.told // o.took; } else builtins.head o.group.full;
          # A SEAT: the occurrences of one instance that agree on every name read at or below it.
          seatOf =
            id: m:
            id
            + builtins.toJSON (
              map (k: [
                (m.below.${k} or null)
                (m.told.${k} or null)
                (m.at != "" && !(chains.${m.at}.sources ? ${k}))
              ]) reads.${id}
            );
          # the occurrences right below one, each with its seat where it has one
          nextOf =
            m: of:
            builtins.concatMap (
              r:
              map (
                o:
                let
                  into = below m o;
                in
                {
                  inherit o into;
                  through = r.through or false;
                  to = if reads ? ${o.m.id} then seatOf o.m.id into else null;
                }
              ) r.os
            ) (of m);
          seats = builtins.concatMap (
            id:
            builtins.attrValues (
              builtins.mapAttrs (
                seat: ms:
                let
                  m = builtins.head ms;
                in
                {
                  inherit id seat m;
                  least = builtins.foldl' (a: b: if b < a then b else a) (memberKey m) (map memberKey (builtins.tail ms));
                  rows = (kidOf id m).of m;
                  next = nextOf m (kidOf id m).of;
                }
              ) (builtins.groupBy (seatOf id) (builtins.concatMap (k: k.g.full) kidsAt.${id}))
            )
          ) (builtins.attrNames reads);
          links = builtins.groupBy (l: l.to) (
            builtins.concatMap (
              s:
              builtins.concatMap (
                x:
                if x.to == null then
                  [ ]
                else
                  [
                    {
                      inherit (x) to;
                      from = s.seat;
                      # taken by the part itself, or replaced by a deeper selection
                      ends = k: x.o.took ? ${k} || !x.o.stays && (x.into.below ? ${k} || s.m.told ? ${k});
                    }
                  ]
              ) s.next
            ) seats
          );
          counted = builtins.groupBy (x: x.seat) (
            builtins.genericClosure {
              startSet = builtins.concatMap (
                s:
                builtins.concatMap (
                  r:
                  if r.gives == noGives then
                    [ ]
                  else
                    builtins.concatMap (
                      kind:
                      map (name: {
                        key = "${kind} ${name} ${s.seat}";
                        inherit kind name;
                        inherit (s) seat;
                      }) r.gives.${kind}
                    ) kinds
                ) s.rows
              ) seats;
              operator =
                x:
                builtins.concatMap (
                  l:
                  if x.kind != "undeclared" && l.ends x.name then
                    [ ]
                  else
                    [
                      {
                        key = "${x.kind} ${x.name} ${l.from}";
                        inherit (x) kind name;
                        seat = l.from;
                      }
                    ]
                ) (links.${x.seat} or [ ]);
            }
          );
          split = builtins.mapAttrs (_: map (s: s // { given = givenOf s; })) (builtins.groupBy (s: s.id) seats);
          givenOf =
            s:
            let
              inherit (final.seen.${s.id}) tuple;
              names = kind: map (x: x.name) (builtins.filter (x: x.kind == kind) (counted.${s.seat} or [ ]));
              # what the instance's own arguments already say is not named again
              pick =
                f: ks:
                if ks == [ ] then
                  { }
                else
                  builtins.intersectAttrs (set (builtins.filter (k: f ? ${k} && tuple.${k} or null != f.${k}) ks)) f;
              selected = pick s.m.below (names "below");
              told = pick s.m.told (names "told");
              undeclared = names "undeclared";
            in
            (if selected == { } then { } else { inherit selected; })
            // (if told == { } then { } else { inherit told; })
            // (if undeclared == [ ] then { } else { undeclared = prelude.genAttrs undeclared (_: true); });
          # A RECORD'S ID. Alone, the record of an instance goes by the instance's id. Where the instance has several,
          # each has an id of its own, so the instance's id never shows one record's edges as if they were all: the
          # instance's id, extended by the digest of what differs. Equal values share one digest at a node. It is no
          # identity to supply a formal, and it is valid within one relation.
          several = builtins.mapAttrs (_: ss: builtins.any (s: s.given != (builtins.head ss).given) ss) split;
          digests = builtins.mapAttrs (_: ss: "/record/${hashIdentity "aspect-record" [ "given" ] (_: (builtins.head ss).given)}") (
            builtins.groupBy (s: builtins.toJSON s.given) (builtins.concatLists (builtins.attrValues split))
          );
          named = builtins.listToAttrs (
            builtins.concatMap (
              id:
              map (s: {
                name = s.seat;
                value = s // {
                  rid = if s.given == { } && !several.${id} then id else id + digests.${builtins.toJSON s.given};
                };
              }) split.${id}
            ) (builtins.attrNames split)
          );
          ridOf = id: m: if reads ? ${id} then named.${seatOf id m}.rid else id;
          ridTo = x: if x.to == null then x.o.m.id else named.${x.to}.rid;
          lists =
            next:
            builtins.mapAttrs (
              _: xs: if builtins.tail xs == [ ] then [ (ridTo (builtins.head xs)) ] else firstOf (map ridTo xs)
            ) (builtins.groupBy (x: x.o.m.aspect) next);
          recs = builtins.mapAttrs (
            id: kids:
            if !(reads ? ${id}) then
              let
                k = builtins.head kids;
                m = builtins.head k.g.full;
              in
              [
                {
                  inherit id m;
                  rows = k.of m;
                  next = nextOf m k.of;
                  given = { };
                  rid = id;
                }
              ]
            else
              # in the order of their least occurrence
              map (x: x.c) (
                builtins.sort (a: b: a.at < b.at) (
                  map (cs: {
                    c = builtins.head cs;
                    at = builtins.foldl' (a: c: if c.least < a then c.least else a) (builtins.head cs).least (builtins.tail cs);
                  }) (builtins.attrValues (builtins.groupBy (c: c.rid) (map (s: named.${s.seat}) split.${id})))
                )
              )
          ) kidsAt;
          all = builtins.concatLists (builtins.attrValues recs);
          own = builtins.listToAttrs (
            map (c: {
              name = c.rid;
              value = c;
            }) all
          );
          per = f: bareValue: builtins.mapAttrs (_: _: bareValue) bare // builtins.mapAttrs (_: f) own;
        in
        {
          at = builtins.mapAttrs (id: _: [ id ]) bare // builtins.mapAttrs (_: map (c: c.rid)) recs;
          edges = per (c: lists (builtins.filter (x: !x.through) c.next)) { };
          declined = per (
            c:
            unique (
              map (r: r.p.aspect) (
                builtins.filter (r: r.os == [ ] && !(r ? through) && (if r.inner then declines r.s r.p else falseRow r)) c.rows
              )
            )
          ) [ ];
          # A PLAIN PART takes no arguments and has no record. It stands at places: the reading node itself (`record`
          # null) or a record whose body leads to it. What it holds is listed per place.
          placed =
            let
              here = plainFrom (builtins.filter (m: !(mintable nodeData.${m})) sc.${n}.members);
              params = builtins.mapAttrs (a: _: set (paramsFrom [ a ])) nodeData;
              places =
                map (a: {
                  inherit a;
                  record = null;
                  edges = builtins.mapAttrs (_: os: firstOf (map (o: ridOf o.m.id (builtins.head o.group.full)) os)) (
                    builtins.intersectAttrs params.${a} (builtins.groupBy (o: o.m.aspect) final.first.${n})
                  );
                }) here
                ++ builtins.concatMap (
                  c:
                  let
                    ps = final.seen.${c.id}.plains;
                    through = lists (builtins.filter (x: x.through) c.next);
                  in
                  map (a: {
                    inherit a;
                    record = c.rid;
                    edges = builtins.intersectAttrs params.${a} through;
                  }) ps
                ) all
                ++ builtins.concatMap (
                  id:
                  map (a: {
                    inherit a;
                    record = id;
                    edges = { };
                  }) final.seen.${id}.plains
                ) (builtins.attrNames bare);
            in
            builtins.mapAttrs (_: map (x: { inherit (x) record edges; })) (builtins.groupBy (x: x.a) places);
          # the records whose id is not their instance's
          entries = builtins.mapAttrs (_: c: { inherit (c) id given; }) (
            if calm then { } else prelude.filterAttrs (rid: c: rid != c.id) own
          );
        }
      ) final.kids;
      # What a selected entity sets and a part it reached did not get, per receiver: a part left out, or one
      # served with its default (`defaulted`). A list to read, never a refusal.
      unread = builtins.mapAttrs (
        _: ks:
        unique' (
          builtins.concatMap (
            r:
            builtins.concatMap (
              m:
              if m.at == "" then
                [ ]
              else
                map (k: {
                  part = r.p.aspect;
                  name = k;
                  entity = prelude.findFirst (y: ownOf y ? ${k}) null chains.${m.at}.up;
                  defaulted = r.os != [ ];
                }) (
                  builtins.filter (
                    k: !((bind r.s r.p r.s.below).sources ? ${k}) && chains.${m.at}.sources ? ${k}
                  ) (unique r.p.reads)
                )
            ) r.s.group.full
          ) (builtins.concatMap (k: k.rows ++ k.static) (builtins.concatLists (builtins.attrValues ks)))
        )
      ) final.kids;
      unique' =
        xs:
        builtins.attrValues (
          builtins.listToAttrs (
            map (x: {
              name = builtins.toJSON x;
              value = x;
            }) xs
          )
        );
      # A part written inside a body, or inside a plain aspect a body reaches, is declined, as one included by
      # name is, where its condition is false with every requirement met, and where it requires an entity of
      # a kind that nobody has at any tuple it was tried at. A value nobody set there refuses.
      declines = s: p: builtins.all (declinesOne s) (lonesOf p);
      declinesOne =
        s: p:
        let
          inherit (tuplesAt s p) tried;
          nobody = k: isKind ? ${k} && builtins.all (t: !(t.context ? ${k})) tried;
        in
        termGuard p.value
        && builtins.all (t: GT.decide cnf t.context p.value == false) tried
        && (
          builtins.any (builtins.all nobody) p.needs
          || builtins.any (t: builtins.all (builtins.any (k: t.context ? ${k})) p.needs) tried
        );
      # the node kinds a framework declares; in the open world, the keys the containment's entities bind
      isKind = set (
        let
          ks = nodeKindsOf cnf;
        in
        if ks == null then map (x: entities.${x}.key) (builtins.attrNames entities) else ks
      );
      # decided over the stored meet, never a rebuilt one
      declinedNestedAt = builtins.mapAttrs (
        n:
        builtins.mapAttrs (
          id: e:
          let
            v = final.seen.${id};
            at = builtins.groupBy (r: r.p.aspect) nestedRows.${n}.${id};
            out = p: !(e ? ${p.aspect}) && builtins.all (r: declines r.s p) (at.${p.aspect} or [ ]);
          in
          if v.walked == [ ] && v.inners == [ ] then
            [ ]
          else
            builtins.filter (a: !(e ? ${a}) && builtins.all falseRow at.${a}) v.walked
            ++ map (p: p.aspect) (builtins.filter out v.inners)
        )
      ) nestedAt;
      # A walked first-order guard with no edge whose condition was decided FALSE at every tuple it was
      # tried at (lib/guard-term.nix `decide`); a refused condition is in neither set (THE DECISION).
      falseAt = v: t: termGuard v && GT.decide cnf t.context v == false;
      falseRow =
        r: builtins.all (p: builtins.all (falseAt p.value) (tuplesAt r.s p).tried && !(undeclaredOne r.s p)) (lonesOf r.p);
      # At node scope: every walk that met the aspect decided it FALSE. A part written inside a plain aspect
      # that only a function's body reaches is listed where `declines` lists one written in the body itself.
      declinedAt =
        edges: walks:
        let
          rows = builtins.concatLists walks;
          own = set (map (r: r.p.aspect) (builtins.head walks));
          kept = builtins.filter (
            r:
            let
              a = r.p.aspect;
            in
            edges ? ${a}
            || !(falseRow r)
            || placedGuards ? ${a} && !(own ? ${a}) && !(declines r.s r.p)
          ) rows;
        in
        builtins.attrNames (removeAttrs (set (map (r: r.p.aspect) rows)) (map (r: r.p.aspect) kept));
      # every entity's record, identity, coordinate and descendant tuple is checked at every call,
      # reached or not, so a malformed record, an aliased identity, a repeated entity key or an
      # unsupplied coordinate refuses whichever nodes are read
      containmentChecked = builtins.seq byIdentity (
        builtins.foldl' (_: x: builtins.seq chains.${x}.sources (builtins.seq dTuple.${x} null)) null (
          builtins.attrNames chains
        )
      );
    in
    builtins.seq containmentChecked {
      vertices = builtins.mapAttrs (_: m: {
        inherit (m)
          formals
          entry
          scope
          ;
      }) final.seen;
      instantiates = builtins.mapAttrs (_: m: [ m.aspect ]) final.seen;
      inherit reaches containment;
      # Per handed scope and class key, the instances whose content a priority drops there: another definition of the same
      # aspect defines the class under a stronger one, wherever the instance is reached. Asked only where the class is read.
      outranked =
        if builtins.catAttrs "several" (builtins.attrValues final.seen) == [ ] then
          { }
        else
          builtins.mapAttrs (
            n: ks:
            let
              os = final.first.${n} ++ builtins.concatMap (k: osOf (k.rows ++ k.static)) (builtins.concatLists (builtins.attrValues ks));
              contested = builtins.filter (o: o ? against) os;
            in
            if contested == [ ] then
              { }
            else
              prelude.genAttrs classKeysHere (
                c:
                let
                  loses =
                    o:
                    let
                      p = o.m.ranks c;
                    in
                    o ? against && p != null && p > o.against.${c};
                  lost = builtins.filter loses contested;
                in
                if lost == [ ] then
                  { }
                else
                  removeAttrs (set (map (o: o.m.id) lost)) (map (o: o.m.id) (builtins.filter (o: !(loses o)) os))
              )
          ) final.kids;
      # the nodes whose own lists refuse to be read, each with the instances no other node holds: what is asked of such a node
      # refuses with its message, and a reader of the whole relation can leave both out by name
      inherit (final) refused;
      # TWO VIEWS OF ONE WALK. `arrives` says what a node receives below a content, whoever led there: delivery reads it.
      # The records say in which binding situation each content stands and which edges it has there: readers ask them. Both
      # are read off the same rows (`final.kids`), so what the composition leaves out before the walk is in neither. Both
      # are observations of a finished relation, never inputs: a part is left out in the declarations, not here.
      arrives = nestedAt;
      recordsAt = builtins.mapAttrs (_: r: r.at) records;
      nestedAt = builtins.mapAttrs (_: r: r.edges) records;
      placedAt = builtins.mapAttrs (_: r: r.placed) records;
      recordOf = builtins.mapAttrs (_: r: r.entries) records;
      # Per handed scope, what a function placed there could be handed: the scope's own coordinates first, then each
      # descendant's with the levels crossed below what the scope binds (`crosses`). `fire` gives a function's result
      # there, for a reader that must know whether it says anything; `formals` are those of the instance it stands in.
      supplies = builtins.mapAttrs (
        _: s:
        map (t: {
          keys = t.sources;
          levels = builtins.filter (k: !(s.bound ? ${k})) (builtins.attrNames (t.entities or { }));
          fire =
            formals: g:
            (applyGuardScopedCore {
              context = t.context // builtins.mapAttrs (k: src: suppliers.${src}.${k}) formals;
              sources = t.sources // formals;
              scope = { };
            } g).value;
        }) ([ s ] ++ s.descendants)
      ) sc;
      # THE INNERMOST VIEW (den-hoag-esbvg §2.3–2.4): per handed scope, the identifiers of its innermost
      # entities, in identifier order. A named derived view over `innerOf`, so it agrees with the
      # neighbourhood's `inner` by construction (ADR-0012, "where the result lives").
      innermost = builtins.mapAttrs (
        _: s: builtins.sort builtins.lessThan (map (k: byIdentity.${s.sources.${k}}) s.inner)
      ) sc;
      declined = {
        reaches = builtins.mapAttrs (n: declinedAt reaches.${n}) final.walks;
        arrives = declinedNestedAt;
        nestedAt = builtins.mapAttrs (_: r: r.declined) records;
        inherit unread;
      };
    };
in
{
  instanceOf = cnfDoor prelude "gen-aspects.instanceOf" (
    cnf:
    let
      mintAt = mint cnf;
    in
    instanceOptions (o: instanceRecord (r: value: removeAttrs (mintAt { } { } null r.sources null (o.scope or { }) r.aspect r.context r.sources value) [ "writes" "open" "base" "own" "ranks" ]))
  );

  # THE INSTANCE RELATION (den-hoag-0cmbt spec §2.6, owner-ruled C1; den-hoag-8g2rn): `instancesFor cnf
  # aspects { suppliers; containment; } scopes`,
  #   suppliers   = { <source identity> = { <key> = <value>; … }; … }
  #   scopes      = { <node> = { members; sources; }; }
  #   containment = { <identifier> = { parent; key; identity; marked; bindings; }; }
  #   ⇒ { vertices.<iid> = { formals; entry; scope; };          one content cell per instance id
  #       instantiates.<iid> = [ <aspect> ];               instance → declaration, exactly one
  #       reaches.<node>.<aspect> = [ <iid> … ];           scope → instance edges
  #       nestedAt.<node>.<iid>.<aspect> = [ <iid> … ];    reaching edges FROM vertices, per reading node
  #       declined = { reaches.<node> = [ <aspect> … ];    the walked guards decided FALSE, per
  #                    nestedAt.<node>.<iid> = [ … ]; };   handed scope and per (node, vertex), ascending
  #       containment = <the handed one-step record>;     carried unchanged, checked
  #       innermost.<node> = [ <identifier> … ]; }         per handed scope, identifier order
  # the materialised view (ADR-0012 clause 2) gen-delivery's `project` reads. Instances are nodes: the
  # reaching node is an edge, never a field of a vertex (ADR-0010 §4(a)). `<aspect>` is the facts id of
  # the parametric node. `instantiates` is an adjacency map (`id → [ids]`, the adjacency shape
  # gen-graph's classical doors read); `reaches` and `nestedAt` are grouped by `<aspect>` (`id → aspect
  # → [ids]`), their ids in minting order, each at its first occurrence. Never by id: ADR-0016 r5 lets
  # nothing durable depend on an `id_hash`, and an instance id moves when its aspect is renamed. A
  # vertex is shared by every node reaching it (one id, one application); its nested EDGES are per
  # reading node, because a nested include fans out at the meet of the vertex and the node (S3c).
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
  # descendants, as a new binding id (owner-ruled 2026-10-05, gen-scope `argumentBinding` R10); an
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
  # scope's and each descendant tried at node scope (the static targets of vertices included, htfv3
  # Open 4), the meet and each descendant tried there when nested. The third outcome is the evaluator's REFUSAL R (quf7g OQ1, design
  # Section 2): under the open world `has` over a coordinate the scope lacks is refused by name, and
  # `GT.decide` carries that refusal as `null`, which is neither TRUE nor FALSE, so the guard is in
  # neither set and the consumer refuses the reach. Under a declared coordinate set the same absence
  # is FALSE (Clark completion), and `eq` over an absent coordinate does not fire, FALSE in both
  # worlds. A carrier is declined where each of its definitions is. A guard never walked at a scope is
  # in neither set too. `declined` selects only between "no edge" and "refuse" for an empty reach:
  # a declined reach is no edge (ADR-0019), so a reader never folds, counts or orders over it. Each
  # entry reads only its own scope's or vertex's tuples, so the restriction property below holds.
  #
  # FAN-OUT (design §3; ruling 7, T1). `admits` decides whether a tuple can mint at all: a
  # first-order guard where its condition holds at the tuple's context (`GT.holds`), and so each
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
  # parametric targets are minted, per node reaching the vertex, at THE MEET of the vertex's tuple and
  # the node's (den-hoag-8g2rn S3c, den v1's binding order): what the node binds is bound before any
  # fan-out is tried, so an instance inconsistent with the node is never minted on its account, and the
  # levels already crossed are the node's, never the vertex's. The meet is built once per (node,
  # vertex), in the pass that reaches the pair, and the decision reads that stored meet. Its STATIC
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
  # WHAT IS MINTED WHERE. A first-order guard is minted where its condition holds at the tuple's
  # context (`GT.holds`), keyed on its derived reads (den-hoag-lwbb1). A sealed or foreign include site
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
  # picks among identical values. No content rule is exercised (ADR-0016 OPEN 2.C is not reached).
  #
  # THE DOORS, each a catchable `throw` naming the node, containment entity or include position:
  # a placed guard has no node at a repeated sighting of a named include; the input is not
  # `{ suppliers; scopes; containment; }`; `suppliers`, `scopes` or `containment` is not an attrset; a
  # scope is not `{ members; sources; }` (the retired `context` and `descendants` are unknown fields);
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
  # scope, it is O(reach(n)), constant in N. The RESTRICTION PROPERTY: the relation handed a subset of
  # the scopes equals the whole relation's slice for them, because a scope's values derive from its
  # own sources through `suppliers` and never from which other scopes are handed.
  #
  # THE STEPS (den-hoag-7gp66 P2 L5, rules 4 and the keyed-record ruling): the aspect tree is
  # configuration (the registry the relation resolves against, built once when partially applied);
  # `suppliers` and `containment`, the entity side with no natural order between them, are one keyed
  # open record (R5: a missing field refused by name at its application, an extra one admitted); the
  # SCOPES are the subject, positional and last, since the restriction property below makes the
  # relation a function of the scopes handed: `instancesFor cnf aspects env` maps over scope sets.
  instancesFor = cnfDoor prelude "gen-aspects.instancesFor" (
    cnf: aspects:
    instancesForRecord (
      { suppliers, containment, ... }:
      scopes: instancesForCore cnf aspects suppliers containment scopes
    )
  );
}
