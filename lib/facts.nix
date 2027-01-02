# THE ASPECT GRAPH'S FACTS. gen-aspects publishes them; the framework assembles the graph.
#
# ADR-0012 rules that the flat registry is a PROJECTION OF THE GRAPH, NEVER A SOURCE FOR IT, and
# that an aspect's slash-joined path key is a RENDERING of a parent edge rather than the edge.
# `flatten` was every structural consumer's only source for the node set, so the edges were
# recoverable from it only by parsing that rendering. This file ends that: the node set, the edge
# relations and the node values are published as plain data, and nothing downstream re-derives
# an edge from a string.
#
# ★ WHY THE RELATION MUST BE PUBLISHED HERE AND CANNOT BE RE-DERIVED BY A FRAMEWORK. A framework
# holding only `flatten`'s output and the node values would have to join on `meta`, and that join is
# WRONG rather than merely redundant: the position a node holds is recorded under a different
# attribute by shape, a nested guard leaf carries no `meta.aspect-chain` at all, and
# `meta.aspect-chain or [ ]` therefore answers ROOT for it while its true parent is its container.
# Worse, that wrong answer is INDISTINGUISHABLE from a right one, because a genuine root yields the
# same `[ ]`: absence and root are the same value. gen-aspects owns the node shapes, so gen-aspects
# answers.
#
# ★★ AND THE ANSWER IS THE WALK, NOT A DISPATCH OVER `meta`. This library HOLDS the walk — the
# framework's handicap is not ours — and every entry carries its own position (`walk.nix`), for
# every shape. Deriving the parent from `meta` instead was measurably wrong on this library's own
# public constructors, three ways in one run:
#
#   * A `meta.loc` stamped from a SITING NAME rather than a tree position reads as one segment, so
#     `top/wf` and `top/deeper/wf2` both reported parent `null` — a non-root node spelled as a ROOT,
#     silently: the exact defect above, reproduced inside the fix for it.
#   * A record carrying no `meta.loc` at all made the read THROW.
#   * A hand-set `meta.aspect-chain` was honoured over the walk, yielding a node whose parent
#     contradicts its own id. (It now refuses by name at `identity.aspectKey`: the chain is a rendering of
#     the declared path, never an input.)
#
# ⇒ THE ID AND THE PARENT NOW COME FROM ONE SOURCE, and that is the property rather than an
# optimisation: the id IS the origin-qualified walk key, so any second source for the parent makes
# their DISAGREEMENT expressible, and every such disagreement is a silent wrong. It also makes
# totality a CONSTRUCTION rather than a check — `walk.nix` descends only into values it also emits,
# so a non-root node's parent is necessarily already a node, and no refusal is needed to say so.
#
# NO QUERY LIBRARY IS IMPORTED, AND THAT IS THE DESIGN RATHER THAN AN OMISSION. Every fact here is
# plain data — an attrset, a list, a string, an int — so ADR-0014's "only plain data crosses" holds
# by construction, and the query libraries are needed to QUERY the graph, never to STATE it. Routing
# one through gen-aspects would additionally hand the substrate a second route to the evaluator,
# which is the engine drift one gen-scope exists to prevent (ADR-0006, ADR-0008).
{
  prelude,
  cnfDoor,
  T,
  GT,
  includesDefault,
  namedSegment,
  keyCategory,
  hasClassContent,
  algebra,
  hashIdentity,
  declaredOptions,
  plainOptions,
  mintAspectId,
  # A list of references whose value a function's result wrote under a priority or a condition: the
  # list the module system makes of it (`cutsOf`).
  mergedList,
  # The walk `lib/default.nix` builds (`walk.nix` `walkWith`): its node and edge entries.
  walker,
}:
let
  inherit (walker) walkSkipping faultIn;
  isGuardLeaf = (import ./walk.nix).isGuardLeaf;
  # A module-system wrapper (`mkIf`, `mkMerge`, `mkOverride`, `mkOrder`) listed as an include element.
  # The aspect type discharges one in a plain aspect's `includes` (its element merge); a guard's or a
  # function's fired body is never typed, so there it is no node and no content: `resolve` refuses it by
  # name (`wrapped-include-element`).
  isWrappedElem = import ./is-wrapped-element.nix;
  wrappedElemRefusal =
    at: type:
    "${at}: wrapped-include-element: the element is a module-system `${type}` wrapper in a body the aspect type never merged (a guard's or a function's fired body), so the wrapper is not discharged. Write the condition as a guard element (`guard <condition> <element>`), or move the element to a plain aspect's `includes`.";

  exactNames = builtins.attrNames (
    algebra.mkIntensional hashIdentity {
      revision = 0;
      members.x = _: null;
    } "x" null
  );
  isExactCtor =
    v: builtins.isAttrs v && algebra.hasDeclaredSubject v && builtins.attrNames v == exactNames;
  # The rung over two sightings (`{ nm = { val; exact; }; }`). Rung 2 is sound under failure: a
  # comparison that throws (a lazy leaf no graph reader demands, an unfree package's `outPath`) is NOT
  # the same, so the two sightings stay two classes. `tryEval` catches no `abort` and no stack overflow
  # (identity design §4 row 4). The class join runs it once per pair of sightings at one §2 key, so it
  # is one function with nothing wrapped round it.
  same =
    a: b:
    if a.nm.exact && b.nm.exact then
      algebra.conservativeEq a.nm.val b.nm.val
    else
      let
        eq = builtins.tryEval (a.nm.val == b.nm.val);
      in
      eq.success && eq.value;
  ownDigest' =
    v:
    let
      d = builtins.tryEval (hashIdentity "aspect-content" [ "value" ] (_: v));
    in
    if d.success then d.value else null;

  element = import ./element.nix;
  inherit (import ./path.nix) render escape;
  # `builtins.warn` where the evaluator has it (it honours `abort-on-warn`), a trace otherwise
  # (gen-schema `lib/entry-type.nix`, the same binding).
  warn = builtins.warn or (msg: v: builtins.trace "evaluation warning: ${msg}" v);

  # The refusal renders from a NAMED binding rather than being spelled at its `throw`. Nix cannot
  # recover a thrown message through `tryEval`, so the CI asserts catchability on the real path and
  # message CONTENT on this renderer. A message
  # that exists only inside a `throw` is one nothing can hold to naming its subject.
  danglingIncludeRefusal =
    id: i: target:
    "gen-aspects: aspect '${id}' declares at include position ${toString i} a keyRef to '${target}', "
    + "which carries THIS tree's own origin and so names a local node — but no such node exists. "
    + "Nothing downstream can name the aspect at fault once this edge leaves the library, so it is "
    + "refused here rather than passed on: `gen-graph.mkGraph` unions edge targets into its node "
    + "set, which would admit the typo AS a node and widen the graph past the membership predicate. "
    + "Correct the path, or give the keyRef the origin the target actually belongs to.";

  # The door a declaration or a bare identifier is resolved at, named first (R6) with the aspect and
  # the include position at fault, since nothing downstream can name them once the edge leaves.
  includesDoor = id: i: "gen-aspects.includes (aspect '${id}', include position ${toString i})";
  # The same door for the aspect's own `includes`, which has no position.
  memberDoor = id: "gen-aspects.includes (aspect '${id}')";

  # memberKeyRefusal / expect: a directly-supplied registry bypasses the aspect type, so a key this
  # file reads can carry the wrong type, and the builtin the read feeds (`imap0`, `split`, `tail`)
  # then aborts past `tryEval` with an interpreter type error naming neither the aspect nor the key,
  # in a class the evaluators do not agree on. Each read is checked first and refuses by name at its
  # door: `prelude.checkOptions`' "must be an attrset, not a …" form, for a field.
  memberKeyRefusal =
    door: key: want: v:
    "${door}: '${key}' must be ${want}, not a ${builtins.typeOf v}";

  expect =
    door: key: want: pred: v:
    if pred v then v else throw (memberKeyRefusal door key want v);
  expectList = door: key: expect door key "a list" builtins.isList;

  # includeSitesMaxDepth / includeSitesDepthRefusal: `includeSitesOf` recurses into inline content's
  # own `includes`, and inline content can be NON-WELL-FOUNDED (`let s = { includes = [ s ]; }`). Its
  # positions then grow without end, and a reader walking them (a delivery closure) runs until memory
  # is exhausted, killed with no message. The recursion therefore spends from a depth budget and
  # refuses by name, catchably, past it: the `maxLiftDepth` pattern (`guard-term.nix`). The limit here
  # is memory, not the evaluator stack, so no moving ceiling sits under the constant; the budget only
  # has to be far above any include nesting written as configuration.
  includeSitesMaxDepth = 256;

  # A parametric declaration's context-free include element is resolved once, at the declaration
  # (`declSites` below), so a refusal there is the declaration's: it names the aspect and the
  # include position, in guard-term's form, and refuses wherever the declaration's sites are read,
  # whether or not anything instantiates it.
  # `where` is `include position <i>`, or `includes` for a whole member.
  declarationMemberRefusal =
    id: where: left:
    GT.render "aspect `${id}`, ${where}, a declaration member resolved once at the declaration" left;

  # A term at a STATIC include position (a node's own `includes`, an applied body's, an unconditional
  # fragment's) has no context to read and no instance to resolve under: a static declaration is the
  # `always` case, which covers no read. Rendered in guard-term's form. Only the TOP former is named
  # and decides the code: the aspect type has already read the term's children as aspect options, so
  # descending into them aborts with an orphan-leaf refusal instead. `ReadCtx` and `Default` are the
  # formers gen-algebra's `checkClause` counts as unsafe reads (`always ⇒ readCtx` is `unsafe-read`);
  # every other former takes `static-term`, whose message claims nothing about what the term reads.
  staticTermRefusal =
    id: i: former:
    let
      where = "aspect `${id}`, include position ${toString i}, a static declaration";
      remedy = "declare the aspect parametrically, `guard (pred.has <coordinate>) { includes = [ … ]; }`, or name the aspect to include";
    in
    if former == "ReadCtx" || former == "Default" then
      GT.render where {
        code = "unsafe-read";
        witness.message = "the include position holds a ${former} term, and a static declaration has no condition covering a context read (`always` covers nothing); ${remedy}";
      }
    else
      GT.render where {
        code = "static-term";
        witness.message = "the include position holds a ${former} term; only static content is admitted at a static include position; ${remedy}";
      };

  includeSitesDepthRefusal =
    id: pos:
    "gen-aspects: aspect '${id}' nests inline include content deeper than the budget of "
    + "${toString includeSitesMaxDepth} levels (at include position ${pos}). Content nested that deeply is "
    + "almost always CYCLIC, a literal that includes itself, and a reader following it would never "
    + "finish, so the include sites refuse by name here instead. Name the repeated content as an "
    + "aspect and include it by reference: a cycle between named aspects is well defined.";

  # Two anonymous declarations rendered one identifier. Named for the first such id and both hosts,
  # so the reader finds the two inclusion sites. Unreachable by any input this library admits, so it
  # is not exported for a message assertion: its planted violation is a deferred guarantee.
  anonymousDuplicateRefusal =
    anonList:
    let
      byId = builtins.groupBy (x: x.name) anonList;
      dup = builtins.head (builtins.filter (n: builtins.length byId.${n} > 1) (builtins.attrNames byId));
      hosts = map (
        x:
        "'${x.value.host}' at include position ${prelude.concatStringsSep "." (map toString x.value.pos)}"
      ) byId.${dup};
    in
    "gen-aspects: two inline include declarations render one anonymous node id '${dup}' (${prelude.concatStringsSep ", " hosts}). "
    + "Each inclusion site is its own declaration and its own node, so this is a defect in the declaration key, "
    + "not in the declarations; the node set refuses rather than keep one and drop the other.";
in
rec {
  # Exported for the CI's message assertions, NOT re-exported from `lib/default.nix`: a consumer
  # reads a refusal, never renders one. The budget travels with them so a cell straddling it reads
  # the number from here.
  inherit
    danglingIncludeRefusal
    declarationMemberRefusal
    staticTermRefusal
    includeSitesDepthRefusal
    includeSitesMaxDepth
    memberKeyRefusal
    ;

  # `isWrappedElem elem`, re-exported from `lib/default.nix` (its scope is stated there): the aspect
  # element classification `resolve` uses, published as this one binding rather than restated.
  inherit isWrappedElem;

  # `graphFacts cnf aspects` →
  #   { nodes; parentOf; includeSitesOf; includesOf; foreignIncludesOf; unresolvedIncludesOf;
  #     nodeIdOf; nodeData; deliversOf; deadNested; treeEdgesOf; partial; }
  #
  # `nodes` is the membership predicate's answer as a list of ids; the rest are attrsets keyed by
  # that same id, so `attrNames` over any of them IS the node set — totality, asserted in
  # `ci/tests/graph-facts.nix`. The exceptions are `nodeIdOf`, keyed by the LOCAL key a member is
  # named by, whose values are those ids; and the view `deadNested`, a list of ids.
  #
  # `graphCore` takes a constructed `cnf` (behind `checkedEntry`) and is shared with `instancesFor`
  # (lib/instance.nix), so the relation reads the one classification rather than a second one.
  graphCore =
    withSupplied: cnf: aspects:
    let
      # THE NODE ID IS THE ORIGIN-QUALIFIED WALK KEY. The origin qualifier is just another identity
      # key (ADR-0016), which is why `aspectId` already mints over `[ "origin" "key" ]`; the
      # container-relative half is the walk position the registry already keys on.
      #
      # ★ THE ID IS DELIBERATELY NOT `identity.aspectKey`. For a placed guard the two render alike
      # (`identity.aspectKey` is its declared path, `meta.loc`, identity design §1), and so does a static
      # aspect's, but `meta.loc` rides with a value carried by value (an alias at another tree
      # position keeps the one it was declared with), while the walk position cannot be moved; and `guardKey`, the guard TERM's identity (`"guard:<hash>"`, the mint over
      # condition and body), is never a position at all. ADR-0016 ruling 5 rules the separation
      # directly: an identifier is not an identity, and `id_hash` — which for this library IS
      # `aspectId` — is internal addressing only, so the minted hash may never be the durable
      # vertex name.
      origin = cnf.providerPrefix;
      idOf = path: render (origin ++ path);
      # An already-rendered container-relative key (an include element's `.key`) qualified the same
      # way: the origin is rendered and the key, already a rendering, is joined as is (rendering it as
      # one segment would escape its own separators).
      qualify = key: if origin == [ ] then key else render origin + "/" + key;

      # The category reader, bound once per graph: `keyCategory cnf` passes the cnf door here, not
      # once per key.
      catOf = keyCategory cnf;
      # Every key declared in keySemantics is skipped: a declared key is never freeform, so its value is
      # content, never a nested aspect, and reading it would merge (force) its definitions. `catOf k`
      # still refuses a malformed entry by name. `includes` is skipped too: it is a list, so it holds no
      # nested aspect, and opening it here would let one aspect's throwing list refuse every name lookup.
      skipped = k: k == "includes" || cnf.keySemantics ? ${k} && catOf k != null;
      # The options an aspect of this cnf declares, by name; asked only in a tree that does not open.
      declared = declaredOptions cnf;
      # The options that the walk never opens, by their declared type (lib/plain-options.nix).
      plain = plainOptions cnf;
      # A key that does not open is unknown. Of a declared option that is its reader's affair alone, the identity aside.
      # Under the closed-key gate no other key may fail: its refusal may say that its NAME is none.
      mayFail = _: k: k != "key" && k != "id_hash" && declared ? ${k};
      # What stands for an aspect that does not open: its name and identity are its place's, and whatever else an aspect has
      # gives its error.
      unopened =
        name: error:
        builtins.mapAttrs (_: _: error) (declared // cnf.keySemantics)
        // {
          inherit name;
          key = render [ name ];
          id_hash = mintAspectId origin { meta.loc = [ name ]; };
          meta = {
            loc = [ name ];
            aspect-chain = [ ];
          };
          includes = includesDefault;
        };
      walked = walkSkipping unopened plain cnf.closedKeys mayFail skipped aspects;
      # The walk's NODE entries; its edge entries are positions, never nodes (`walk.nix`).
      byEdge = builtins.partition (e: e ? edge) walked;
      entries = byEdge.wrong;
      edgeEntries = byEdge.right;
      # A tree position the walk classed as an edge (a typed value revisiting an ancestor on its own
      # path), by its container-relative key, to the path it targets: a reference naming the
      # position resolves to that node, as the alias resolves to its identity (identity design §2).
      edgeTargetOf = builtins.listToAttrs (
        map (e: {
          name = render e.path;
          value = e.edge.target;
        }) (builtins.filter (e: !(e ? itself)) edgeEntries)
      );
      # THE TREE EDGES (identity design §2, Q3 and Q5): `{ at; kind; target; }`, `at` the position's
      # rendered id (no node), `target` the node id it names. Keyed by the node HOLDING the position
      # (its walk parent, always a node), total over the node set with `[ ]`. An edge's target is a
      # strict ancestor (`walk.nix` case 3), so every edge sits at depth >= 2 and has a holder. Name
      # and shape defaulted, reversible.
      treeEdgeOf = e: {
        at = idOf e.path;
        inherit (e.edge) kind;
        target = idOf e.edge.target;
      };
      # an aspect that does not open holds its own
      holderOf = e: idOf (if e ? itself then e.path else prelude.init e.path);
      edgesByHolder = builtins.groupBy holderOf edgeEntries;
      treeEdgesOf = builtins.mapAttrs (id: _: map treeEdgeOf (edgesByHolder.${id} or [ ])) nodeData;

      unknownEdges = builtins.filter (e: e.edge.kind == "unknown") edgeEntries;
      unknownIds = map (e: idOf e.path) (builtins.filter (e: !(e ? itself)) unknownEdges);
      unopenedEdges = builtins.filter (e: e ? itself) unknownEdges;
      unopenedAt = builtins.listToAttrs (
        map (e: {
          name = idOf e.path;
          value = e.edge.target;
        }) unopenedEdges
      );
      unknownAt = builtins.listToAttrs (
        map (e: {
          name = render e.path;
          value = e.edge.target;
        }) unknownEdges
      );
      # WHO USES AN ASPECT IS REFUSED FOR WHAT IT MAY LACK. An undeclared key that did not open may be a nested aspect or
      # a misspelt class, so the aspect's include sites, which every way to it reads, carry that key's own error.
      # Who does not come by the aspect never reads them.
      # A declared option is its reader's alone, unless a nested aspect stands there (`within`).
      mayBeNode = e: e ? within || e ? itself || !(declared ? ${prelude.last e.path});
      faultAt = builtins.listToAttrs (
        map (e: {
          name = holderOf e;
          value = e.edge.target;
        }) (builtins.filter mayBeNode unknownEdges)
      );
      faulty = faultAt != { };
      forWhoUses = builtins.mapAttrs (id: v: if faultAt ? ${id} then builtins.seq faultAt.${id} v else v);
      # A copy of such an aspect, or of one below it, is no reference to it, and nothing says what it is a copy of. So in
      # a tree with such a fault each include element is asked for its own undeclared keys, whatever they are called, and for
      # a nested aspect at a declared one. A guard has such a key only from an edit, which can bring it from a broken aspect.
      elementFault =
        elem:
        let
          fault = faultIn plain mayFail skipped (
            k: k == "meta" || k == "key" || k == "id_hash" || isGuardLeaf elem && isGuardField k
          ) elem;
        in
        if fault == null then null else builtins.seq (isGuardLeaf (builtins.head fault)) null;
      isGuardField =
        k:
        builtins.substring 0 2 k == "__"
        || builtins.elem k [
          "body"
          "condition"
          "fragments"
        ];
      # A name below a key that did not open is not known to be absent: that key's own error, else `v`.
      belowUnknown =
        key: v:
        let
          parts = builtins.filter builtins.isString (builtins.split "/" key);
          above = builtins.genList (
            n: prelude.concatStringsSep "/" (builtins.genList (builtins.elemAt parts) (n + 1))
          ) (builtins.length parts - 1);
          hits = builtins.filter (k: unknownAt ? ${k}) above;
        in
        if hits == [ ] then v else builtins.seq unknownAt.${builtins.head hits} v;
      # A name that ends at an option which holds no aspect, or below one, is refused for that, else `v`. An edit of a finished
      # aspect can put an aspect there, and the graph, which opens no such option, does not have it: nor has its name.
      atPlain =
        door: key: v:
        let
          at = (import ./path.nix).parse key;
          hits = builtins.filter (
            n:
            let
              owner = localNodes.${render (builtins.genList (builtins.elemAt at) n)} or null;
            in
            builtins.elem (builtins.elemAt at n) plain && owner ? id_hash && owner ? key && !(isGuardLeaf owner)
          ) (builtins.genList (n: n + 1) (builtins.length at - 1));
          n = builtins.head hits;
          owner = render (builtins.genList (builtins.elemAt at) n);
          option = builtins.elemAt at n;
        in
        if hits == [ ] then
          v
        else
          throw "${door}: '${key}' is no aspect. `${option}` is an option of the aspect '${owner}' whose declared type holds none, such as a text. Give the aspect a key of its own, `aspects.${owner}.<name> = …`, and include \"${owner}/<name>\"; or include it by its value.";
      walkNodes = map (e: idOf e.path) entries;
      nodes = builtins.attrNames nodeData;
      # The registry the include references resolve against: the tree's own nodes by their
      # container-relative walk key, which is what a by-value element's `.key` and a bare identifier
      # spell. Local-only by construction: the origin qualifies the id afterwards (`qualify`).
      localNodes = builtins.listToAttrs (
        map (e: {
          name = render e.path;
          inherit (e) value;
        }) entries
      );

      # (d): a declaration IS the canonical entry `k` when it carries that entry's stamp and its
      # identity-key values. The stamp is `id_hash`, which `aspectId` mints over origin and key, so
      # the origin half rides in the stamp and `key` is the one identity key to compare. Nothing is
      # minted (ADR-0034). Both stamp reads are guarded: a stampless value (or a stampless guard-leaf
      # entry) is "not this member", an ordinary verdict `prelude.identifierOf` refuses by name, where an
      # unguarded read aborts past `tryEval`. A conjunction of `?` and primitive `==`, so a bool.
      isCanonical =
        v: k:
        let
          c = references.registry.entries.${k};
        in
        c ? id_hash && (v.id_hash or null) == c.id_hash && (v.key or null) == c.key;

      # THE REFERENCES VIEW (G1): this library's instance of gen-prelude's `identifierOf`, published as
      # data, the options it is applied with and the registry record it resolves over (gen-prelude's own
      # `{ entries; isCanonical; }` shape, so the comparison stays this library's and the operation stays
      # gen-prelude's). A consumer resolves a query value with
      # `prelude.identifierOf facts.references.options facts.references.registry`, bound once per facts
      # record: gen-prelude builds its by-hint index in the registry binding, so an application per call
      # rebuilds it on every miss.
      references = {
        options = {
          hint = "key";
          form = "an aspect value carrying its string 'key'";
        };
        registry = {
          # a key that did not open resolves by its name, unopened, and gives its own error to who opens it
          entries = if unknownEdges == [ ] then localNodes else unknownAt // localNodes;
          inherit isCanonical;
        };
      };
      # The include position resolves through the published view, so a consumer's verdict on a value and
      # an include position's verdict on the same value are one binding.
      resolveRef = prelude.identifierOf references.options references.registry;
      # A reference that resolved: the registry answers the local key, the edge names the node id.
      # Forced before the record is built, so a refusal reaches every relation that reads the kind,
      # not only the one that reads the target.
      local =
        door: ref:
        let
          k = resolveRef door (
            if builtins.isString ref && edgeTargetOf ? ${ref} then
              render edgeTargetOf.${ref}
            else if builtins.isString ref && !(localNodes ? ${ref}) then
              belowUnknown ref (atPlain door ref ref)
            else
              ref
          );
        in
        builtins.seq k {
          kind = "local";
          target = qualify k;
        };
      walkNodeData = builtins.listToAttrs (
        map (e: {
          name = idOf e.path;
          inherit (e) value;
        }) entries
      );
      nodeData =
        walkNodeData
        // builtins.mapAttrs (_: s: s.value) anon
        // builtins.mapAttrs (_: g: g.value) anonGuards;

      # A guard leaf the aspect type placed at a STATIC include position is an anonymous declaration
      # (identity design §1: "an inline attrset or lambda in `includes`"), and its site has a declaration
      # key (§4's sealed row). It is a parametric node like a named guard: its body is never minted,
      # `instancesFor` mints its instances, `project` delivers them. Its `meta.loc` is the declaration key
      # the include member stamped (`unnamedSite`), so its id renders that key (7gp66 OQ4 (b′)). Every
      # read is under `tryEval`, as `isContentElem`'s are: a refused element stays refused at its site.
      isPlacedGuard =
        elem:
        let
          r = builtins.tryEval (
            builtins.isAttrs elem
            && isGuardLeaf elem
            # A carrier (a split aspect's value) keeps its merge position and stays sealed (spec OQ2).
            && !(elem ? fragments)
            && builtins.isList ((elem.meta or { }).loc or null)
            && builtins.elem "includes" elem.meta.loc
          );
        in
        r.success && r.value;
      placedGuardId = elem: idOf elem.meta.loc;
      anonGuardsOf =
        host: v:
        let
          ok = builtins.tryEval (
            builtins.isAttrs v && !(isGuardLeaf v) && builtins.isList (v.includes or [ ])
          );
        in
        if !(ok.success && ok.value) then
          [ ]
        else
          map (elem: {
            name = placedGuardId elem;
            value = {
              parent = host;
              value = elem;
            };
          }) (builtins.filter isPlacedGuard (v.includes or [ ]));
      # Keep the rows until uniqueness is known. listToAttrs alone drops later owners silently.
      raw =
        builtins.concatMap (e: anonGuardsOf (idOf e.path) e.value) entries
        # Every copy's, not one per class: a guard is keyed where it is declared, and a host that wrote a
        # copy reaches the guard written in that copy.
        ++ builtins.concatMap (r: anonGuardsOf (idOfRec r) r.elem) (
          builtins.filter (r: !r.back && (r.elem ? key || !(r.elem ? id))) allRecs
        );
      anonGuards =
        let
          one = builtins.listToAttrs raw;
        in
        if builtins.length raw == builtins.length (builtins.attrNames one) then
          one
        else
          builtins.mapAttrs (
            id: entries:
            let
              first = (builtins.head entries).value;
              other = builtins.filter (r: r.value.parent != first.parent) (builtins.tail entries);
              # The two opening brackets are the producer's list-of-lists tag. A local
              # address starts with a string or record, and a merge position with [d.
              # Inspect only the tag. Foreign positions need not be JSON.
            in
            if other == [ ] || builtins.substring 0 2 (prelude.last first.value.meta.loc) == "[[" then
              first
            else
              throw "gen-aspects: ambiguous cross-tree collision at placed guard '${id}' under '${first.parent}' and '${(builtins.head other).value.parent}' (unlabelled origins). Set a distinct providerPrefix on mkAspectOption for each independent tree, or include one shared declaration by reference."
          ) (builtins.groupBy (r: r.name) raw);

      # THE PARENT EDGE, taken from the walk position the entry already carries. `null` means ROOT
      # and nothing else: a one-segment walk path IS a root of this container, so the value cannot
      # stand in for an absence the way a `meta` read could. Totality holds by construction, which
      # is why no refusal guards this — `test-parent-closure-is-a-construction` pins the walk
      # property the construction rests on instead.
      parentOf =
        builtins.listToAttrs (
          map (e: {
            name = idOf e.path;
            value = if builtins.length e.path <= 1 then null else idOf (prelude.init e.path);
          }) entries
        )
        // builtins.mapAttrs (_: s: s.parent) anon
        // builtins.mapAttrs (_: g: g.parent) anonGuards;

      # ── the INCLUDE edges ──────────────────────────────────────────────────────────────────────
      #
      # ★ THE DISPATCH IS ON WHETHER THE ELEMENT NAMES A NODE, NOT ON THE ELEMENT'S SHAPE. Reading
      # the shape is what produces a refusal on shapes this library ships and tests — a guard
      # record at an include position. An `includes` list holds two different kinds of thing:
      #
      #   REFERENCE — a `keyRef`, or a by-value aspect whose key IS a node. It has a target.
      #   INLINE    — content written AT the include position: a guard record, an aspect literal. This
      #               is not a broken reference; it is not a reference at all. An anonymous literal is
      #               its OWN node, keyed by its declaration (THE ANONYMOUS DECLARATIONS, below), and
      #               its site's `target` names it.
      #
      # An inline element is neither refused nor dropped: a content site that names its node is an
      # edge in `includesOf`, and every other inline POSITION is published in
      # `unresolvedIncludesOf`, so a consumer needing the element indexes back into
      # `nodeData.<id>.includes` and nothing about the declaration goes unsaid. Inline elements are
      # of two kinds, and `includeSitesOf` publishes which: CONTENT, a keyed aspect literal that
      # passes `isIncludeContent` or a KEY-LESS attrset that is not a guard leaf (static, so its own
      # `includes` classify by this same rule), and SEALED, everything else (a guard record, a
      # function), whose content exists only once a context is supplied. A key-less attrset is
      # content by meaning, not by provenance: it cannot be a reference (a reference is located by
      # `key`, `__keyRef` or a string), and only a guard leaf still awaits a context. One rule for a
      # node's value and an applied body alike (den-hoag-lwbb1 OQ-U2.9 arm (B), uniform): the fired
      # body of a first-order guard is data the aspect type never merged, so its literals carry no
      # stamp, and this is what classifies them.
      #
      # A keyRef carrying THIS tree's origin is checked here. A KEYED by-value element that is not
      # include content (below), and a bare identifier, are REFERENCES resolved by `prelude.identifierOf`
      # over `localNodes` with this library's `isCanonical`: a member by identifier or by value
      # resolves, and anything else is refused by name at `includesDoor` — a key naming no node, a
      # member re-keyed or otherwise edited off its canonical entry, a value carrying no stamp.
      # ★ ONE ADMISSION IS NOT A REFUSAL, and it is the identity law's: another tree's value with the
      # same origin and the same key carries the same stamp and resolves to the LOCAL node, whose
      # content is served and the foreign content dropped (README, "References resolve by identity").
      # A KEY-LESS attrset is content unless it is a guard leaf, which stays sealed: a guard-leaf
      # node of another tree carries no `.key` to locate it by, and its content awaits a firing.
      resolve =
        id: i: elem:
        # A marker NAME is not a marker (den-hoag-04woi): a typed aspect holding a nested aspect
        # named `__bodyTerm` (a typed child, or a placed guard) is content, decided structurally
        # before gen-algebra's presence test `T.isTerm`; a typed aspect is never a keyRef, whose
        # tag is the literal `true`. Both tests are written inline, as a call costs per element.
        if
          !(
            elem ? __bodyTerm
            && elem ? key
            && elem ? id_hash
            && (elem.__guard or false) != true
            && builtins.isAttrs elem.__bodyTerm
            && (
              (elem.__bodyTerm ? key && elem.__bodyTerm ? id_hash && (elem.__bodyTerm.__guard or false) != true)
              || ((elem.__bodyTerm.__guard or false) == true && elem.__bodyTerm ? meta.loc)
            )
          )
          && T.isTerm elem
        then
          # A term reaching `resolve` is at a STATIC position: `declInfo` classifies a context-dependent
          # declaration member itself, before `resolve` is asked. The aspect type stamps a key on a term
          # written at a static `includes`, so the keyed branch below would take it for content. A
          # former that is no string has no term reading at all, so it is refused before any
          # rendering interpolates it.
          if builtins.isString elem.__bodyTerm then
            throw (staticTermRefusal id i elem.__bodyTerm)
          else
            throw "gen-aspects: aspect `${id}`, include position ${toString i}: invalid __bodyTerm at includes[${toString i}].__bodyTerm"
        else if
          builtins.isAttrs elem
          && !(elem ? id_hash && elem ? key && (elem.__guard or false) != true)
          && (elem.__keyRef or false) == true
        then
          # A keyRef is a REFERENCE by construction, so a bad one is an error and not an ambiguity.
          # It is checkable exactly when its origin is ours; a genuinely foreign origin names a node
          # in a fixpoint this library does not hold and cannot be checked here at all.
          let
            target = render (elem.origin ++ elem.path);
          in
          if elem.origin != origin then
            {
              kind = "foreign";
              ref = { inherit (elem) origin path key; };
            }
          else if localNodes ? ${render elem.path} then
            {
              kind = "local";
              inherit target;
            }
          else if edgeTargetOf ? ${render elem.path} then
            {
              kind = "local";
              target = idOf edgeTargetOf.${render elem.path};
            }
          else
            belowUnknown (render elem.path) (
              atPlain (includesDoor id i) (render elem.path) (throw (danglingIncludeRefusal id i target))
            )
        else if builtins.isAttrs elem && elem ? key then
          if isIncludeContent (includesDoor id i) elem then
            { kind = "content"; }
          else
            local (includesDoor id i) elem // (if withSupplied != false then { given = elem; } else { })
        else if builtins.isString elem then
          # A bare string is unconditionally a REFERENCE (den-hoag-2zjg1 rulings B / TERM "i") —
          # content is never string-shaped — so it has no `isIncludeContent` escape hatch. It
          # resolves LOCALLY ONLY, like a by-value element's `.key`: the string-sugar `keyRef`'s
          # origin is always its FIRST segment, so under most origins it would name a foreign node
          # nothing checks, instead of the local sibling the writer named.
          local (includesDoor id i) elem
        else if isWrappedElem elem then
          throw (wrappedElemRefusal (includesDoor id i) elem._type)
        else if builtins.isAttrs elem && !(isGuardLeaf elem) then
          # Key-less inline content (above): an applied body's literal, or a raw tree's. The type never
          # stamped it, so an authored `id` refuses here, as it does at every include member.
          if elem ? id then
            throw "${includesDoor id i}: an include element writes `id', which is reserved on an include element: an include element is never keyed by an `id' it writes. Declare the node as an aspect and include it, or remove the definition."
          else
            { kind = "content"; }
        else if
          builtins.isAttrs elem
          && !(elem ? fragments)
          && elem ? __mint
          && builtins.isList ((elem.meta or { }).loc or null)
          && !(builtins.elem "includes" (builtins.tail elem.meta.loc))
        then
          # G5: a by-value include of a NAMED guard is an edge to its declaration when the value is that
          # declaration's, decided as `isCanonical` decides a typed aspect's: its declared path names a guard
          # node of this tree, its term mint is that node's, and its field set is unchanged (design §4: a `//`
          # that changes the name set is not the minted value). Any other is refused by name.
          let
            k = render elem.meta.loc;
            c = localNodes.${k} or null;
          in
          if
            c != null
            && isGuardLeaf c
            && (c.__mint or null) == elem.__mint
            && builtins.attrNames elem == builtins.attrNames c
          then
            {
              kind = "local";
              target = qualify k;
            }
          else
            throw "${includesDoor id i}: a guard placed by value names the declared path `${k}', and it is not that guard of this tree (no guard node is declared there, its term was checked elsewhere, or its fields were changed by an edit): include the guard by key, or write it at this position as its own declaration."
        else
          { kind = "sealed"; };

      # ── THE CUTS AN ELEMENT WRITES ──
      # `cutsOf who elem`: the aspects the element names under the keys declared `category = "cut"`, as a set
      # of node ids. A reference resolves as an include does, to a node of this tree and to nothing else. A
      # function's result is data the aspect type never merged, so a list under `mkIf`, `mkMerge` or
      # `mkForce` is discharged here, as the option does it on a plain aspect: a definition that is off or
      # loses is not opened.
      cutKeys = builtins.filter (
        k:
        let
          r = builtins.tryEval (cnf.keySemantics.${k}.category or null == "cut");
        in
        r.success && r.value
      ) (builtins.attrNames cnf.keySemantics);
      cutsOf =
        who: elem:
        builtins.listToAttrs (
          builtins.concatMap (
            k:
            let
              v = elem.${k} or [ ];
              list =
                if isWrappedElem v || builtins.isList v && builtins.any isWrappedElem v then
                  mergedList [ who k ] v
                else
                  v;
            in
            if !(builtins.isList list) then
              throw "gen-aspects: aspect `${who}`: `${k}` is a list of the aspects not to visit below it, not a ${builtins.typeOf list}."
            else
              prelude.imap0 (i: ref: {
                name = cutTarget "gen-aspects: aspect `${who}`, `${k}`, position ${toString i}" ref;
                value = null;
              }) list
          ) cutKeys
        );
      cutTarget =
        door: ref:
        let
          no =
            what:
            throw "${door}: ${what}. A cut names an aspect of this tree: by its key, by its value, or by a `keyRef` of this tree's origin.";
          named = render ref.meta.loc;
          declared = localNodes.${named} or null;
        in
        if builtins.isString ref then
          (local door ref).target
        else if !(builtins.isAttrs ref) then
          no "a value of type ${builtins.typeOf ref} names no aspect"
        else if
          !(ref ? id_hash && ref ? key && (ref.__guard or false) != true) && (ref.__keyRef or false) == true
        then
          let
            k = render ref.path;
          in
          if ref.origin != origin then
            no "the reference names origin '${prelude.concatStringsSep "/" ref.origin}', which this tree does not hold"
          else if localNodes ? ${k} || edgeTargetOf ? ${k} then
            (local door k).target
          else
            belowUnknown k (atPlain door k (no "no aspect is declared at '${k}'"))
        else if (ref.__guard or false) == true then
          if
            builtins.isList ((ref.meta or { }).loc or null)
            && declared != null
            && isGuardLeaf declared
            && (declared.__mint or null) == (ref.__mint or null)
            && builtins.attrNames declared == builtins.attrNames ref
          then
            qualify named
          else
            no "the function or guard written here is no declared aspect"
        else if ref ? key && !(isIncludeContent door ref) then
          (local door ref).target
        else
          no "content written in place has no name";

      # A KEYED value is include content exactly when it was WRITTEN at an include position, and
      # the test is that its stamped `meta.aspect-chain` has an `includes` segment past the first.
      # `includes` is a native structural key, never a child aspect, and the walk never descends
      # into it: so no NODE's chain carries that segment past index 0 (a root aspect named
      # `includes` has it at index 0 only), while every element merged into an `includes` option
      # has a chain `<owner path> ++ [ "includes" … ]`. Such an element carries no `meta.loc`, so its
      # `.key` is the rendering of its own fields (`pathKey (chain ++ [ name ])`), and both are read so
      # that neither field alone decides. The key is tested too:
      # its merge position under `includes` is PER DEFINITION (see AGENTS.md, "An `includes` list
      # holds REFERENCES and INLINE CONTENT"), so the test reads which key SPACE it is in and never
      # compares an index; a key set by hand outside that space is a claim to name a node, and it
      # refuses when none exists. Content copied from another aspect or another tree is re-declared
      # at its inclusion site by the type (`types.nix` `restampCopy`), so it stays content, its own node.
      isIncludeContent =
        door: elem:
        let
          pastFirst = xs: builtins.elem "includes" (builtins.tail xs);
          key = expect door "key" "a string" builtins.isString elem.key;
        in
        pastFirst (builtins.filter builtins.isString (builtins.split "/" key))
        && pastFirst (expectList door "meta.aspect-chain" (elem.meta.aspect-chain or [ null ]));

      # A member with no `includes` (a hand-built or direct registry never passed the aspect type) reads
      # as the type's declared default, so the typed and untyped paths answer alike.
      # One whose `includes` is not a list refuses by name instead of aborting in `imap0`.
      includesOfValue =
        id: v:
        if isGuardLeaf v then
          [ ]
        else
          expectList (memberDoor id) "includes" (v.includes or includesDefault);

      # ★ THE ONE CLASSIFICATION PASS. Every include position of a node, in declared order, classified
      # by `resolve`:
      #
      #   { kind = "local";   target = <id>; }
      #   { kind = "foreign"; ref = { origin; path; key; }; }
      #   { kind = "content"; target = <id>; sites = [ site … ]; }
      #                                                    the element's OWN includes, by this same
      #                                                    rule; `target` is absent where the content
      #                                                    is no node (THE ANONYMOUS DECLARATIONS)
      #   { kind = "sealed"; }
      #   { kind = "deferred"; }                          a parametric declaration's context-dependent
      #                                                    element (`declSites`), classified per instance
      #
      # The three relations below are PROJECTIONS of this one, not a second pass beside it, so they
      # cannot disagree with it or with each other. A position is a list index (at depth, a path of
      # them); nothing is minted, and a nested position renders only inside a refusal. A `content`
      # site's `sites` is a thunk: a dangling reference inside inline content refuses only for a
      # reader that descends into it, and the depth budget above bounds that descent.
      # `hasParent` is passed beside `parent`, and `applied` (an applied vertex's walk, its sightings
      # indexed by position in `ix`) beside `ix`, both literals at every caller, so a site's STRUCTURE (its
      # kind, whether it names a node, its nested sites) never forces an identifier or the vertex's
      # index: only reading `target` does, and with it the classes at that one site's §2 key. On the
      # applied stratum every content site within the budget names its node (no back edge is cut there),
      # so whether it does is decided without the index. A reader enumerating structure compares nothing.
      siteAt =
        ix: applied: id: hasParent: parent: p: elem:
        let
          at = prelude.concatStringsSep "." (map toString p);
          r =
            if (elem.__includeElement or false) == true then
              element.decode cnf.elementSemantics id p elem
            else
              resolve id at elem;
          # A content site names its node (`anon`, below): under a parent that has an identifier,
          # within the depth budget. A static node's content is read off the enumerated sightings
          # (`recAt`), so named content names its CLASS and content inside a class is class-relative;
          # an applied body's (no sighting) is keyed by `contentId`.
          found =
            if !hasParent then
              null
            else if applied then
              # An applied vertex's sightings, looked up by position, so a nested site never forces the
              # id of the named value enclosing it.
              ix.__atPos.${builtins.toJSON p} or null
            else
              # By the place it is written, `[ <declaring node> <position> ]`: two copies of one class can
              # hold equal content declared at two source positions, whose ids differ.
              ix.${
                builtins.toJSON [
                  id
                  p
                ]
              } or null;
          targeted =
            hasParent
            && builtins.length p < includeSitesMaxDepth
            && (applied || !(isNamedContent elem) || found != null);
          target = if found != null then found.id else contentId parent p elem;
        in
        if (r.kind == "content" || elem ? __guard) && faulty && elementFault elem != null then
          null
        else if r.kind == "sealed" && !applied && hasParent && isPlacedGuard elem then
          {
            kind = "local";
            target = placedGuardId elem;
          }
        else if r.kind == "content" then
          # On the applied stratum, a named sighting's record (`info`: its id, its §2 key `k2`, whether it
          # joins a static class), so a reader that needs no id (no second sighting at its key) never forces
          # one. Tested on the `name` position first, so an unnamed site never reads the vertex's index, and
          # a key-less one (a raw value in an applied body; the type stamps every static one) never does.
          # Spelled as a conditional, not `optionalAttrs`, which costs a thunk per element.
          (
            if !targeted then
              { }
            else if builtins.unsafeGetAttrPos "name" elem != null && (!(elem ? key) || applied) then
              {
                inherit target;
                info = found;
              }
            else
              { inherit target; }
          )
          // {
            kind = "content";
            sites =
              if builtins.length p >= includeSitesMaxDepth then
                throw (includeSitesDepthRefusal id at)
              else
                sitesOf ix applied id targeted target p (
                  expectList (includesDoor id at) "includes" (elem.includes or includesDefault)
                );
          }
        else if r ? given then
          let
            sites =
              if faulty then
                builtins.seq (elementFault elem) (suppliedSites id at r.target r.given)
              else
                suppliedSites id at r.target r.given;
            registered = walkNodeData.${r.target};
          in
          if cutKeys == [ ] && withSupplied == true then
            # Asked for its own broken keys by who follows it, never by one that a cut stops here.
            if faulty then
              r
              // {
                inherit sites;
                given = builtins.seq sites r.given;
              }
            else
              r // { inherit sites; }
          else
            # Read by a walk that follows this include, never by one that a cut stops here.
            r
            // {
              inherit sites;
              edited =
                if faulty && elementFault elem != null then
                  null
                else if
                  builtins.attrNames r.given != builtins.attrNames registered
                  || (
                    (sites != [ ] || localSites.${r.target} != [ ])
                    && writtenLook r.given sites != writtenLook registered localSites.${r.target}
                  )
                then
                  editedRefusal id at r.target (
                    if cutKeys == [ ] then
                      "a visible edit in a tree whose scopes cut"
                    else
                      "a visible edit in a tree with a declared cut key"
                  )
                else if cutKeys != [ ] && cutsOf r.target r.given != cutsOf r.target registered then
                  editedRefusal id at r.target "an edit of its cuts"
                else
                  null;
            }
        else
          r;
      # What an aspect's list looks like, for two values of one aspect: where each include leads, and of content the key it was
      # written under. The id of a named value is its class's, which every list of the tree is asked for.
      lookOf =
        entry: sites:
        prelude.imap0 (
          i: s:
          if s.kind == "content" then
            [
              s.kind
              ((builtins.elemAt entry.includes i).key or null)
            ]
          else
            [
              s.kind
              (s.target or (s.ref or null))
            ]
        ) sites;
      # The same with what its content holds: its own cuts, and its own list. The cuts were decided from the original's.
      writtenLook =
        entry: sites:
        [ (lookOf entry sites) ]
        ++ builtins.concatLists (
          prelude.imap0 (
            i: s:
            let
              elem = builtins.elemAt entry.includes i;
            in
            if s.kind == "content" then
              [
                (if cutKeys == [ ] then null else cutsOf "content" elem)
                (writtenLook elem s.sites)
              ]
            else
              [ ]
          ) sites
        );
      editedRefusal =
        holder: at: target: why:
        throw (
          "${includesDoor holder at}: aspect '${target}' includes ${why}. "
          + "Declare the changed aspect separately, for example `aspects.fresh.nixos.marks = [ \"new\" ];`, then include `config.aspects.fresh`."
        );
      # The fields that an edit put on a guard or a function, which has none, and that say something. An empty one, as
      # `e // { includes = e.includes or [ ]; }` writes it, says nothing.
      # In a tree with a fault they are the undeclared ones too, each asked for its own error.
      guardFields =
        cnf.keySemantics
        // {
          includes = null;
        }
        // (if faulty then undeclaredOnGuards else { });
      undeclaredOnGuards = builtins.listToAttrs (
        builtins.concatMap (
          v:
          if isGuardLeaf v then
            map (name: {
              inherit name;
              value = null;
            }) (builtins.filter (k: k != "meta" && k != "name" && !(isGuardField k)) (builtins.attrNames v))
          else
            [ ]
        ) (builtins.attrValues walkNodeData)
      );
      guardSays =
        elem:
        let
          put = builtins.intersectAttrs (cnf.keySemantics // { includes = null; }) elem;
        in
        if faulty && elementFault elem != null then
          [ ]
        else if elem ? includes || builtins.intersectAttrs cnf.keySemantics elem != { } then
          builtins.filter (k: put.${k} != { } && put.${k} != [ ]) (builtins.attrNames put)
        else
          [ ];
      suppliedSites =
        holder: at: target: given:
        if given.includes or [ ] == [ ] && !isGuardLeaf given then
          [ ]
        else
          suppliedSitesIn holder at target given;
      suppliedSitesIn =
        holder: at: target: given:
        let
          elems = includesOfValue target given;
          declaredGuard =
            elem:
            isGuardLeaf elem
            && !(elem ? fragments)
            && elem ? __mint
            && builtins.isList (elem.meta.loc or null)
            && !(builtins.elem "includes" (builtins.tail elem.meta.loc));
          # Why an element cannot stand in a copy's list, or null. What no aspect's list holds needs its own declaration, and
          # a function or a guard has no fields to change, so they would be lost. The same holds in the list of an element.
          # A reference has nothing to say, and its list is not read.
          inline = "an inline aspect or function in its supplied includes list";
          written = elem: ownerOf target elem != null;
          refused =
            at: elem:
            if builtins.isFunction elem then
              inline
            else if !(builtins.isAttrs elem) then
              null
            else if isGuardLeaf elem then
              if guardSays elem != [ ] then
                "an edit of a function or a guard in its supplied includes list"
              else if (if elem ? key then isIncludeContent at elem else !declaredGuard elem) && !written elem then
                inline
              else
                null
            else if !(elem ? key) then
              if (elem.__keyRef or false) == true || written elem then null else inline
            else if !(isIncludeContent at elem) then
              null
            else if !written elem then
              inline
            else if builtins.isList (elem.includes or null) then
              builtins.foldl' (why: e: if why == null then refused at e else why) null elem.includes
            else
              null;
          unsupported =
            i: elem:
            let
              why =
                if builtins.isFunction elem then
                  "a function in its supplied includes list"
                else
                  refused (includesDoor target i) elem;
            in
            if why == null then elem else editedRefusal holder at target why;
        in
        # Classified by its own records, as a declaration's list is: the index of every list would open them all.
        if isGuardLeaf given then
          sitesOfEntryAt target target given
        else
          let
            listed = prelude.imap0 unsupported elems;
          in
          sitesOf (copiedIndex target listed) false target true target [
          ] listed;
      # The records of a copy's list by where they stand in it, each with the id of the element it is a copy of. That one is
      # found by the site it was written at: a copy can hold it at another place, twice, or without what stood before it.
      # Only a named value and what stands in one ask.
      copiedIndex =
        target: elems:
        let
          writtenOf = elem: writtenRecs.${ownerOf target elem}.${siteOf elem};
          # Whether the original has this element inside itself. An edit does not change what a value says it is, so here no
          # comparison can tell: the copy of a value can hold its original. Its own path says whether its name stands twice
          # on it. Only then is it looked up, which opens what stands beside it, also what the copy leaves out.
          back =
            elem:
            builtins.elem (prelude.last elem.meta.loc) (prelude.init elem.meta.loc) && (writtenOf elem).back;
        in
        builtins.listToAttrs (
          map (r: {
            name = r.addr;
            value.id = idOfRec (if r.named || r.encl != null then writtenOf r.elem else r);
          }) (recsFromWith staticNamed back target null null [ ] [ ] [ ] elems)
        );
      # The aspect in whose list the type wrote `elem`, which stands in a copy of aspect `id`, or null. What stands before an
      # `includes` of its place names it. `id` is asked first: it can be a second name, and its list says where it is from.
      ownerOf =
        id: elem:
        let
          loc = (elem.meta or { }).loc or null;
          own = (walkNodeData.${id}.meta or { }).loc or null;
          before =
            i:
            if i >= builtins.length loc then
              null
            else if builtins.elemAt loc i != "includes" then
              before (i + 1)
            else
              let
                path = builtins.genList (builtins.elemAt loc) i;
              in
              if path == own then
                id
              else if walkNodeData ? ${idOf path} then
                idOf path
              else
                before (i + 1);
        in
        if builtins.isList loc then before 1 else null;
      # the site that the type wrote of an element
      siteOf = elem: elem.meta.sighting.site or elem.key;
      writtenRecs = builtins.mapAttrs (
        id: v:
        builtins.listToAttrs (
          map (r: {
            name = siteOf r.elem;
            value = r;
          }) (recordsOf id v)
        )
      ) walkNodeData;
      # `writtenElem id elem`: the element that `elem`, in the list of a copy of aspect `id`, is a copy of.
      writtenElem = id: elem: writtenRecs.${ownerOf id elem}.${siteOf elem}.elem;
      # The same element with what it now says as its sighting: a named value is told from another by what was written, and an
      # edit in the copy's list wrote this one anew.
      copiedElem =
        id: elem:
        if
          !(elem ? meta.sighting) || (import ./supplied-class.nix).whole classKeys (writtenElem id elem) elem
        then
          elem
        else
          elem
          // {
            meta = elem.meta // {
              sighting = elem.meta.sighting // {
                value = builtins.removeAttrs elem [
                  "id_hash"
                  "key"
                  "meta"
                ];
              };
            };
          };
      classKeys = builtins.filter (k: (cnf.keySemantics.${k}.category or null) == "class") (
        builtins.attrNames cnf.keySemantics
      );
      # An anonymous node's identifier (7gp66 OQ4 (b′): an injective rendering of its declaration key,
      # never the mint). Typed content: the key the type wrote from the inclusion site's declaration
      # address (`types.nix` `unnamedSite`), so one writer. Key-less content (an applied body, a raw
      # tree): its parent's identifier, `includes`, and its index.
      contentId =
        parent: p: elem:
        if builtins.isAttrs elem && elem ? key then
          qualify elem.key
        else
          "${parent}/includes/${toString (builtins.elemAt p (builtins.length p - 1))}";
      sitesOf =
        ix: applied: id: hasParent: parent: pos:
        prelude.imap0 (i: siteAt ix applied id hasParent parent (pos ++ [ i ]));

      # ── a PARAMETRIC DECLARATION'S MEMBERS, published without firing it (ADR-0010 §4(a) clause 2) ──
      #
      # van Antwerpen 2018 §2.5: an instantiation's members stay reachable through its `I` edge to
      # the declaration, whose members are static. A placed guard is CHECKED, so its body is an
      # `Attrs` term and its `includes` a `List` term: the members are that term's structure, which
      # does not depend on the substitution. An element with no context reader and no door `Ref` is
      # CONTEXT-FREE: it has one value under every substitution, so it is resolved once, here, under
      # an empty context and the guard's own nested map, and classified by `resolve`. Any other
      # element is `deferred`: its target exists only per instance (ADR-0010 §4(b)'s σ-dependent
      # edge target, admitted), and the instance classifies it at its own position.
      #
      # `whole` marks a declaration whose `includes` cannot be split by position: a context-dependent
      # `includes` member (an `If`, a `ReadCtx`), a door body, a body that is not an `Attrs` term, or
      # a carrier whose record fragments carry sites (they exist only where that fragment fires). It
      # publishes one `deferred`, and each instance classifies its whole fired `includes`.
      dependent =
        x:
        T.isTerm x
        && (
          T.readCtxHeads x != [ ] || builtins.any (n: n.__bodyTerm == "Ref" && GT.isDoorId n.id) (termNodes x)
        );
      termNodes = x: [ x ] ++ builtins.concatMap termNodes (T.children x);
      declValue =
        id: v: where: x:
        let
          r = T.resolveTerm {
            context = { };
            ref = rid: { right = (v.__nested or { }).${rid} or rid; };
          } x;
        in
        if !(T.isTerm x) then
          x
        else if r ? left then
          throw (declarationMemberRefusal id where r.left)
        else
          r.right;
      wholeDeferred = {
        whole = true;
        sites = [ { kind = "deferred"; } ];
      };
      declInfo =
        id: v:
        let
          b = v.body or null;
          inc = b.attrs.includes or null;
          split = sites: {
            whole = false;
            inherit sites;
          };
        in
        if v ? fragments then
          let
            records = builtins.filter (f: f.kind == "record") v.fragments;
            # The unconditional fragments' members are static whichever arm is taken, so they are classified
            # here, and a term among them refuses at the declaration, never only when an instance fires.
            # A typed body's `includes` keeps its priority (gen-merge `partialSubmodule`, den-hoag-5ov3p),
            # so it is read through an override definition; a priority is resolved at fire time, never here.
            members = builtins.concatMap (
              f:
              let
                i = if builtins.isAttrs f.body then f.body.includes or [ ] else [ ];
              in
              if builtins.isList i then
                i
              else if (i._type or null) == "override" then
                i.content
              else
                [ ]
            ) (builtins.filter (f: f.kind != "record") v.fragments);
            unconditional = sitesOf recAt false id false null [ ] members;
            # `seq` each site's kind: a list of thunks is not forced by its length. Under the closed-key gate an
            # element whose key refuses is left to the instance that holds it: its list may lose to a fired one.
            forced =
              if cnf.closedKeys then
                builtins.foldl' (
                  acc: i:
                  let
                    e = builtins.elemAt members i;
                  in
                  if builtins.isAttrs e && e ? key && !(builtins.tryEval (builtins.seq e.key true)).success then
                    acc
                  else
                    builtins.seq (builtins.elemAt unconditional i).kind acc
                ) wholeDeferred (builtins.genList (i: i) (builtins.length members))
              else
                builtins.foldl' (acc: s: builtins.seq s.kind acc) wholeDeferred unconditional;
          in
          if
            (v.meta.vocab.modules.active or false) && v.meta.vocab.modules.places
            || builtins.any (f: (declInfo id f.guard).sites != [ ]) records
          then
            forced
          else
            split unconditional
        # Where a module that the aspect mounts writes into the list, or a nested key, its places are known only once it is
        # folded (lib/module-fold.nix). Any other leaves the references where they are written. One of several definitions
        # has no place of its own, and its aspect was asked above.
        else if
          v ? meta
          && (v.__keys.vocab.modules.active or false)
          && !(v ? writtenAtClassKey)
          && v.__keys.vocab.modules.places
        then
          wholeDeferred
        else if !(T.isTerm b) || b.__bodyTerm != "Attrs" then
          wholeDeferred
        else if inc == null then
          split [ ]
        else if T.isTerm inc && inc.__bodyTerm == "List" then
          split (
            prelude.imap0 (
              i: x:
              # A context-dependent member's target is known only per instance, where it is classified at
              # its position of the fired body.
              if dependent x then
                { kind = "deferred"; }
              else
                siteAt recAt false id false null [ i ] (declValue id v "include position ${toString i}" x)
            ) inc.items
          )
        else if dependent inc then
          wholeDeferred
        else
          split (
            sitesOf recAt false id false null [ ] (
              expectList (memberDoor id) "includes" (declValue id v "`includes`" inc)
            )
          );
      registered = builtins.mapAttrs declInfo (prelude.filterAttrs (_: isGuardLeaf) walkNodeData);
      declOf = registered // builtins.mapAttrs (id: g: declInfo id g.value) anonGuards;

      # A whole value's include sites: a node's, or an applied instance body's (`includeSitesOfInstance`).
      # `id` names the value in a refusal only. A guard leaf's are its declaration's members.
      sitesOfEntry = id: v: sitesOfEntryAt id id v;
      sitesOfEntryAt =
        id: parent: v:
        if isGuardLeaf v then
          (declInfo id v).sites
        else
          sitesOf recAt false id true parent [ ] (includesOfValue id v);

      # AN INSTANCE'S SITES, read through its `instantiates` edge: the declaration's members, with each
      # `deferred` one classified at its own position of the instance's fired `includes` (only that
      # element is forced), or the whole fired `includes` where the declaration is `whole`.
      instanceSites = a: instanceSitesFor (registered.${a} or declOf.${a}) a;
      placedSites = a: v: instanceSitesFor (declInfo a v) a;
      instanceSitesFor =
        d: a: entry:
        let
          key = entry.key or a;
        in
        if d.whole then
          sitesOf { } false key true key [ ] (includesOfValue key entry)
        else
          prelude.imap0 (
            i: s:
            if s.kind == "deferred" then
              siteAt { } false key true key [ i ] (builtins.elemAt (includesOfValue key entry) i)
            else
              s
          ) d.sites;

      # An inner part's sites: its whole fired `includes`, its declaration being the closure's.
      partSites = a: entry: sitesOf { } false a true a [ ] (includesOfValue a entry);
      # The sites of an instance some node is served the parts of: a part names the declaration it is
      # written in, whose further instances the holder's `nestedAt` lists. That one edge lists every part of
      # the instance, at any depth of its inline content, so the first part carries it and the others are
      # content that is no node, marked `part`: an edge per part would list every part once for each. Elsewhere a part
      # stays sealed.
      partedSites =
        a:
        let
          isPart = e: s: s.kind == "sealed" && e ? __part;
          insideOf = e: e.includes or includesDefault;
          holds = e: s: isPart e s || (s.kind == "content" && holders (insideOf e) s.sites != [ ]);
          holders =
            elems: sites:
            builtins.filter (i: holds (builtins.elemAt elems i) (builtins.elemAt sites i)) (
              builtins.genList (i: i) (builtins.length sites)
            );
          # `carries`: whether the instance's first part is in this list.
          go =
            carries: elems: sites:
            let
              first = if carries then builtins.head (holders elems sites) else null;
            in
            prelude.imap0 (
              i: s:
              let
                e = builtins.elemAt elems i;
              in
              if isPart e s then
                if i == first then
                  # a holder may name itself and hold a part as well: the part is no reference to it
                  {
                    kind = "local";
                    target = a;
                    part = true;
                  }
                else
                  {
                    kind = "content";
                    sites = [ ];
                    part = true;
                  }
              else if s.kind == "content" then
                s // { sites = go (i == first) (insideOf e) s.sites; }
              else
                s
            ) sites;
        in
        go true;

      walkSitesOf = builtins.listToAttrs (
        map (
          e:
          let
            id = idOf e.path;
          in
          {
            name = id;
            value = registered.${id}.sites or (sitesOfEntry id e.value);
          }
        ) entries
      );

      # ── THE ANONYMOUS DECLARATIONS (identity design §1, §2; ADR-0012: one node notion) ────────────
      #
      # Every inline content element reached from a walk node's `includes`, recursively through
      # content, is a node: it enters `nodeData`, `parentOf` (its declaring host or enclosing anonymous
      # node) and `includeSitesOf` like every node, and its site gains the `target` naming it. They are
      # enumerated by a TOTAL predicate that resolves no reference and catches a key or an element the
      # type refuses, so a refusal at a site stays at that site and `nodes` still reads.
      #
      # Three kinds of content are NOT nodes, and their sites stay target-less positions:
      #   * a NAMED element (a raw value with a positioned `name`). Its §2 site is the position of its
      #     `name`, which is not injective: one named value included twice, a factory applied twice,
      #     or one value from two modules give two declarations one site. Keying them is §2's class
      #     keying, its own unit; until it lands they are positions, and their nested content with them.
      #   * content at the depth budget or past it (identity design §4 row 1, "it stays lazy"): a
      #     cyclic literal is 256 nodes, and its sites refuse only for a reader descending past them.
      #   * a guard leaf's declaration members, whose content exists per instance
      #     (`includeSitesOfInstance`).
      isNamedContent =
        elem:
        builtins.isAttrs elem
        && builtins.isString (elem.key or null)
        && builtins.match ".*@[^/]*" elem.key != null;
      isContentElem =
        elem:
        let
          r = builtins.tryEval (isContentElem' elem);
        in
        r.success && r.value;
      isContentElem' =
        elem:
        builtins.isAttrs elem
        && (elem.__includeElement or false) != true
        # The two structural exceptions of `resolve`, in the same order (den-hoag-04woi).
        && !(
          !(
            elem ? __bodyTerm
            && elem ? key
            && elem ? id_hash
            && (elem.__guard or false) != true
            && builtins.isAttrs elem.__bodyTerm
            && (
              (elem.__bodyTerm ? key && elem.__bodyTerm ? id_hash && (elem.__bodyTerm.__guard or false) != true)
              || ((elem.__bodyTerm.__guard or false) == true && elem.__bodyTerm ? meta.loc)
            )
          )
          && T.isTerm elem
        )
        && !(
          !(elem ? id_hash && elem ? key && (elem.__guard or false) != true)
          && (elem.__keyRef or false) == true
        )
        && (
          if elem ? key then
            # A key the type refuses (a caller's forged write) is no node; its site refuses when read.
            let
              r = builtins.tryEval (
                builtins.isString elem.key
                && builtins.isList (elem.meta.aspect-chain or null)
                && isIncludeContent "" elem
                && (!(isNamedContent elem) || builtins.isAttrs (elem.meta.sighting or null))
              );
            in
            r.success && r.value
          else
            !(isGuardLeaf elem)
        );
      listOr = v: if builtins.isList v then v else [ ];
      # In a tree with a fault a list may hold the broken aspect by its value, and then it does not open, as its type reads
      # each element. It is refused to who reads that list (`includesOfValue`), and holds no content that others could share.
      listIn =
        v:
        if faulty && !(builtins.tryEval (builtins.seq (v.includes or null) true)).success then
          [ ]
        else
          listOr (v.includes or includesDefault);

      # ── NAMED CONTENT: one node per CLASS of sightings (identity design §2; Q5 "yes") ────────────
      #
      # A named element's §2 key is the position of its `name` and the name (the last segment of the
      # key the type wrote, `<name>@<line>:<column>:<file>`). The sightings at one §2 key are decided
      # same-or-distinct by the RUNG over their authored values (`meta.sighting.value`, P2): two exact
      # constructor outputs by gen-algebra's one `conservativeEq` (rung 1, C1's exact-name-set guard
      # in front), any other pair by Nix `==` (rung 2, R7). The classes are the connected components,
      # so they are order-free (C2). A class is ONE node: `@/includes/<§2 key>` when its §2 key holds
      # one class, and that plus its least inclusion site (rendered as one segment) when it holds
      # several. Content inside a class is keyed under the class (F10), so two sightings share it.
      s2Of = elem: prelude.last (builtins.filter builtins.isString (builtins.split "/" elem.key));
      # Every content sighting reached from a walk node, through content, by structure alone (no id):
      # `encl` is the nearest enclosing NAMED sighting and `rel` the index path below it. A named
      # sighting the rung identifies with one on its own path is a BACK EDGE (C3): an edge to that
      # class, never descended and never a site of it.
      staticNamed =
        elem:
        if isNamedContent elem then
          rec {
            named = true;
            s2 = s2Of elem;
            val = elem.meta.sighting.value;
            exact = isExactCtor val;
            # Built once per sighting: the join's index and `includeDigestsOf` read this one.
            digest = ownDigest' val;
          }
        else
          null;
      recsFrom = recsFromWith staticNamed false;
      # `structural`: the spine is decided by structure alone, never by the rung, so enumerating it
      # compares nothing (identity design §4 row 4's abort stays with the readers of its key). A back
      # edge is a value reached again inside itself, so its spine is infinite and meets the depth
      # budget, which then refuses by name; no back edge is left to decide. A function says it of the elements of a copy's list.
      recsFromWith =
        namedOf: structural: host: parentRec: encl: rel: ancestors: p: elems:
        builtins.concatLists (
          prelude.imap0 (
            i: elem:
            let
              q = p ++ [ i ];
              nm = namedOf elem;
              named = nm != null && nm.named;
              # `nm` rides whole, so a reader forces only the sighting field it reads.
              r = {
                inherit
                  host
                  elem
                  named
                  encl
                  nm
                  ;
                parent = parentRec;
                rel = rel ++ [ i ];
                pos = q;
                addr = builtins.toJSON [
                  host
                  q
                ];
                s2 = if named then nm.s2 else null;
                back =
                  named
                  && (
                    if structural == true then
                      false
                    else if structural == false then
                      builtins.any (a: a.s2 == r.s2 && same a r) ancestors
                    else
                      structural elem
                  );
              };
            in
            if !(isContentElem elem) then
              [ ]
            else if builtins.length q >= includeSitesMaxDepth then
              (
                if structural == true then
                  throw (includeSitesDepthRefusal host (prelude.concatStringsSep "." (map toString q)))
                else
                  [ ]
              )
            else
              [ r ]
              ++ (
                if r.back then
                  [ ]
                else
                  recsFromWith namedOf structural host r (if named then r else encl) (if named then [ ] else r.rel) (
                    if named then ancestors ++ [ r ] else ancestors
                  ) q (listIn elem)
              )
          ) elems
        );
      # Only the explicit class id needs the fleet. A presence test needs this declaration's own records.
      recordsOf = id: v: if isGuardLeaf v then [ ] else recsFrom id null null [ ] [ ] [ ] (listIn v);
      allRecs = builtins.concatMap (id: recordsOf id walkNodeData.${id}) walkNodes;
      localSites = builtins.mapAttrs (
        id: v:
        if isGuardLeaf v then
          registered.${id}.sites
        else
          sitesOf (static.recIndex (recordsOf id v)) false id true id [ ] (includesOfValue id v)
      ) walkNodeData;
      # The position and digest are local. Only target asks for the fleet's class representative.
      declarationSites =
        supplied: id: entry:
        let
          decorate =
            elems: sites:
            prelude.imap0 (
              i: site:
              if site.kind != "content" then
                site
              else
                let
                  elem = builtins.elemAt elems i;
                  named = staticNamed elem;
                in
                site
                // {
                  sites = decorate (elem.includes or [ ]) site.sites;
                  info =
                    if named == null then
                      { }
                    else
                      {
                        k2 = named.s2;
                        inherit (named) digest;
                        id = site.target;
                      };
                }
            ) sites;
        in
        if isGuardLeaf entry then
          (declInfo id entry).sites
        # a copy is asked for its own keys where it stands
        else if !supplied && faultAt ? ${id} then
          builtins.seq faultAt.${id} null
        else
          decorate (includesOfValue id entry) (
            sitesOf (
              if supplied then
                copiedIndex id (listOr (entry.includes or includesDefault))
              else
                static.recIndex (recordsOf id entry)
            ) false id true id [ ] (includesOfValue id entry)
          );
      # Carry a placed guard from the list that supplied its target, at the original ordinal.
      targetsIn =
        let
          go =
            pos: elems: sites:
            builtins.concatLists (
              prelude.imap0 (
                i: site:
                let
                  elem = builtins.elemAt elems i;
                  at = pos ++ [ i ];
                in
                if site.kind == "local" then
                  [
                    (
                      if site ? edited && builtins.seq site.edited false then
                        null
                      else if walkNodeData ? ${site.target} then
                        {
                          key = site.target;
                          pos = at;
                        }
                        // (if site ? given then { inherit (site) given sites; } else { })
                      else if isPlacedGuard elem && placedGuardId elem == site.target then
                        {
                          key = site.target;
                          guard = elem;
                          pos = at;
                          inherit site;
                        }
                      else
                        {
                          key = site.target;
                          pos = at;
                        }
                    )
                  ]
                else if site.kind == "content" then
                  go at (elem.includes or [ ]) site.sites
                else
                  [ ]
              ) sites
            );
        in
        go [ ];
      localTargets = builtins.mapAttrs (
        id: v: targetsIn (v.includes or [ ]) localSites.${id}
      ) walkNodeData;
      # Connected components of the rung over one §2 key's sightings: order-free by construction.
      componentsOf = builtins.foldl' (
        cs: r:
        let
          split = builtins.partition (c: builtins.any (m: same m r) c) cs;
        in
        split.wrong ++ [ (builtins.concatLists split.right ++ [ r ]) ]
      ) [ ];
      relPath =
        r:
        render (
          builtins.concatMap (i: [
            "includes"
            (toString i)
          ]) r.rel
        );
      # THE CLASSES over a set of sightings, staged (ADR-0016 r7; ADR-0033). `prior` is a strictly
      # earlier stratum's classes, frozen: a sighting the rung identifies with a member of one of them
      # JOINS it (the least such id) and keys nothing, and only the rest form new components here, so
      # no earlier id moves. The static tree's classes have no prior; an applied body's are classed over
      # the instance relation with the static classes as their prior.
      #
      # A DECLARED RESIDUE (ADR-0025 item 1; ADR-0034's quotient paragraph), retiring when store
      # dependencies become graph edges (den-hoag-gkrtw): the rung is Nix `==`, which ignores string
      # context, so a class collapsing `==`-equal sightings that differ in context keeps ONE sighting's
      # context, not their union.
      # `applied`: null on the static stratum; on the applied one, a map over each vertex's own records
      # (`perVertex`) and
      # the declaration node a sighting's value was declared at (`declNodeOf`).
      classing =
        applied: prior: recs:
        let
          joinFor =
            r:
            if prior == null then
              null
            else
              let
                # Only a sighting the mint takes joins a static class: content the mint refuses is keyed per
                # instance whatever is declared statically (owner 2026-10-31, P2-b). The join is decided per
                # member, never by the class's regime: a minted sighting is compared only with the static
                # classes one of whose members mints its digest (`digestIxAt`), whatever the class's other
                # members are (owner 2026-11-05, arm (D)), so the join is one lookup however many static
                # classes sit at the key. A DECLARED PRICE (ADR-0025 item 1, P1's residue): wherever a static
                # class sits at a sighting's key, the join reads the sighting's digest and every static
                # member's at that key.
                d = digestOf r;
                # Whether a static sighting sits at the key is asked of the key alone, so a sighting the mint
                # refuses, and one at a key no static sighting shares, builds no static class.
                cands =
                  if !(prior.classesAt ? ${r.s2}) || d == null then [ ] else prior.digestIxAt.${r.s2}.${d} or [ ];
                hits = builtins.filter (
                  k: builtins.any (m: same m r) (builtins.elemAt prior.classesAt.${r.s2} k)
                ) cands;
                ids = map (builtins.elemAt prior.classIds.${r.s2}) hits;
              in
              if ids == [ ] then null else builtins.head (builtins.sort builtins.lessThan ids);
          namedRecs = builtins.filter (r: r.named) recs;
          # The join is decided per §2 key, inside that key's group, so a reader forces the joins at
          # its own keys only. With no prior nothing joins, so the static stratum reads no join term here,
          # in `classIds` or in `classIdOf`.
          classesAt = builtins.mapAttrs (
            if prior == null then
              (_: componentsOf)
            else
              (_: rs: componentsOf (builtins.filter (r: joinFor r == null) rs))
          ) (builtins.groupBy (r: r.s2) namedRecs);
          # Each member's digest, per class (null where the mint refuses the member).
          digestsAt = builtins.mapAttrs (_: map (map (m: m.nm.digest))) classesAt;
          # Per §2 key, every class indexed by each digest its members mint (so OQ8's `==`-equal pair with
          # two digests is reached from either), read only by a later stratum's join.
          digestIxAt = builtins.mapAttrs (
            s2: cs:
            builtins.mapAttrs (_: es: prelude.unique (map (e: e.k) es)) (
              builtins.groupBy (e: e.d) (
                builtins.concatMap (
                  k:
                  builtins.concatMap (d: if d == null then [ ] else [ { inherit k d; } ]) (
                    builtins.elemAt digestsAt.${s2} k
                  )
                ) (builtins.genList (k: k) (builtins.length cs))
              )
            )
          ) classesAt;
          # Per §2 key, so a reader decides only the keys its own sightings sit at.
          classIx = builtins.mapAttrs (
            _: cs:
            builtins.listToAttrs (
              builtins.concatLists (
                prelude.imap0 (
                  k: c:
                  map (m: {
                    name = m.addr;
                    value = k;
                  }) c
                ) cs
              )
            )
          ) classesAt;
          # A sighting's inclusion site. On the applied stratum, its root path, the instance-relative
          # address `<iid>/includes/<i>…`, inside a named value too (identity design §2 C3, amended for
          # the applied stratum): a class key never embeds another, and the site reads no ancestor's
          # `name`. Statically, the declaration address the type wrote, or, inside a class, the class
          # and the index path below it (C3: well-founded, since `encl` strictly encloses).
          siteOfRec =
            r:
            if prior != null then
              "${r.host}/${relPath (r // { rel = r.pos; })}"
            else if r.encl != null then
              "${classIdOf r.encl}/${relPath r}"
            else if r.elem ? meta.sighting then
              qualify r.elem.meta.sighting.site
            else
              "${parentIdOf r}/includes/${toString (prelude.last r.pos)}";
          leastOf =
            c: builtins.head (builtins.sort (a: b: siteOfRec a < siteOfRec b) (builtins.filter (m: !m.back) c));
          # One id per class, computed once and shared by every sighting's lookup. The bare §2 key is
          # the class's exactly when it is the only class at that key across the strata.
          classIds = builtins.mapAttrs (
            s2: cs:
            let
              base = qualify "@/includes/${s2}";
            in
            if
              (
                if prior == null then
                  builtins.length cs == 1
                else
                  builtins.length cs + builtins.length (prior.classesAt.${s2} or [ ]) == 1
              )
            then
              [ base ]
            else
              map (c: "${base}/${escape (siteOfRec (leastOf c))}") cs
          ) classesAt;
          classIdOf =
            r:
            if prior == null then builtins.elemAt classIds.${r.s2} classIx.${r.s2}.${r.addr} else appliedIdOf r;
          # AN APPLIED SIGHTING'S CLASS IS KEYED BY ITS CONTENT, through the one mint (ADR-0034), where
          # the mint takes it: `<key>/<aspect-content digest>`, which carries no `%2F` and so is never a
          # site's form. Two sightings mint one digest exactly when `==` identifies them, so the id is the
          # class's whichever host reads it, and it is a function of the reader's own sighting alone: one
          # host's ids read no other host's sightings, and a key of n distinct values costs n digests and
          # no pair. A sighting the mint takes, which the rung identifies with a static class every member
          # of which the mint takes, joins it (`joinFor`; that key's static classes only). The
          # digest is bound at the content's DECLARATION: a sighting `==` to its instance's declared value
          # (Nix's pointer shortcut where the fired value is the declared one, a structural comparison
          # elsewhere) reads the digest built once on the declaration, so a value every host fires is
          # digested once, not per host.
          # WHAT THE MINT CANNOT TAKE (a lambda, a path, a derivation, past its bounds; ADR-0034's sealed
          # limb, which decides by comparison) IS KEYED PER INSTANCE (owner 2026-10-31, den-hoag-sfkyy
          # P2-b): its class is the rung's component among its own vertex's refused sightings at its key,
          # its id that component's least site, which is instance-relative. Minted and refused sightings
          # never share a class (owner 2026-10-31, OQ7's fourth arm).
          # A DECLARED PRICE (ADR-0025 item 1, P1's residue): a digest reads the value up to the mint's
          # first refusal, so an `abort` there that no comparison would reach aborts the readers that force
          # a digest: a reader of the value's id; a receiver deduplicating it beside a second sighting at its
          # key (applied, or a static named class); and a receiver of a value fired at a key holding a static
          # class, where any content at that key, applied or static, holds such a leaf (`joinFor`). A
          # receiver holding a value alone at a key no static class shares reads its `info` and is served
          # without its digest.
          ownDigest = ownDigest';
          digestOf =
            r:
            let
              n = applied.declNodeOf r;
            in
            if n != null && n.v == r.nm.val then n.d else ownDigest r.nm.val;
          # A sighting the mint refuses joins no static class, so it goes to its vertex's own components before
          # the join is asked: the join reads which static sightings sit at the key, which opens every aspect's
          # includes, listed by a host or not.
          appliedIdOf =
            r:
            let
              d = digestOf r;
              j = joinFor r;
            in
            if d == null then
              localIdOf r
            else if j != null then
              j
            else
              "${qualify "@/includes/${r.s2}"}/${escape d}";
          componentId = s2: c: "${qualify "@/includes/${s2}"}/${escape (siteOfRec (leastOf c))}";
          # THE COMPONENTS OF A VERTEX'S REFUSED SIGHTINGS, built once for each vertex, `name` position and §2
          # key, and each sighting's id read off its own by address. Lazy at every level: a reader of one key
          # reads no `name` at another position and builds no other key's components. A sighting the mint
          # refuses joins no static class (`joinFor`), so the mint alone says which sightings these are.
          localIds = applied.perVertex (
            own:
            builtins.mapAttrs (
              _: atPos:
              builtins.mapAttrs (
                s2: cs:
                builtins.listToAttrs (
                  builtins.concatMap (
                    c:
                    let
                      id = componentId s2 c;
                    in
                    map (m: {
                      name = m.addr;
                      value = id;
                    }) c
                  ) (componentsOf (builtins.filter (c: digestOf c == null) cs))
                )
              ) (builtins.groupBy (c: c.s2) (builtins.filter (c: c.named) atPos))
            ) (builtins.groupBy (c: c.nm.pk or "") own)
          );
          localIdOf = r: localIds.${r.host}.${r.nm.pk or ""}.${r.s2}.${r.addr} or (componentId r.s2 [ r ]);
          parentIdOf = r: if r.parent == null then r.host else idOfRec r.parent;
          idOfRec =
            r:
            if r.named then
              classIdOf r
            else if r.encl == null then
              contentId (parentIdOf r) r.pos r.elem
            else
              "${classIdOf r.encl}/${relPath r}";
          recInfo = r: {
            id = idOfRec r;
            # The §2 key, read only by a reader asking whether two sightings could meet.
            k2 = if r.named then r.s2 else null;
            # Whether it joins a static class: the digest lookup, then the rung, where a static class sits at
            # its key; nothing is read where none does.
            joined = r.named && joinFor r != null;
            # The digest `id` is decided by, null where the mint refuses the value.
            digest = if r.named then digestOf r else null;
          };
          recIndex =
            rs:
            builtins.listToAttrs (
              map (r: {
                name = r.addr;
                # The static stratum publishes no `info`, so its entry is the id alone.
                value = if prior == null then { id = idOfRec r; } else recInfo r;
              }) rs
            );
          recAt = recIndex recs;
          # Per host, so a reader forces only its own sightings' ids and the classes at their keys.
          recAtOf = builtins.mapAttrs (_: recIndex) (builtins.groupBy (r: r.host) recs);
        in
        {
          inherit
            classesAt
            digestIxAt
            classIds
            classIdOf
            parentIdOf
            idOfRec
            leastOf
            recAt
            recAtOf
            recIndex
            recInfo
            ;
        };
      static = classing null null allRecs;
      inherit (static)
        classesAt
        classIdOf
        parentIdOf
        idOfRec
        leastOf
        recAt
        ;

      # ── NAMED CONTENT IN AN APPLIED BODY (den-hoag-named-include-instance-bodies-sfkyy) ──────────
      #
      # An instance's fired body is data the aspect type never merged, so a named value in it carries
      # no stamp: its §2 key is read off the value (`namedSegment`, the type's own writer) and its
      # operand is the value itself. Its class id is a function of its own sighting (`appliedIdOf`): a
      # static class it joins, its content digest, or a class within its own vertex, so one host's ids
      # read no other vertex's sightings. The relation is minted from this tree's static facts, so the
      # static classes are the frozen prior (`classing`): one class spans static and applied sightings,
      # and no static id depends on an instance. A vertex whose `includes` refuses is
      # skipped here and refuses where it is read.
      # A candidate is keyed by its `name`'s position (`pk`, `builtins.unsafeGetAttrPos`, which forces no
      # value) before its `name` is read (`named`, `s2`): a §2 key is the name AND its position, so a
      # candidate at another position is never at the reader's key, whatever its `name` evaluates to. A
      # `name` whose read refuses names nothing, as a position-less one (F14), so its sighting is keyed
      # under the instance.
      posKeyOf =
        v:
        let
          pos = if builtins.isAttrs v then builtins.unsafeGetAttrPos "name" v else null;
        in
        if pos == null then null else "${toString pos.line}:${toString pos.column}:${pos.file}";
      namePosOf = v: builtins.isAttrs v && builtins.unsafeGetAttrPos "name" v != null;
      appliedNamed =
        elem:
        if isNamedContent elem then
          let
            pk = posKeyOf elem.meta.sighting.value;
          in
          if pk == null then null else staticNamed elem // { inherit pk; }
        else if builtins.isAttrs elem && !(elem ? key) then
          let
            pk = posKeyOf elem;
            seg = builtins.tryEval (namedSegment elem);
          in
          if pk == null then
            null
          else
            {
              inherit pk;
              named = seg.success && seg.value != null;
              s2 = escape seg.value;
              val = elem;
              exact = isExactCtor elem;
            }
        else
          null;
      # One vertex's applied sightings; a vertex whose `includes` refuses contributes none.
      appliedRecsOf =
        vertices: iid:
        let
          e = vertices.${iid}.entry or null;
          l = listOr (e.includes or includesDefault);
          recs = recsFromWith appliedNamed true iid null null [ ] [ ] [ ] l;
          # What `classing` forces of a vertex, at any depth: its record spine, addresses and `name`
          # positions; a `name` itself is read only by the readers of its position.
          # A body with no `name` position at any depth contributes no sighting, so it is never walked
          # into records.
          ok = builtins.tryEval (
            hasNamePos 1 l
            && builtins.deepSeq (map (r: [
              r.addr
              (r.nm.pk or null)
            ]) recs) true
          );
        in
        if !(builtins.isAttrs e) || isGuardLeaf e || !ok.success || !ok.value then [ ] else recs;
      # Whether a body holds a `name` POSITION at any content depth (an over-approximation of a
      # candidate: it reads no `name`), walking the spine the record walk would, under the same depth
      # budget. A body with none contributes no applied sighting, so it is never walked into records.
      hasNamePos =
        d: elems:
        builtins.any (
          e:
          isContentElem e
          && (
            if d >= includeSitesMaxDepth then
              throw "gen-aspects: include depth budget"
            else
              namePosOf (if isNamedContent e then e.meta.sighting.value else e)
              || hasNamePos (d + 1) (listOr (e.includes or includesDefault))
          )
        ) elems;
      # `localOf`: a vertex's own records, as its reader holds them, so they are walked once per vertex.
      appliedClassing =
        vertices: instantiates: localOf:
        classing {
          perVertex = f: builtins.mapAttrs (iid: _: f (localOf iid)) vertices;
          declNodeOf =
            r:
            let
              t = declTreeOf.${builtins.head (instantiates.${r.host} or [ "" ])} or null;
              step = ns: i: if ns == null || i >= builtins.length ns then null else builtins.elemAt ns i;
              n0 = step t (builtins.head r.pos);
            in
            builtins.foldl' (n: i: if n == null then null else step n.kids i) n0 (builtins.tail r.pos);
        } static (builtins.concatMap (appliedRecsOf vertices) (builtins.attrNames vertices));
      # A guard declaration's include members as declared, each a lazy node carrying the value a
      # sighting reads (`v`), its digest (`d`), built once, and its own members (`kids`); null where a
      # member is context-dependent (its value exists per instance) or the declaration has no plain
      # member list. Nothing is forced until an applied sighting at that position is classed.
      declTreeOf = builtins.mapAttrs (
        a: v:
        let
          b = v.body or null;
          inc = b.attrs.includes or null;
          node = e: rec {
            v = if isNamedContent e then e.meta.sighting.value else e;
            d = ownDigest' v;
            kids = map node (listOr (e.includes or includesDefault));
          };
          items =
            if v ? fragments || !(T.isTerm b) || b.__bodyTerm != "Attrs" || inc == null then
              null
            else if T.isTerm inc && inc.__bodyTerm == "List" then
              map (x: if dependent x then null else node (declValue a v "" x)) inc.items
            else if dependent inc then
              null
            else
              let
                l = builtins.tryEval (declValue a v "" inc);
              in
              if l.success && builtins.isList l.value then map node l.value else null;
        in
        items
      ) (prelude.filterAttrs (_: isGuardLeaf) walkNodeData);
      sitesOfInstances =
        vertices: instantiates:
        let
          # Per vertex, from its own sightings, so one host's sites read no other vertex's.
          inherit (appliedClassing vertices instantiates (iid: ixOf.${iid}.__recs or [ ])) recInfo;
          # Per vertex, its sightings by position (unique within a vertex), built only when looked up.
          # A record with no `name` position at or above it is keyed by its position under its vertex, which the
          # site walk derives itself (`contentId`), so it is not indexed.
          ixOf = builtins.mapAttrs (iid: _: rec {
            __recs = appliedRecsOf vertices iid;
            __atPos = builtins.listToAttrs (
              map (r: {
                name = builtins.toJSON r.pos;
                value = recInfo r;
              }) (builtins.filter (r: (r.nm.pk or null) != null || pkAbove r) __recs)
            );
          }) vertices;
          # By `name` POSITION only, so the filter reads no `name`.
          pkAbove = r: r.parent != null && ((r.parent.nm.pk or null) != null || pkAbove r.parent);
        in
        iid: entry:
        if isGuardLeaf entry then
          (declInfo iid entry).sites
        else
          let
            id = entry.key or "<entry>";
          in
          if vertices ? ${iid} && vertices.${iid} ? parts then
            partedSites (builtins.head instantiates.${iid}) (includesOfValue id entry) (
              sitesOf (ixOf.${iid} or { }) true id true iid [ ] (includesOfValue id entry)
            )
          else
            sitesOf (ixOf.${iid} or { }) true id true iid [ ] (includesOfValue id entry);
      unnamedEntries = map (r: {
        name = idOfRec r;
        value = {
          inherit (r) host pos;
          parent = parentIdOf r;
          # Refused where it is read, as at `resolve`: a key-less element the type never stamped.
          value =
            if !(r.elem ? key) && r.elem ? id then
              throw "${includesDoor r.host (prelude.concatStringsSep "." (map toString r.pos))}: an include element writes `id', which is reserved on an include element: an include element is never keyed by an `id' it writes. Declare the node as an aspect and include it, or remove the definition."
            else
              r.elem;
          inClass = r.encl != null;
        };
      }) (builtins.filter (r: !r.named) allRecs);
      classEntries = builtins.concatLists (
        builtins.attrValues (
          builtins.mapAttrs (
            _: cs:
            map (
              c:
              let
                rep = leastOf c;
              in
              {
                name = classIdOf rep;
                value = {
                  inherit (rep) host pos;
                  parent = null;
                  value = rep.elem;
                  inClass = false;
                };
              }
            ) cs
          ) classesAt
        )
      );
      anonList = unnamedEntries ++ classEntries;
      # The backstop: `listToAttrs` keeps the first of two equal names silently. Content inside a
      # class is enumerated once per sighting of it and renders one id by construction, so those
      # repeats are one declaration; any other repeat is a refusal by name, never a substitution.
      anon0 = builtins.listToAttrs anonList;
      byName = builtins.groupBy (x: x.name) anonList;
      anon =
        if
          builtins.all (
            n: builtins.length byName.${n} == 1 || builtins.all (x: x.value.inClass) byName.${n}
          ) (builtins.attrNames byName)
        then
          anon0
        else
          throw (anonymousDuplicateRefusal anonList);
      includeSitesOf =
        walkSitesOf
        // builtins.mapAttrs (
          t: a:
          sitesOf recAt false a.host true t a.pos (
            expectList (includesDoor a.host (prelude.concatStringsSep "." (map toString a.pos))) "includes" (
              a.value.includes or includesDefault
            )
          )
        ) anon
        // builtins.mapAttrs (id: _: declOf.${id}.sites) anonGuards;

      # `includeDigestsOf.<declaring node>.<toJSON position>`: each named include value's own content
      # digest, null where the mint refuses it, by the place it is WRITTEN (its class is a closure over
      # the tree, so a class names no one digest). Beside `includeSitesOf`, never inside its records:
      # reading a digest opens the value, so only a reader that asks for one opens it.
      includeDigestsOf = builtins.mapAttrs (
        _: rs:
        builtins.listToAttrs (
          map (r: {
            name = builtins.toJSON r.pos;
            value = r.nm.digest;
          }) rs
        )
      ) (builtins.groupBy (r: r.host) (builtins.filter (r: r.named) allRecs));

      # The top-level sites with their positions, which is what each projection selects over.
      topSites =
        kinds: id:
        builtins.filter (x: builtins.elem x.s.kind kinds) (
          prelude.imap0 (i: s: { inherit i s; }) includeSitesOf.${id}
        );
      project = f: builtins.mapAttrs (id: _: f id) includeSitesOf;

      # A content site is an edge exactly when it names its node; a target-less one (named, past the
      # budget, or a declaration member) is a position, published in `unresolvedIncludesOf`.
      targetedSites =
        id: builtins.filter (x: x.s.kind == "local" || x.s ? target) (topSites [ "local" "content" ] id);
      includesOf = project (id: map (x: x.s.target) (targetedSites id));

      # THE REFERENCES THIS LIBRARY COULD NOT CHECK, published apart from the ones it could. A
      # foreign keyRef names a node in a fixpoint gen-aspects does not hold, so its target is not a
      # node here and never becomes one; left in `includesOf` it is an UNCHECKED edge spelled
      # exactly like a checked one, and a consumer unioning edge targets into a node set widens the
      # graph past the membership predicate on a value nothing refused. The reference is published
      # in the declaration's own `{ origin; path; key; }` shape rather than rendered to a string:
      # a rendering has to be re-split downstream to recover the qualifier, and that re-split is a
      # second source for a fact the declaration already stated.
      foreignIncludesOf = project (id: map (x: x.s.ref) (topSites [ "foreign" ] id));

      # The declared include positions that name no node, PUBLISHED rather than dropped: an aspect's
      # inline include content is a fact the substrate holds, and a relation that simply omitted it
      # would be the "something vanishes and nothing says so" shape this whole design exists to
      # retire. Positions rather than elements, so reading the relation forces no element body.
      # Declared elements resolve to sites and have no node reference to resolve.
      unresolvedIncludesOf = project (
        id:
        map (x: x.i) (
          builtins.filter (x: x.s.kind != "content" || !(x.s ? target)) (
            topSites [
              "content"
              "sealed"
              "deferred"
            ] id
          )
        )
      );

      # THE KEY → ID RELATION: the local key a member is named by (what a bare-string include
      # spells) to its origin-qualified node id. A consumer resolving a member by name reads it here
      # instead of re-rendering `origin ++ [ key ]`, which would be a second source for the id.
      # A tree edge's position is a key a member is named by too, and it names the edge's target.
      # Every route that resolves a member by key reads this, `instancesFor` included.
      nodeIdOf =
        builtins.mapAttrs (k: _: qualify k) localNodes
        // builtins.mapAttrs (_: t: qualify (render t)) edgeTargetOf;

      # THE DELIVERY RELATION (den-hoag-ouuwg): does a node's SUBTREE deliver? A node delivers when it
      # carries content on a DECLARED class key (`keyCategory` + `hasClassContent`, ADR-0028's Rider:
      # declared content, never shape), a non-empty `includes`, or a guard leaf (opaque until
      # discharged, so it may deliver), or when a child delivers. Total over `nodes`. `graphFacts`
      # forces `deadNested`, and through it the entry of every nested node, when its record is forced
      # (below); `graphCore`'s other reader, `instancesFor`, never reads either and pays nothing.
      childrenOf = builtins.groupBy (id: parentOf.${id}) (
        builtins.filter (id: parentOf.${id} != null) nodes
      );
      ownDelivers =
        v:
        isGuardLeaf v
        || (v.includes or includesDefault) != [ ]
        || builtins.any (k: catOf k == "class" && hasClassContent v.${k}) (builtins.attrNames v);
      # What stands at a key that did not open may deliver: who asks whether its owner delivers gets the key's own error.
      # The owner is a top-level aspect (`walk.nix`), so the lint over the nested ones never asks it.
      deliversOf = builtins.mapAttrs (
        id: v:
        ownDelivers v
        || builtins.any (c: deliversOf.${c}) (childrenOf.${id} or [ ])
        || faultAt ? ${id} && builtins.seq faultAt.${id} true
      ) nodeData;
      # The dead-nested view (ADR-0012 clause 2: a view has a name and a defining query): the nested
      # aspects whose subtree delivers nothing.
      deadNested = builtins.filter (id: parentOf.${id} != null && !deliversOf.${id}) walkNodes;
      # The placed guards' ids, as a set.
      placedGuards = builtins.mapAttrs (_: _: true) anonGuards;
      # THE REGISTRY VIEW (G6): the walk's node entries keyed by their container-relative walk key, over
      # the cnf-aware walk (`walked`: `walkSkipping` over `includes` and the declared keys), so a
      # declared value is never read as a node, and neither it nor an `includes` list is forced. It is
      # `localNodes`, the registry the include references resolve against: one walk, one registry, read
      # two ways (here, and `references` above). Its spine forces the walk only; no entry value is
      # forced. An attrset, so it carries no walk order.
      registry = localNodes;
      used = sitesOf: if faulty then forWhoUses sitesOf else sitesOf;
      inspected = {
        inherit
          registry
          references
          nodes
          parentOf
          placedGuards
          includeSitesOf
          includeDigestsOf
          includesOf
          foreignIncludesOf
          unresolvedIncludesOf
          nodeIdOf
          nodeData
          deliversOf
          deadNested
          treeEdgesOf
          ;
      };
    in
    {
      inherit inspected;
      # What delivery and the instance relation read: `inspected`, with the demand of who uses an aspect.
      # The list of all nodes is no demand of theirs, and beside an aspect that did not open there is none.
      facts =
        if !faulty then
          inspected
        else
          inspected
          // {
            includeSitesOf = forWhoUses includeSitesOf;
          }
          // (
            if unopenedEdges == [ ] then
              { }
            else
              builtins.mapAttrs (_: _: (builtins.head unopenedEdges).edge.target) {
                nodes = null;
                deadNested = null;
              }
              # what an aspect that did not open includes is unknown, and an empty list would say that it includes nothing
              // builtins.mapAttrs (_: builtins.mapAttrs (id: v: unopenedAt.${id} or v)) {
                inherit includesOf foreignIncludesOf unresolvedIncludesOf;
              }
          );
      inherit
        unknownIds
        unopenedEdges
        treeEdgeOf
        walkNodeData
        declarationSites
        suppliedSites
        guardSays
        guardFields
        writtenElem
        copiedElem
        lookOf
        targetsIn
        sitesOfEntry
        sitesOfEntryAt
        instanceSites
        placedSites
        partSites
        sitesOfInstances
        cutKeys
        cutsOf
        ;
      localSites = used localSites;
      localTargets = used localTargets;
      walkSitesOf = used walkSitesOf;
    };

  # THE DEAD NESTED ASPECTS THE WARNING SAYS: the view less the nodes the caller DECLARED intended
  # by listing their node ID in `cnf.freeformKeys`. A placeholder is an empty nested aspect, and a
  # misspelt class key with no datum below it is the same value at the same kind of position, so no
  # shape of the subtree separates them; only a declaration does. The declaration names the node
  # (its origin-qualified walk key, the id `graphFacts` publishes), never its spelling: a spelling
  # also names every same-named stray elsewhere (identity is not a spelling, ADR-0034), and an entry
  # holding an id carries a `/`, which an ordinary attribute name does not, so it exempts no such name
  # at the closed-key gate that reads the same list. The id, not an ancestor's: a typo below a listed placeholder is
  # still said. The view itself is untouched (ADR-0012 clause 2: it is the filter over `deliversOf`).
  warnedDeadNested =
    cnf: facts: builtins.filter (id: !(builtins.elem id cnf.freeformKeys)) facts.deadNested;

  deadNestedWarning =
    ids:
    "gen-aspects: nested aspect(s) ${
      prelude.concatStringsSep ", " (map (id: "`${id}`") ids)
    } deliver nothing (no declared class content, no includes, no delivering child). A misspelt "
    + "class key is corrected at its spelling. Intended placeholder taxonomy is declared by listing "
    + "its node id in `freeformKeys`, which silences this message for that node. A node id carries "
    + "the `providerPrefix` of the cnf the facts are read with (`acme/hemline/facing`): list the ids "
    + "of that cnf.";

  # A non-empty warned subset of the dead-nested view is SAID, not only published (ADR-0025 item 1):
  # the record warns once each time it is forced, so every reader of `graphFacts` sees it.
  # `flatten` and `instancesFor` do not read this record and do not warn. The `warn` is a parameter
  # so the CI can hand it a recorder: a real `builtins.warn` is a stderr effect nothing in a pure
  # cell can read, and the line that chooses WHAT to say is the fix.
  sayDeadNested =
    warn': cnf: facts:
    let
      said = warnedDeadNested cnf facts;
    in
    if said == [ ] then facts else warn' (deadNestedWarning said) facts;

  # A key that did not open is SAID (ADR-0025 item 1): the graph lacks it without claiming that no aspect stands there.
  unknownWarning =
    ids:
    "gen-aspects: ${
      prelude.concatStringsSep ", " (map (id: "`${id}`") ids)
    } can't be evaluated, so it is unknown whether a nested aspect stands there. The graph goes on without it, and "
    + "`treeEdgesOf` of its owner lists it as `unknown`. Reading the key gives its own error.";

  # An aspect that did not open may hold any nested aspect and include any other, so there is no answer about the whole
  # graph: each fact is refused with the aspect's own error. What is known without it stands under `partial.known`, where
  # an absence proves nothing, and `partial.because` is the edge of each such aspect.
  unopenedWarning =
    ids:
    "gen-aspects: ${
      prelude.concatStringsSep ", " (map (id: "`${id}`") ids)
    } can't be evaluated, so what it holds and includes is unknown. The facts of this graph are refused with its error; "
    + "`partial.known` has what is known without it, and `partial.because` names it.";

  # The explicit read of the whole graph says it. Delivery says nothing: who uses the aspect is refused, and for who does
  # not there is nothing to say.
  graphFacts = cnfDoor prelude "gen-aspects.graphFacts" (
    cnf: aspects:
    let
      core = graphCore false cnf aspects;
      known = sayDeadNested warn cnf core.inspected;
      because = map core.treeEdgeOf core.unopenedEdges;
      partial = { inherit known because; };
      said = if core.unknownIds == [ ] then known else warn (unknownWarning core.unknownIds) known;
    in
    if because == [ ] then
      said // { inherit partial; }
    else
      warn (unopenedWarning (map (e: e.at) because)) (
        builtins.mapAttrs (_: _: (builtins.head because).target) said // { inherit partial; }
      )
  );

  # `sameCopy a b`: are two sightings of one named value the same, by the comparison its classes
  # are made of? Each is `{ elem; applied; digest; }`: the include element, whether an applied body holds
  # it, and its digest as published (`includeDigestsOf`,
  # or an applied site's `info.digest`). Two static ones by the rung; where either is applied, by the mint's digest too, as a join is.
  # A reader holding several sightings of one class (gen-delivery) compares its own by this, since a
  # class is a closure over the whole tree's.
  sameCopy =
    a: b:
    let
      valueOf = s: s.elem.meta.sighting.value or s.elem;
      nm = v: {
        nm = {
          val = v;
          exact = isExactCtor v;
        };
      };
    in
    (!(a.applied || b.applied) || (a.digest != null && a.digest == b.digest))
    && same (nm (valueOf a)) (nm (valueOf b));

  # `includeSitesOfInstance cnf aspects instances iid` → the include sites of the vertex `iid` of the
  # instance relation `instances` (`instancesFor`'s), by the classification `graphFacts` publishes as
  # `includeSitesOf`; the vertex's entry is read here, and a vertex with none has no sites. Its
  # anonymous content is keyed under the instance: each content site's `target` is
  # `<iid>/includes/<i>`, recursively, an identifier and no mint (identity design §3; 7gp66 OQ4 (b′)).
  # A named value's `target` is its class, keyed by its own sighting (`classing`). Partially applied to
  # `cnf`, `aspects` and `instances`, the registry and the per-vertex indexes are built once.
  #
  # `siteModeDoor name body`: a cnf door that gen-delivery can ask for the copies as well, by a mark on what it hands. The
  # mark is no key of a cnf and is gone before one is made. `true` gives each include of an edited copy its element and
  # sites, `"cuts"` its refusal, and a door without the mark says nothing of copies.
  siteModeDoor =
    name: body:
    let
      public = cnfDoor prelude name (body false);
    in
    public
    // {
      __functor =
        _: handed:
        if builtins.isAttrs handed && handed ? __suppliedSites then
          cnfDoor prelude name (body handed.__suppliedSites) (removeAttrs handed [ "__suppliedSites" ])
        else
          public handed;
    };

  includeSitesOfInstance = siteModeDoor "gen-aspects.includeSitesOfInstance" (
    withSupplied: cnf: aspects: instances:
    let
      core = graphCore withSupplied cnf aspects;
      at = core.sitesOfInstances (instances.vertices or { }) (instances.instantiates or { });
    in
    if !(builtins.isAttrs instances) then
      throw "gen-aspects.includeSitesOfInstance: takes the instance relation (`instancesFor`'s) before the instance id, `includeSitesOfInstance cnf aspects instances iid`, not a ${builtins.typeOf instances}."
    else
      iid:
      let
        e = instances.vertices.${iid}.entry or { };
      in
      if !(builtins.isAttrs e) then
        [ ]
      else if
        !(instances ? instantiates)
        && instances ? vertices.${iid}.entry
        && core.walkNodeData ? ${iid}
        && (e ? meta.loc || e ? key)
      then
        # `supplied`: gen-delivery says of a vertex that it is a copy of this aspect, not its own value
        core.declarationSites (instances.vertices.${iid}.supplied or false) iid e
      else
        at iid e
  );

}
