# gen-aspects — ported to the pure-gen stack (gen-prelude + gen-merge), bypassing nixpkgs.
#   prelude : gen-prelude.lib (pure utility base)
#   merge   : gen-merge.lib (evalModuleTree + structural types + mkOption/mkMerge/… ; the lib.types
#             + lib.evalModules replacement — leaf checkers come from gen-types via merge.types)
#   schema  : the (ported, pure) gen-schema.lib — mkAspectSchema wraps aspectType for its
#             kind-level infrastructure.
# The grammar (types.nix) produces the aspect node set WITHOUT evalModules; nixpkgs.lib-free.
{
  prelude,
  merge,
  schema,
  identity,
  algebra,
}:
let
  # The one first-order term algebra, minted by the ecosystem's one formula (den-hoag-lwbb1).
  T = algebra.term identity.hashIdentity;
  # The option names the module engine owns in every aspect's option tree, as the engine publishes
  # them for the shape the aspect type IS: a freeform `merge.submodule` (`aspectSubmoduleAt`), whose
  # tree holds `_module` and `_freeformOptions` beside the declared options. The cnf door refuses a
  # keySemantics key naming one (den-hoag-jbddy). Plain data: no submodule is evaluated to read it.
  engineOptionNames = merge.engineOptionNames.freeformSubmodule;
  cnfDoor = cnfModule.cnfDoor engineOptionNames;
  types = import ./types.nix {
    inherit
      cnfDoor
      prelude
      merge
      schema
      T
      ;
    inherit (identity) hashIdentity;
    inherit (algebra) identityOf isExact sealedCollisionEq;
  };
  # ★ RENAMED FROM `identity` TO AVOID SHADOWING THE INJECTED MINT. gen-identity arrives as
  # `identity` on the ecosystem's convention — the library name minus `gen-`, as prelude, merge
  # and schema all do — and a file-local binding of the same name silently captured it for the
  # whole `let` body. The parameter is interface and the let-binding is private, so the private
  # one yields. This module is gen-aspects' own aspect-KEY derivation (paths, keys, guard keys),
  # which is a different concern from the mint and now reads as one.
  aspectIdentity = import ./identity.nix {
    inherit prelude;
    inherit (identity) hashIdentity;
    inherit (algebra) identityOf isExact;
  };
  childrenModule = import ./children.nix {
    inherit prelude cnfDoor;
    inherit (aspectIdentity) keyRef;
    inherit (types) aspectId;
  };
  cnfModule = import ./cnf.nix;
  # THE WALK, built once (lib/walk.nix) over the type's typed-value test, so `flatten` and
  # `graphFacts` read one classification (ADR-0013).
  walker = (import ./walk.nix).walkWith { inherit (types) isTypedAspect; };
  flatten = import ./flatten.nix walker.walk; # a plain function of the aspects
  factsModule = import ./facts.nix {
    inherit (guardModule) unconditionalIncludes;
    inherit
      prelude
      T
      cnfDoor
      algebra
      walker
      ;
    inherit (identity) hashIdentity;
    inherit (types)
      includesDefault
      namedSegment
      keyCategory
      hasClassContent
      GT
      ;
  };
  guardModule = import ./guard.nix {
    inherit
      prelude
      merge
      T
      cnfDoor
      ;
    inherit (types)
      GT
      classContentType
      orEmpty
      placeholderName
      placeheldNames
      keyVocab
      survives
      ;
  };
  instanceModule = import ./instance.nix {
    inherit prelude cnfDoor;
    inherit (identity) hashIdentity;
    inherit (guardModule) guardVocabOf;
    inherit (types) GT;
    inherit (factsModule) graphCore;
    inherit (types) aspectId labelEntry;
  };
  schemaModule = import ./schema.nix {
    inherit prelude merge cnfDoor;
    genSchema = schema;
    inherit (types)
      canTake
      aspectType
      aspectsRoot
      mkIsModuleFn
      keyCategory
      keyedConstruction
      constructionKey
      constructionPayload
      ;
    inherit (aspectIdentity)
      aspectPath
      pathKey
      aspectKey
      isMeaningfulName
      ;
  };
in
{
  # The aspect types and the value-shape introspection (README, "Types").
  inherit (types)
    aspectType
    aspectSubmodule
    aspectsType
    aspectsRoot
    aspectOrFn
    mkIsModuleFn
    canTake
    # THE canonical, uniform aspect content-address (all three kinds). den-hoag retired its
    # `sha256 "den-aspect:${key}"` hand-roll onto it. `aspectId origin aspect`. See lib/types.nix.
    aspectId
    # `structuralKeys` (the six native structural option names as ONE binding) + `keyCategory cnf key` — the
    # single aspect-key classification surface a consumer reads a key's category from. See lib/types.nix.
    # `hasClassContent v` is its companion over the class VALUE: the has-content fact this library's
    # `null` class default makes representable, named at its source so a consumer composes with it
    # instead of privately re-deriving it (ADR-0012 clause 2). A key is a class carrying content when
    # `keyCategory cnf k == "class" && hasClassContent entry.${k}`. Both of its clauses are
    # load-bearing — it also excludes the FABRICATED EMPTY deferredModule this library never emits but
    # a directly-supplied registry can — and it answers "was this key given a defining module", never
    # "does that module carry non-vacuous fields", which would force the deferred body. See lib/types.nix.
    structuralKeys
    keyCategory
    hasClassContent
    ;
  # `instanceOf cnf { scope ? { }; } { aspect; context; sources; } value` → `{ id; entry; formals; scope; }` — the instance
  # mint: a guard record or carrier applied to a context is a node of its own, identified by
  # its aspect and by the sources of the keys it receives there (0cmbt spec §2.5). See lib/instance.nix.
  inherit (instanceModule) instanceOf;
  # `instancesFor cnf aspects { suppliers; containment; } scopes` → `{ vertices; instantiates;
  # reaches; nestedAt; declined; }` — the instance relation: one vertex per minted instance, its
  # `instantiates` edge to its declaration, scope → instance edges and, per reading node, nested edges
  # from vertices, each fanning out over the containment descendants derived from `containment`
  # (den-hoag-8g2rn), minted in depth passes over reached pairs only (0cmbt spec §2.6), with the walked
  # guards whose condition was decided FALSE (`declined`, den-hoag-n8wb5). The materialised view
  # gen-delivery's `project` reads. See lib/instance.nix.
  inherit (instanceModule) instancesFor;
  # `isGuardLeaf v` — whether an aspect value is a guard leaf (a `__guard` record): a node whose content exists only once a context is supplied. It is the membership
  # predicate `flatten` and `graphFacts` already stop at (`lib/walk.nix`), named here so a consumer
  # reading `graphFacts`' `nodeData` asks this library rather than re-deriving the shape test.
  inherit (import ./walk.nix) isGuardLeaf;
  # `isWrappedElem elem` — whether an ASPECT ELEMENT (an `includes` element) is a module-system wrapper,
  # a wrapper the aspect type never discharged: an attrset whose `_type` is exactly one of `if`, `merge`,
  # `override`, `order`. `definition` and every other `_type` answer false, as does any non-attrset. It
  # forces the element to WHNF and forces its `_type` value, and nothing else; the wrapper's content is
  # never forced. It is the classification `graphFacts`' resolve refuses a
  # wrapper in a fired body by (`lib/facts.nix`), named here so a consumer classifying aspect elements
  # asks this library rather than re-deriving it. It is that classification and nothing more: no generic
  # wrapper or property test is offered.
  inherit (factsModule) isWrappedElem;
  # `carrierPositions v` — a reader between gen's own libraries, not a user feature; gen-rules' `viewOf` is its
  # one caller. For a guard carrier (an aspect defined several times, a guard among the definitions), the
  # positions of its plain definitions and module functions, as typed in the holding evaluation:
  # `{ includes = [ element … ]; nested = { <key> = <the same>; … }; returned = [ attrset … ]; }`; `null` for
  # any other value. An element
  # is absent exactly where the plain definitions alone exclude it: under a false condition, or outranked by
  # another plain definition. One that only a fired guard's content would outrank is present, since that is
  # known only at firing. Elements come in no promised order. `returned`
  # holds the attrsets the module functions standing at that position returned, read through every property: it
  # is for a reader that registers something in a module function's result, as gen-rules' table does. A
  # function under a false condition, or outranked by another plain definition, returns nothing. The record
  # reads nothing; reading `includes` or `nested` applies the module functions of the carrier, as the plain form
  # reads its definitions, and reading `returned` those of that position alone.
  inherit (types) carrierPositions;
  # `tableMount` and `returnedMark` are between gen's own libraries too; gen-rules is their one user. `tableMount` is the
  # key of the module that mounts a loader's table inside the aspect. The table's `handed` field holds the nodes the loader
  # lifted from an aspect's class keys, `[ { nodes = [ node … ]; includes = <the definition's, as written>; } … ]`,
  # one entry per definition, and `includes` places them. See lib/place-lifted.nix.
  # `mayHoldSlot` tells a class value that may have been taken from another aspect, by its shape; `arriving` settles the
  # elements such a copy brings into a context function's result.
  inherit (types)
    tableMount
    returnedMark
    mayHoldSlot
    arriving
    ;
  inherit (aspectIdentity)
    aspectPath
    pathKey
    parsePath
    aspectKey
    isMeaningfulName
    guardKey
    keyRef
    ;
  # New API
  inherit (schemaModule) mkAspectSchema;
  inherit flatten;
  # `graphFacts cnf aspects` →
  # `{ nodes; parentOf; includeSitesOf; includesOf; foreignIncludesOf; unresolvedIncludesOf;
  #   nodeIdOf; nodeData; deliversOf; deadNested; treeEdgesOf; }` —
  # THE aspect graph's facts as plain data. The node set, the edge relations and the node values,
  # published so a framework assembles the graph from them instead of parsing `flatten`'s key for
  # parenthood (ADR-0012: the flat registry is a projection, never a source). The id and the parent
  # are BOTH the node's walk position, so a disagreement between them is inexpressible — see
  # lib/facts.nix for the measurement that makes one source a correctness requirement.
  inherit (factsModule) graphFacts projectionFacts;
  # `childrenOf cnf aspects path` → a node's children as structured references under the tree's checked
  # origin, and `childBundle cnf aspects path` → the named include value over them, one node wherever it is
  # included from one gen-aspects source. See lib/children.nix.
  inherit (childrenModule) childrenOf childBundle;
  # `includeSitesOfInstance cnf aspects instances iid` — an applied instance body's include sites,
  # by `graphFacts`' classification, over the instance relation `instances` (`instancesFor`'s): its
  # anonymous content keyed under `iid`, and a named value keyed by its own sighting: a static class it
  # joins, its content digest, or, where the mint refuses it, a class within its instance. See
  # lib/facts.nix.
  inherit (factsModule) includeSitesOfInstance sameCopy;
  inherit (guardModule)
    mkGuardVocab
    pred
    guard
    ;
  # the base vocab (open world, no door); a consumer with a declared set or a door uses
  # (mkGuardVocab cnf).applyGuard
  applyGuard = (guardModule.mkGuardVocab { }).applyGuard;
  # The recognised `cnf` key set as data. Every entry point above whose first argument is a `cnf`
  # constructs it through this vocabulary and refuses an off-domain key by name; `cnfKeys` is the set
  # the refusal renders, exported so a consumer — and the drift pin that checks it against the
  # library's own reads — reads it from here rather than restating it. The defaults behind it stay
  # internal: a consumer asks whether a key is RECOGNISED, and nothing outside this library needs the
  # value each key falls back to.
  inherit (cnfModule) cnfKeys;
}
