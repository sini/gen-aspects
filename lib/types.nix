# gen-aspects type system — ported to gen-merge (was nixpkgs lib.types/evalModules).
#
# Palmer et al. (2024) "Intensional Functions" §2: one type, dispatch in merge.
# aspectType dispatches by value shape — attrsets and module functions to
# aspectSubmodule, guard records (guard.nix) to their checked term, primitives pass through; a
# context closure is refused by name (design Section 3: closures cross the gen-rules door).
#
# Each declared aspect key's option is built generically from cnf.keySemantics (class →
# deferredModule, channel → raw, facet → the entry's option/module). The module system's own
# option/freeform separation routes declared keys cleanly — undeclared keys become nested aspects.
#
# Lorenzen et al. (2025) "First-Order Laziness" §1-2.3: class content is a lazy
# constructor (deferredModule) — inspectable before forcing, evaluated only when
# the consuming NixOS/homeManager evaluation imports it.
#
# Guard records (guard.nix, __guard) are first-order data, checked here against their cnf
# (lib/guard-term.nix) — the Reynolds §6 transform (closed condition vocabulary + one applyGuard). A
# context closure handed to gen-aspects is refused by name, naming the gen-rules door
# (den-hoag-lwbb1 stage 2b): gen-aspects holds terms only.
{
  prelude,
  cnfDoor,
  merge,
  schema,
  hashIdentity,
  identityOf,
  isExact,
  sealedCollisionEq,
  T,
}:
let
  identity = import ./identity.nix {
    inherit
      prelude
      hashIdentity
      identityOf
      isExact
      ;
  };
  canTake = import ./can-take.nix { inherit prelude; };

  # The identity inputs are written by the type and by nothing else (ADR-0016 r5: one minting
  # authority). `key` and `id_hash` are the type's computed values, and a write that differs from
  # them refuses by name at the option's `apply`; `meta.loc` is a plain type definition, so a
  # caller's unequal write conflicts with it at merge, and one that wins by priority refuses at
  # `locChecked` (`aspectSubmodule`). A write EQUAL to the type's own value is accepted: it mints
  # nothing. An already-typed value placed at a second position is a reference and is passed through
  # unmerged (`isTypedAspect`), so carriage never meets the refusal. A guard's tag is the literal
  # `true` here and at every reader: a nested aspect NAMED `__guard` is a set, never the tag
  # (den-hoag-04woi).
  isTypedAspect = v: builtins.isAttrs v && v ? id_hash && v ? key && (v.__guard or false) != true;

  # An inline element's declaring SITE (identity design §2, a raw named value: the position of its
  # `name` attribute and the name). A named attrset element is declared at
  # `<owner> includes <name>@<line>:<column>:<file>`, so two elements sharing a name at two positions
  # are two declarations (ADR-0034's rider: the declaring position, never the merged one). A nested
  # element's `<owner>` is its enclosing element's DECLARED loc, since every element's tree is
  # evaluated at its declared site (`includeEntryCoercedAt`): in gen's engine module order moves no key
  # whose ancestors are declared by a path or a keyed module. `@` is escaped in the name, so the
  # segment is injective, and `path.nix` escapes the file's `/` where the path is rendered. A named
  # element's site is the same in both engines, so it is the order-stable route under a nixpkgs
  # mount, for as long as its `name`'s source position holds: a source edit that moves it moves the key.
  #
  # An element with no positioned string `name` is declared at its DECLARATION ADDRESS (gen-merge's
  # `declAt` on the seed definition: the declaring module's anchor and the structural path to the
  # element, identity design §1), rendered injectively as one segment: its JSON with `%` and `@`
  # escaped, so it never holds the raw `@` a named site's segment holds, and never starts `[d` as the
  # merge position does. Never minted (7gp66 OQ4 (b′)). An element handed no address has no declaring
  # position, so it refuses by name (`siteRefusal`); no published route reaches that branch, since
  # every include member states `nests.declAt`. Mounted through unmodified nixpkgs `lib.evalModules`,
  # the declaring module is known only by its definition's position in nixpkgs' `{ file; value; }`
  # hand-over (gen-merge `declAnchorOf`), so an unnamed element's address, and the key, `id_hash`,
  # `meta.loc` and default `name` rendered from it, move when the modules are reordered, keyed and
  # path modules included; they stay distinct within one evaluation (ADR-0025 item 1, the
  # interoperability limit; `ci/tests/foreign-include-order.nix`). Where gen-merge serves an open child
  # (a foreign merge folding nested trees per call), an element declared inside it is addressed under
  # that child's root, `{ open = <loc>; }` at the head of its address, so its segment starts `[{`; two
  # calls of one foreign merge at one position share that root (ADR-0025 item 1).
  declSegment = declAt: builtins.replaceStrings [ "%" "@" ] [ "%25" "%40" ] (builtins.toJSON declAt);
  # The segment is the whole declaration address, so it names the element alone: the loc is the
  # OWNER (the walk node whose `includes` the outermost element sits in) and `includes` and that
  # segment, never the merge positions of the enclosing elements `prefix` still spells.
  ownerOf =
    prefix:
    let
      go =
        i: if i >= builtins.length prefix || builtins.elemAt prefix i == "includes" then i else go (i + 1);
    in
    builtins.genList (builtins.elemAt prefix) (go 1);
  unnamedSite =
    d: prefix:
    if d ? declAt then
      ownerOf prefix
      ++ [
        "includes"
        (declSegment d.declAt)
      ]
    else
      throw (siteRefusal prefix);
  # The refusal `unnamedSite` throws, a renderer so a ci-side import of this file asserts its text.
  siteRefusal =
    prefix:
    "gen-aspects: the include element at `${merge.showOption prefix}' was handed no declaration address (gen-merge's `nests.declAt`), so it has no declaring position to be keyed by; evaluate it through an include position of an aspect type.";
  # The guard carrier's positions walk (`posVal`) spends one unit per descent, and exhaustion refuses by
  # name (ADR-0025 item 1): a cyclic value is unbounded depth by construction, and an unbounded walk over
  # one overflows the stack uncatchably. The bound is the mint's, so the carrier never refuses a
  # definition the mint would key (a definition's positions depth never exceeds its mint depth).
  identityDepth = 512; # gen-identity's `identityDepth` (lib/default.nix), restated: gen-identity does not export it
  # The refusal the walk throws, a renderer so a ci-side import of this file asserts its text. It names
  # the carrier's own aspect, never the descended path.
  positionsDepthRefusal =
    loc:
    "gen-aspects: aspect `${prelude.concatStringsSep "." loc}`: a plain definition beside a guard nests aspect positions deeper than ${toString identityDepth} levels; a value that deep is almost always CYCLIC (an attrset containing itself). Pass a finite, acyclic value, or hold it under a declared key, which the carrier's positions walk does not enter.";
  # A named value's §2 segment, `<name>@<line>:<column>:<file>` (identity design §2: the position of
  # its `name` and the name), or null where the name has no position (F14). The one writer: the type's
  # stamp and `facts.nix`' applied-body sightings both read it.
  namedSegment =
    v:
    let
      pos = if v ? name && builtins.isString v.name then builtins.unsafeGetAttrPos "name" v else null;
    in
    if pos == null then
      null
    else
      "${
        builtins.replaceStrings [ "%" "@" ] [ "%25" "%40" ] v.name
      }@${toString pos.line}:${toString pos.column}:${pos.file}";
  # Decided on namedSegment's own position test, inline so the segment stays an unforced list element
  # and the type's load binds nothing more.
  includeSite =
    d: prefix:
    let
      v = d.value;
    in
    if v ? name && builtins.isString v.name && builtins.unsafeGetAttrPos "name" v != null then
      prelude.init prefix ++ [ (namedSegment v) ]
    else
      unnamedSite d prefix;
  # The element, read as a module that also DEFINES its declared path, from the module argument
  # `_prefix` (its declared position, `includeEntryCoercedAt`) and its own authored value. An authored `key`, `id_hash` or
  # `meta.loc` refuses by name BEFORE the wrap: inside `imports` the attrset is a module, and its
  # top-level `key` would be the module key, dropped silently or deduplicating the element away.
  # `id` is reserved and refuses too: the element is keyed by its declaring position, so an authored
  # `id` would key nothing while reading as if it did (ADR-0034; ADR-0025 item 1).
  stampIncludeSite =
    d:
    let
      written =
        builtins.filter (k: d.value ? ${k}) [
          "key"
          "id_hash"
        ]
        ++ prelude.optional (builtins.isAttrs (d.value.meta or null) && d.value.meta ? loc) "meta.loc"
        ++ prelude.optional (
          builtins.isAttrs (d.value.meta or null) && d.value.meta ? sighting
        ) "meta.sighting";
    in
    if written != [ ] || d.value ? id then
      let
        # Rendered by type, never coerced: a non-string `name` reaches this door. Bound only where a
        # refusal reads it, so a stamp that refuses nothing renders no name.
        name =
          if builtins.isString d.value.name then d.value.name else "<a ${builtins.typeOf d.value.name}>";
      in
      if written != [ ] then
        throw "gen-aspects: an include element named `${name}' writes `${builtins.head written}', which the aspect type writes; remove the definition."
      else
        throw "gen-aspects: an include element named `${name}' writes `id', which is reserved and keys nothing: an include element is keyed by its declaring position. Declare the node as an aspect and include it, or remove the definition."
    else
      d
      // {
        value =
          {
            _prefix ? [ ],
            ...
          }:
          {
            imports = [ d.value ];
            config.meta = rec {
              loc = includeSite d _prefix;
              aspect-chain = merge.mkOverride 900 (prelude.init loc);
              # A named element is one SIGHTING of its §2 declaration (identity design §2): the
              # authored value as written, the rungs' operand (P2), and its inclusion site, the
              # declaration address an unnamed element here would be keyed by. `graphFacts` groups
              # the sightings into classes; the type sees one site and decides nothing.
              sighting = {
                value = d.value;
                site = (import ./path.nix).render (unnamedSite d _prefix);
              };
            };
          };
      };
  # A typed value that is inline CONTENT (its chain has an `includes` segment past the first, the key
  # space `facts.nix`' `isIncludeContent` reads) placed at an include position is
  # a COPY of another site's anonymous declaration. Its own identity is this site (identity design
  # Q1: one anonymous value at two places is two nodes), so the type re-declares it here: the
  # identity fields the type writes are dropped and the value is merged at this position like a
  # literal, its own content unchanged. A named node's value at an include stays a reference.
  isContentCopy = v: lifted.isContentKey v.key;
  restampCopy =
    d:
    let
      v = d.value;
      body =
        builtins.removeAttrs v [
          "key"
          "id_hash"
        ]
        // prelude.optionalAttrs (builtins.isAttrs (v.meta or null)) {
          meta = builtins.removeAttrs v.meta [
            "loc"
            "aspect-chain"
            "sighting"
          ];
        };
    in
    d
    // {
      value =
        {
          _prefix ? [ ],
          ...
        }:
        {
          imports = [ body ];
          config.meta = rec {
            loc = unnamedSite d _prefix;
            aspect-chain = merge.mkOverride 900 (prelude.init loc);
          };
        };
    };
  # An UNNAMED attrset element keeps its own module (no `imports` wrap, so its refusal paths are
  # today's: a top-level `key` stays the caller write the type refuses) and gains its declared site
  # beside its own fields. An authored `meta.loc` refuses by name at the element, as
  # `stampIncludeSite`'s does: the stamp is merged with `//`, so a caller's loc would otherwise stand
  # in for the declared one and forge a sibling's key.
  stampUnnamed =
    d:
    let
      v = d.value;
    in
    if
      d ? declAt
      && builtins.isAttrs v
      && !(v ? config || v ? options || v ? _type)
      && builtins.isAttrs (v.meta or null)
      && v.meta ? loc
    then
      throw "gen-aspects: an unnamed include element writes `meta.loc', which the aspect type writes; remove the definition."
    else if d ? declAt && builtins.isAttrs v && !(v ? config || v ? options || v ? _type) && v ? id then
      throw "gen-aspects: an unnamed include element writes `id', which is reserved and keys nothing: an include element is keyed by its declaring position. Declare the node as an aspect and include it, or remove the definition."
    else if d ? declAt && builtins.isAttrs v && !(v ? config || v ? options || v ? _type) then
      d
      // {
        value =
          {
            _prefix ? [ ],
            ...
          }:
          {
            # The submodule reads an attrset definition as CONFIG; so does this, field for field.
            config = v // {
              meta = (if builtins.isAttrs (v.meta or null) then v.meta else { }) // rec {
                loc = unnamedSite d _prefix;
                aspect-chain = merge.mkOverride 900 (prelude.init loc);
              };
            };
          };
      }
    else if
      d ? declAt
      && (builtins.isFunction v || (builtins.isAttrs v && (v ? config || v ? options) && !(v ? _type)))
    then
      # A module element (a module function, or a `config`/`options` module) is already read as a
      # module, so wrapping it in `imports` changes none of its own paths; the stamp is a sibling
      # definition, and an authored `meta.loc` conflicts with it at merge.
      d
      // {
        value =
          {
            _prefix ? [ ],
            ...
          }:
          {
            imports = [ v ];
            config.meta = rec {
              loc = unnamedSite d _prefix;
              aspect-chain = merge.mkOverride 900 (prelude.init loc);
            };
          };
      }
    else
      d;
  inherit (import ./cnf.nix)
    extendCnf
    mergedKeys
    nativeStructuralKeys
    ;
  cnfConstruction = (import ./cnf.nix).cnfConstruction schema.keySemanticsRecords;

  # The merge relation of a type built per `cnf` (`aspectType`, `gatedFreeformElem`,
  # `includesElemType`; den-hoag-bfc0k, the half of den-hoag-a0gc its tripwire left open). The
  # type's distinguishing content is its cnf, so two are one type exactly when their cnfs are one
  # construction, and every other same-named pair is refused rather than merged on the NAME
  # (ADR-0034; ADR-0025 item 1). gen-schema's `constructionRelation` decides that, per component,
  # over the cnf's construction (lib/cnf.nix `cnfConstruction`): the one implementation gen-schema's
  # own per-construction types use.
  # `minted` adds components beside the cnf's: a freeform position's `nesting` (below), which a type
  # at a declaration site does not state, so that type's construction is the cnf's alone.
  cnfFunctor =
    name: cnf: minted: self:
    let
      c = cnfConstruction cnf;
    in
    schema.constructionRelation (c // { minted = c.minted // minted; }) name self;
  t = merge.types;
  # A class key's declared type (`classOptions`, below), bound once and shared with the guard carrier's
  # content law (lib/guard.nix `applyGuardScoped`), which folds a class key's survivors by it.
  classContentType = t.nullOr t.deferredModule;

  # THE CONSTRUCTION KEY (den-hoag-xh14j arm (ii)), gen-schema's kind key form: a module that is a
  # construction's own declaration is keyed `<meeting>#<mark>`, the mark its construction's mint
  # (`cnfFunctor`'s payload), and decided at a meeting by `sealedCollisionEq` over its sealed
  # components, so one construction reached twice is one module and two sharing the mark are refused
  # by name. The key rides the result, the node key (the meeting, so a lone module never forces its
  # mark) and the comparison the record (a foreign evaluator applies the functor and reads the result
  # only). Merged payload (the cnf's module lists) is never in it.
  # `fn`'s result states the key, `constructionKey meeting payload`: written in the module, never
  # added by a `//` per instance
  # the `#` from its JSON escape: a `#` inside a string breaks the purity scan's strip premise
  constructionKey = meeting: payload: meeting + builtins.fromJSON "\"\\u0023\"" + payload.mark;
  keyedConstruction = meeting: payload: fn: {
    __functor = _: fn;
    __functionArgs = builtins.functionArgs fn;
    __moduleKey = meeting;
    __keyEq = {
      subject = {
        name = meeting;
        inherit (payload) mark sealed;
      };
      decide = sealedCollisionEq "gen-aspects: ${meeting} is imported twice under one key";
      inherit meeting;
    };
  };

  # The set of known module args is `cnf.moduleArgs`, declared with its default in lib/cnf.nix.
  mkIsModuleFn = cnf: canTake.upTo cnf.moduleArgs;

  # A refusal VALUE of a value-regime library (ADR-0025 item 1), forwarded unread to an aspect
  # position (den-hoag-3sk7j). Recognised by each live encoding's EXACT shape, never by a mark: a
  # refusal mints nothing (ADR-0034). `null`, or `{ kind; code; message; }`. Each test leads with
  # one `?` probe, so an aspect costs at most three. The Either arm decides with gen-algebra's own
  # `isRefusal`, so this file holds no second copy of that predicate (den-hoag-s1ua7). One recogniser
  # for both planes: the plain plane reads it through `refusalOf` (with its declared-key carve-out),
  # and the guard lift refuses what it recognises and `T.isRefusal` does not.
  refusalShapeOf =
    v:
    if !(builtins.isAttrs v) then
      null
    else if v ? left && builtins.attrNames v == [ "left" ] then
      if T.isRefusal v then
        {
          kind = "an Either refusal (`{ left = { code; witness; }; }`, gen-algebra / gen-rules)";
          inherit (v.left) code;
          message = v.left.witness.message or null;
        }
      else if builtins.isList v.left && v.left != [ ] then
        {
          kind = "an Either refusal carrying a failure list (`{ left = [ failure … ]; }`, gen-types / gen-schema `runValidators`, gen-algebra `collectErrors`)";
          code = null;
          message =
            let
              f = builtins.head v.left;
            in
            if builtins.isAttrs f then f.message or null else null;
        }
      else
        null
    else if
      v ? refused
      &&
        builtins.attrNames v == [
          "blamed"
          "code"
          "message"
          "refused"
          "witness"
        ]
      && v.refused == true
      && builtins.isString v.code
    then
      {
        kind = "a refusal record (`{ refused = true; code; … }`, gen-program)";
        inherit (v) code message;
      }
    else if
      v ? __crossingResult
      &&
        builtins.attrNames v == [
          "__crossingResult"
          "refusal"
        ]
      && v.__crossingResult == "refusal"
      && builtins.isAttrs v.refusal
    then
      {
        kind = "a crossing refusal (`__crossingResult = \"refusal\"`, gen-bind)";
        code = v.refusal.code or null;
        message = null;
      }
    else
      null;
  # Its refusal text, after the position each plane names.
  refusalReachedText =
    r:
    "a refusal value reached an aspect position: "
    + r.kind
    + (if builtins.isString r.code then " with code `${r.code}`" else "")
    + ", not an aspect. A call that returns its refusals as values refused, and its result was placed "
    + "here unread; read the refusal where it was returned."
    + (
      if builtins.isString r.message && r.message != "" then
        " Its message: ${r.message}"
        + (if builtins.substring (builtins.stringLength r.message - 1) 1 r.message == "." then "" else ".")
      else
        ""
    )
    + " A context closure crosses the gen-rules door: declare the aspect through the framework's surface, "
    + "so that gen-rules' lowering turns the closure into a door node, or write it as a guard term.";
  # gen-aspects' instance of the one term algebra (lib/guard-term.nix), over this file's own
  # classification surface, so a guard's module slots are exactly the keys `keyCategory` calls classes.
  GT = import ./guard-term.nix {
    inherit
      prelude
      T
      hashIdentity
      identityOf
      isExact
      keyCategory
      keyVocab
      undeclaredRefusal
      mkIsModuleFn
      refusalShapeOf
      refusalReachedText
      ;
  };

  # ── THE PORTS: gen-native types, stated in gen's vocabulary (den-hoag-n6dh7 item 5; gate C4) ──
  # `aspectType`, `gatedFreeformElem`, `includesElemType` and `aspectsRootWith` are built through
  # gen-merge's `defineType`, the library's one crossing site for a type stated in gen's words, and
  # not through `mkOptionType`: that is the door for a descriptor written in the FOREIGN protocol,
  # whose import wraps a fold stating `check` in a bare lambda and so erases the fold's threaded
  # sibling. Each states the sibling (`mergeDefs.threaded`, the same fold reading a nested tree
  # through the evaluation's accessor `ev` instead of evaluating it here), what it carries (so
  # `canNest` sees the nesting members), `recarry`, and `substructure` answering the sub-option
  # protocol exactly as it answered before the port. The dropped `check = _: true` stated no domain,
  # which a gen type says by stating no `admits`/`verify`.

  # A relation its author STATES as a functor, in both vocabularies from that one functor. The
  # functor and the foreign `typeMerge` over it are published as stated (`retainedRelation`, gen's
  # word for a relation stated rather than derived from `carries`), and gen's own relation asks the
  # same `typeMerge` about the partner's functor, so the two vocabularies cannot answer differently
  # and a refusal reads as it did when the relation crossed through the foreign import.
  statedRelation = name: functor: typeMerge: {
    retainedRelation = { inherit functor typeMerge; };
    typeMergeRel =
      other:
      let
        merged = if builtins.isAttrs other then typeMerge (other.functor or null) else null;
        # A per-cnf type at a freeform position states it in its payload (`cnfRelation`); two operands
        # of one name that differ only there are told apart by it.
        positionOf =
          f:
          if builtins.isAttrs f && builtins.isAttrs (f.payload or null) then
            f.payload.position or null
          else
            null;
        mine = positionOf functor;
        theirs = if builtins.isAttrs other then positionOf (other.functor or null) else null;
        at =
          p:
          if mine == null && theirs == null then
            ""
          else
            " at ${if p == null then "a declared position" else p}";
      in
      if merged == null then
        {
          refused = "`${name}'${at mine} and `${
            if builtins.isAttrs other then other.name or "<unnamed>" else builtins.typeOf other
          }'${at theirs}, which the first type's own `functor' does not reconcile";
        }
      else
        { inherit merged; };
  };

  # A per-cnf type's relation (`cnfFunctor`, gen-schema's construction relation): two such types
  # merge exactly when their cnfs are one construction. The cnf's module lists (`mergedKeys`) are
  # not part of it: they ride the payload and concatenate, as a nixpkgs submodule's `modules` do
  # (`submoduleWith`'s `binOp`), so the merge is `rebuild` over the joined cnf. No list is read to
  # decide the join: a list read from `config` may not be forced while declarations fold (ADR-0033).
  cnfRelation =
    name: cnf: minted: rebuild: self:
    let
      construction = cnfFunctor name cnf minted self;
      functor = construction // {
        payload = construction.payload // {
          modules = prelude.genAttrs mergedKeys (k: cnf.${k});
          position =
            if minted ? nesting then
              "the freeform slot ${
                if minted.nesting.deep then "nested below" else "of"
              } `${merge.showOption minted.nesting.anchor}`"
            else
              null;
        };
        binOp =
          a: b:
          if construction.binOp a b == null then
            null
          else
            a
            // {
              modules = builtins.mapAttrs (k: l: l ++ b.modules.${k}) a.modules;
            };
        # what the lists' modules define (`contributed`, `aspectTypeAt`) is read anew over the joined lists
        type = p: rebuild (extendCnf (removeAttrs cnf [ "contributed" ]) p.modules);
      };
    in
    statedRelation name functor (
      f:
      let
        joined =
          if !(builtins.isAttrs f) || (f.name or null) != name || (f.payload or null) == null then
            null
          else
            functor.binOp functor.payload f.payload;
      in
      if joined == null then null else functor.type joined
    );

  # THE DEFINITIONS OF A NESTED ASPECT. nixpkgs' submodule under `lazyAttrsOf` is empty where every definition was
  # discharged (`mkIf false`), and gen-merge asks a type for that value without a position. So where nothing survives
  # the key's definition is `{ }`, and the aspect has the path and id `{ }` gives there; any other list is handed on as it
  # is. The conditions are read with the key's value, whose fold reads them, never with its name. A reserved key
  # (`__guard`) is data its readers test, never an aspect: switched off, it stays refused as undefined.
  # Beside a guard (lib/guard.nix) nothing is `{ }`, as raw content. An aspect's container hands on `switchedOff`, still
  # nothing inside a priority, so the aspect type tells a key that was switched off from one written `{ }` (`dispatch`).
  orEmpty =
    k: defs:
    if builtins.any (d: survives d.value) defs || prelude.hasPrefix "__" k then
      defs
    else
      [
        (
          builtins.head defs
          // {
            value = { };
            # read by the content law of a guard, which hands the aspect modules their arguments itself
            isOff = true;
          }
        )
      ];
  orOff =
    k: defs:
    if builtins.any (d: survives d.value) defs || prelude.hasPrefix "__" k then
      defs
    else
      [ (builtins.head defs // { value = switchedOff; }) ];
  switchedOff = merge.mkForce (merge.mkMerge [ ]);
  # Its content, as the type's fold receives it. No condition is read to tell it.
  isSwitchedOff = v: (v._type or null) == "merge" && v.contents == [ ];
  # THE NAME AN ASPECT MODULE IS HANDED THERE. nixpkgs gives such a key its submodule's `emptyValue`, evaluated at no
  # position: a module's `name` is the placeholder, so what it writes for one name alone stays out, and what it writes
  # for every aspect is there. The aspect's own `name`, `description`, path and id are the key's.
  placeholderName = "‹name›";
  placeheld = k: {
    _module.args.name = merge.mkForce placeholderName;
    # over the options' own defaults, below whatever a module writes: no whole number is this priority
    name = merge.mkOverride placeheldPriority k;
    description = merge.mkOverride placeheldPriority "Aspect ${k}";
  };
  placeheldPriority = 1499.5;
  # Its `config`, and `aspect`, agree with that argument: `name` and `description` read as the placeholder gives them,
  # unless a module wrote them. Only what a module reads is changed, never the aspect.
  placeheldNames = {
    name = placeholderName;
    description = "Aspect ${placeholderName}";
  };
  # The aspect modules mounted at such a key read `config` through `amViewWrap`, in the evaluation without guards too.
  # Bound here, not in the aspect type: a binding there costs every aspect.
  placeheldModule =
    cnf: m:
    if cnf.unguarded or false then guardlessModule cnf.payloads (amViewWrap m) else amViewWrap m;
  # The module that hands the view over.
  placeheldArgs =
    config: options:
    let
      view =
        config
        // builtins.mapAttrs (
          k: v: if options.${k}.highestPrio == placeheldPriority then v else config.${k}
        ) placeheldNames;
    in
    {
      _module.args = {
        ${amViewArg} = view;
        aspect = merge.mkForce view;
      };
    };
  # BELOW A SWITCHED-OFF ASPECT (`nesting.off`, the length of its path) every key is written by an aspect module, for
  # nobody else wrote into it. A module that writes a nested key under a condition writes it there again, so a
  # switched-off one is refused as undefined, in gen-merge's words, or the tree would have no end. A live one is an
  # aspect, until its name recurs on the way down: that module writes itself without end, and is refused by name.
  offRepeatRefusal =
    loc:
    "gen-aspects: aspect `${prelude.concatStringsSep "." loc}`: an aspect module writes the nested key "
    + "`${prelude.last loc}' again inside an aspect of that name that nobody else wrote into, so the tree has no end. "
    + "Give the module a condition that is false there.";
  # Whether gen-merge's discharge (`dischargeIn`) leaves anything of a definition. It repeats that rule for `if` and
  # `merge` alone; whatever it does not decide, a condition that is no Boolean included, survives, so gen-merge reads
  # the list as written and refuses it in its own words. `ci/tests/nested-aspect-switched-off.nix` holds the two together.
  survives =
    v:
    !(v ? _type)
    || (
      if v._type == "if" then
        v.condition != false && (v.condition != true || survives v.content)
      else
        v._type != "merge"
        || (
          if v ? ${lifted.loweredTag} then v.${lifted.loweredTag}.alive else builtins.any survives v.contents
        )
    );

  # A per-cnf UNION: a type whose fold picks one of its members by the definitions' shape, or answers
  # without one. `dispatch loc defs` is that shape dispatch, stated ONCE: `{ member = <type>; }` where
  # a nesting-capable member folds the definitions, `{ value = …; }` where the type answers itself
  # (a guard record, a wrapped fn, a pass-through, a refusal). `choose` is its member half, `null`
  # where no member is chosen, and the called and threaded folds both dispatch on it, so a key walk
  # reading `choose` and the fold reading `dispatch` cannot disagree about the member. A union adds
  # no position step, so the accessor reaches the member unchanged.
  #
  # ★ THE CALLED FOLD FORWARDS TO THE MEMBER'S CALLED FOLD, as gen-merge's own `either` does. Once
  # the engine dispatches the threaded sibling, a nesting member's called fold refuses, so a path
  # that did not thread reaches that refusal, never a silent evaluation of its own.
  mkUnion =
    name: cnf:
    {
      alternatives,
      recarry,
      rebuild,
      dispatch,
      declares ? _prefix: { },
      minted ? { },
    }:
    let
      rel = cnfRelation name cnf minted rebuild self;
      choose = loc: defs: (dispatch loc defs).member or null;
      foldWith =
        foldMember: loc: defs:
        let
          r = dispatch loc defs;
        in
        if r ? member then foldMember r.member loc defs else r.value;
      self = merge.types.defineType {
        inherit name recarry choose;
        inherit (rel) typeMergeRel retainedRelation;
        carries.alternatives = alternatives;
        substructure = {
          inherit declares;
          modules = null;
          rebuild = _m: null;
        };
        # One member position, adding no step, under the member `choose` picks (gen-merge `either`).
        split = loc: defs: [
          {
            step = [ ];
            inherit loc defs;
            type = choose loc defs;
          }
        ];
        mergeDefs = {
          __functor = _: foldWith (m: m.mergeDefs);
          threaded = ev: foldWith (m: m.mergeDefs.threaded ev);
        };
      };
    in
    self;

  # A nesting member that reads each definition through `coerce` first. The transform lives in its
  # nested tree's `entry` (`nests.entry`), so the definitions its tree is seeded from are the
  # addresses the fold was handed, never values built from them: a threaded fold names its tree by
  # position and the tree reads its own definitions. The called fold is the submodule's own over the
  # coerced definitions, as the union's fold made it before the port.
  entryCoerced = entryCoercedWith { };
  # The same member at an include position: its tree is handed each seed's declaration address
  # (gen-merge `nests.declAt`), which the site stamps below read, and is evaluated at the element's
  # DECLARED site (gen-merge `nests.locOf`): `site` maps the seed and its merge position to the
  # position the element was declared at, so its stamps, its `name`, its children's `_prefix` and the
  # paths its messages show read the declaration, never the list index the merge gave it.
  includeEntryCoerced = includeEntryCoercedAt unnamedSite;
  includeEntryCoercedAt =
    site:
    entryCoercedWith {
      declAt = true;
      locOf = loc: d: site d loc;
    };
  entryCoercedWith =
    flags: sub: coerce:
    let
      n = sub.nests;
      nests =
        n
        // flags
        // {
          entry = d: (flags.entry or n.entry) (coerce d);
        };
    in
    merge.types.defineType (
      sub
      // {
        inherit nests;
        mergeDefs = {
          __functor =
            _: loc: defs:
            sub.mergeDefs loc (map coerce defs);
          # A definition outside the submodule's domain is refused by the submodule's own fold, by
          # name, before any tree is read (`coerce` preserves the domain on both callers).
          threaded =
            ev: loc: defs:
            if builtins.all (d: sub.admits d.value) defs then
              (ev.child {
                inherit (ev) position;
                inherit nests loc defs;
              }).config
            else
              sub.mergeDefs.threaded ev loc defs;
        };
      }
    );

  # a property wrapper is projected through and kept, so the content law discharges it as T4 would
  isContentV =
    v:
    builtins.isAttrs v
    && builtins.elem (v._type or null) [
      "if"
      "override"
      "order"
    ];
  isMergeV = v: builtins.isAttrs v && (v._type or null) == "merge";
  # A LEAF is one `includes` list as written, below its properties. It is told from every other leaf of
  # its position by its TAG: the index of its definition, then the `mkMerge` branches it stands under.
  # The tag travels as the list's own field, never as a step, so an element keeps its declaration address.
  # A value that is no list is handed on untagged and refused by the list type.
  tagged =
    tag: v:
    if builtins.isList v then
      {
        __leaf = builtins.toJSON tag;
        items = v;
      }
    else
      v;
  mapLeaf =
    leaf: tag: v:
    if isContentV v then
      v // { content = mapLeaf leaf tag v.content; }
    else if isMergeV v then
      v // { contents = prelude.imap0 (i: mapLeaf leaf (tag ++ [ i ])) v.contents; }
    else if builtins.isAttrs v && (v._type or null) == "definition" then
      v // { value = mapLeaf leaf tag v.value; }
    else
      leaf tag v;
  # `listOf` over tagged leaves: the elements fold as `listOf` folds them, at the same addresses, and
  # the value holds them by leaf instead of joined.
  leavesOf =
    element:
    let
      list = t.listOf element;
      untag = d: if d.value ? __leaf then d // { value = d.value.items; } else d;
      byLeaf =
        fold: loc: defs:
        let
          ds = map untag defs;
          items = fold loc ds;
          tags = map (e: (builtins.elemAt defs (builtins.head e.step)).value.__leaf) (list.split loc ds);
        in
        builtins.mapAttrs (_: map (i: builtins.elemAt items i)) (
          builtins.groupBy (builtins.elemAt tags) (prelude.genList (i: i) (builtins.length items))
        );
    in
    merge.types.defineType (
      list
      // {
        admits = v: v ? __leaf || list.admits v;
        split = loc: defs: list.split loc (map untag defs);
        mergeDefs = {
          __functor = _: byLeaf list.mergeDefs;
          container = "listOf";
          threaded = ev: byLeaf (list.mergeDefs.threaded ev);
        };
      }
    );
  leafOf =
    node: tag: _:
    (unwrapped (node.includes or { })).${builtins.toJSON tag} or [ ];
  # a partial fold's value without the priority that selected it
  unwrapped = v: if v ? _type then unwrapped v.content else v;
  # A typed tree as plain data (`carrierPositions`): each position's elements and its nested positions, no
  # property and no leaf in it. Both fields are lazy, so asking for a tree reads nothing of it. The priorities
  # and conditions are the ones the typed fold itself resolved, among the plain definitions alone.
  # `returned` holds, at the position a module function stands, the attrsets it returned (`returnedAt`), for a
  # reader that keeps a table of its own in them (gen-rules' registrations).
  plainPositions = node: {
    returned = [ ];
    includes =
      if node == null then
        [ ]
      else
        builtins.concatLists (builtins.attrValues (unwrapped (node.includes or { })));
    nested =
      if node == null then
        { }
      else
        prelude.mapAttrs (_: v: plainPositions (unwrapped v)) (
          removeAttrs node [
            "includes"
            "_module"
          ]
        );
  };
  unitedPositions = ps: {
    includes = builtins.concatMap (p: p.includes) ps;
    returned = builtins.concatMap (p: p.returned) ps;
    nested = builtins.zipAttrsWith (_: unitedPositions) (map (p: p.nested) ps);
  };
  carrierPositions =
    v: if builtins.isAttrs v && (v.__guard or false) == true && v ? fragments then v.positions else null;

  # THE ARGUMENTS OF A CARRIER'S MODULE FUNCTIONS. A guard fires after the aspect is evaluated, so beside one a
  # module function takes its arguments from an evaluation of the aspect over its unconditional definitions
  # (`settledOf`): every aspect of that evaluation publishes the arguments its modules receive. The function is
  # then applied where it is written, and its result stands there, so nothing has to be found again.
  argumentsKey = "gen-aspects:arguments";
  argumentsModule =
    { config, options, ... }@args:
    {
      key = argumentsKey;
      options.${argumentsKey} = merge.mkOption {
        internal = true;
        type = t.raw;
      };
      config.${argumentsKey} = args;
    };
  # How a live declared key is read beside a guard (lib/guard.nix), from its option or group of options:
  # - null: its definitions, joined as `anything` joins them. A `raw` option and one that states no type say nothing
  #   about several definitions, so guards that write one such key add up. "joined" where that option has an `apply`;
  # - "merged": by the option's type;
  # - "evaluated": as an evaluation of that option alone, for a type that holds a submodule (past four levels of element
  #   types the answer is yes) and for a group of options.
  # The option's `apply` follows. Read once per aspect type.
  joins = o: !(builtins.isAttrs (o.type or null) && o.type ? merge) || (o.type.name or null) == "raw";
  readingsOf =
    let
      nests =
        depth: t:
        depth > 4
        || (t.getSubOptions or (_: { }) [ ]) != { }
        || (
          builtins.isAttrs (t.nestedTypes or null)
          && builtins.any (nests (depth + 1)) (builtins.attrValues t.nestedTypes)
        );
    in
    options:
    prelude.mapAttrs (
      _: o:
      if !(builtins.isAttrs o) then
        null
      else if (o._type or null) != "option" then
        "evaluated"
      else if joins o then
        if (o.apply or null) == null then null else "joined"
      else if nests 0 o.type then
        "evaluated"
      else
        "merged"
    ) (removeAttrs options engineKeys);
  # no aspect defines these, and what they hold has no end
  engineKeys = [
    "_module"
    "_freeformOptions"
  ];
  # THE ASPECT AS IT READS WITHOUT A GUARD (a guard's `meta.unguarded`). Two things in it are not what the fired aspect
  # holds, so a module that reads one is refused by name, and never answered with something else: a guard that stands
  # further down, whose content is not decided here (`firedOnly`), also in a value a declared key holds (`guardlessModule`),
  # and the address of an unnamed include element, which is counted from this evaluation (`addressModule`).
  unguardedCnf =
    cnf:
    extendCnf cnf { aspectModules = cnf.aspectModules ++ [ addressModule ]; }
    // {
      unguarded = true;
      # the declared keys that hold a value, no class and no aspect position
      payloads = removeAttrs ((aspectSubmodule cnf).getSubOptions [ ]) (
        [ "includes" ]
        ++ (keyVocab cnf null).classKeys
        # a loader's table holds its nodes, which are guards, for `includes` to place
        ++ prelude.optional (lifted.tableOf cnf != null) (lifted.tableOf cnf)
      );
    };
  # `definitions fire`: the definitions of a position with each guard's fired body in the guard's place (`fire` answers a
  # fragment's body, null where it does not fire). `aspect loc fire`: the aspect over them. The content law reads it for a
  # key whose definitions are all switched off, and for nothing else.
  unguardedOf = cnf: nesting: toFragment: defs: rec {
    definitions =
      fire:
      builtins.concatMap (
        d:
        if !(builtins.isAttrs d.value && (d.value.__guard or false) == true) then
          [ d ]
        else if d.value ? fragments then
          d.value.meta.unguarded.definitions fire
        else
          map (value: d // { inherit value; }) (builtins.filter (v: v != null) [ (fire (toFragment d)) ])
      ) defs;
    aspect = loc: fire: (aspectTypeAt (unguardedCnf cnf) nesting).merge loc (definitions fire);
  };
  unreadable =
    subject: what:
    throw "gen-aspects: ${subject}: ${what} was read to settle a key whose definitions are all switched off, beside a guard. Give that key a definition that stands, or do not read this from an aspect module.";
  firedOnly =
    cnf: loc: v:
    if cnf.unguarded or false then
      unreadable "aspect `${prelude.concatStringsSep "." loc}`" "the content of a guard on this aspect"
    else
      v;
  # A value as this evaluation may hand it out: an aspect in it, placed by reference, was evaluated elsewhere, without the
  # mark, and a guard at any depth is refused where it is read. Lazy: nothing of the value is read here.
  # A function's result is walked too. One that names its formals is handed on: they would be lost, and a module is told
  # by them.
  guardless = guardlessWith (walk: f: if builtins.functionArgs f == { } then x: walk (f x) else f);
  # the same for `includes`, where a function is an aspect of its own and is told by its formals
  guardlessIncludes = guardlessWith (_: f: f);
  guardlessWith =
    ofFunction: subject:
    let
      walk =
        v:
        if builtins.isList v then
          map walk v
        else if builtins.isFunction v then
          ofFunction walk v
        else if !(builtins.isAttrs v) || v ? outPath then
          v
        else if (v.__guard or false) == true then
          unreadable subject "the content of a guard in an aspect it holds"
        else
          # an include element is keyed by where its `name` is written, so that attribute stays the author's own
          v // builtins.mapAttrs (_: walk) (removeAttrs v [ "name" ]);
    in
    walk;
  # A module of this evaluation, its declared keys' values handed out so (`guardless`): before the option's type, its
  # `apply` or its own modules read them, and whether the module writes them itself or a function in it does.
  guardlessModule =
    payloads: m:
    let
      through = guardlessModule payloads;
      held = k: guardless "the key `${k}`";
      valuesOf =
        own: c:
        if !(builtins.isAttrs c) then
          c
        else if isContentV c then
          c // { content = valuesOf own c.content; }
        else if isMergeV c then
          c // { contents = map (valuesOf own) c.contents; }
        else
          builtins.mapAttrs (
            k: x:
            if k == "includes" then
              guardlessIncludes "the key `includes`" x
            else if payloads ? ${k} || own ? ${k} || k == "_module" then
              held k x
            else
              x
          ) c;
      defaultsOf = builtins.mapAttrs (
        k: o:
        if !(builtins.isAttrs o) then
          o
        else if (o._type or null) == "option" then
          o // prelude.optionalAttrs (o ? default) { default = held k o.default; }
        else
          defaultsOf o
      );
      parts = m.require or [ ] ++ m.imports or [ ];
    in
    if builtins.isPath m || builtins.isString m then
      {
        key = toString m;
        _file = toString m;
        imports = [ (through (import m)) ];
      }
    else if prelude.isFunction m then
      (if builtins.isAttrs m then m else { })
      // {
        __functionArgs = prelude.functionArgs m;
        __functor = _: args: through (m args);
      }
    else if !(builtins.isAttrs m) then
      m
    else
      removeAttrs (
        if m ? config || m ? options then
          m
          // prelude.optionalAttrs (m ? config) { config = valuesOf (m.options or { }) m.config; }
          // prelude.optionalAttrs (m ? options) { options = defaultsOf m.options; }
        else
          valuesOf { } (removeAttrs m moduleKeys) // builtins.intersectAttrs moduleKeySet m
      ) [ "require" ]
      // prelude.optionalAttrs (parts != [ ]) { imports = map through parts; };
  addressModule =
    {
      _prefix ? [ ],
      ...
    }:
    let
      at = i: builtins.elemAt _prefix i;
      n = builtins.length _prefix;
      # a named element's segment holds a raw `@`, an unnamed one's never (`declSegment`)
      unnamed = i: at (i - 1) == "includes" && builtins.match "\\[[^@]*" (at i) != null;
      unnamedBefore = m: builtins.any unnamed (prelude.genList (i: i + 2) (if m > 2 then m - 2 else 0));
      refused = unreadable "aspect `${at 0}`" "the address of an unnamed include element (its `key`, `id_hash`, `meta.loc` or default `name`, or one in the address of what stands in it), or a named element's `meta.sighting`";
    in
    {
      key = "gen-aspects:address";
      config = {
        meta =
          prelude.optionalAttrs (unnamedBefore n) { loc = merge.mkForce refused; }
          // prelude.optionalAttrs (unnamedBefore (n - 1)) { aspect-chain = merge.mkForce refused; }
          // prelude.optionalAttrs (n > 2 && at (n - 2) == "includes" && !(unnamed (n - 1))) {
            sighting = merge.mkForce refused;
          };
      }
      // prelude.optionalAttrs (n > 2 && unnamed (n - 1)) { _module.args.name = merge.mkForce refused; };
    };
  moduleKeys = [
    "_class"
    "_file"
    "key"
    "disabledModules"
    "require"
    "imports"
    "freeformType"
  ];
  moduleKeySet = prelude.genAttrs moduleKeys (_: null);
  # The published evaluation holds one name more in each aspect's `config`. A module function applied there is handed its
  # arguments without it, at every depth, and so is one it imports: what it computes from their names (a module
  # argument, an option's value) is then what the clean evaluation computes.
  unpublished =
    v:
    if builtins.isList v then
      map unpublished v
    else if builtins.isAttrs v && v ? ${argumentsKey} then
      builtins.mapAttrs (_: unpublished) (removeAttrs v [ argumentsKey ])
    else
      v;
  unpublishedArguments =
    args:
    let
      config = unpublished args.config // {
        _module = args.config._module // {
          args = args.config._module.args // {
            aspect = config;
          };
        };
      };
    in
    args
    // {
      inherit config;
      options = removeAttrs args.options [ argumentsKey ];
    }
    // (if args ? aspect then { aspect = config; } else { });
  unpublishedModule =
    m:
    if builtins.isPath m || builtins.isString m then
      (
        let
          inner = unpublishedModule (import m);
          keyed =
            r:
            {
              key = toString m;
              _file = toString m;
            }
            // r;
        in
        if builtins.isAttrs inner && inner ? __functor then
          inner // { __functor = _: args: keyed (inner.__functor inner args); }
        else
          keyed inner
      )
    else if prelude.isFunction m then
      (if builtins.isAttrs m then m else { })
      // {
        # `config` and `options` are asked for, so that they can be cleaned; a function that names neither may still take
        # them through `args@`
        __functionArgs = prelude.functionArgs m;
        __functor = _: args: unpublishedModule (m (unpublishedArguments args));
      }
    else if builtins.isAttrs m && (m ? imports || m ? require) then
      removeAttrs m [ "require" ]
      // {
        imports = map unpublishedModule (m.require or [ ] ++ m.imports or [ ]);
      }
    else
      m;
  # a module's keys are checked by the evaluation its arguments come from
  moduleConfig =
    r: if r ? config || r ? options then r.config or { } else builtins.removeAttrs r moduleKeys;
  # `f` applied as the module system applies it
  applyTo =
    args: f:
    f (
      args // prelude.mapAttrs (n: _: args.${n} or args.config._module.args.${n}) (prelude.functionArgs f)
    );
  # The modules `m` stands for: itself, then what it imports, each with its depth, the keys from `m` down to it
  # (`via`), the keys it disables, and its `id`: the key the module system collects it under, or, below a keyed
  # module, its place there; `null` where only its own function holds it.
  modulesOf =
    args: file0: m0:
    let
      isPathLike = m: builtins.isPath m || builtins.isString m;
      text = x: builtins.unsafeDiscardStringContext (toString x);
      keyOf = m: text (if isPathLike m then m else m.key);
      go =
        depth: via: file: id0: m:
        let
          loaded = if isPathLike m then import m else m;
          r = if prelude.isFunction loaded then applyTo args loaded else loaded;
          key =
            if r ? key then
              text r.key
            else if isPathLike m then
              text m
            else
              null;
          id = if key != null then "key ${key}" else id0;
          via' = via ++ prelude.optional (key != null) key;
          file' = r._file or (if isPathLike m then toString m else file);
        in
        [
          {
            inherit depth id r;
            via = via';
            file = file';
            disables = map keyOf (r.disabledModules or [ ]);
          }
        ]
        ++ builtins.concatLists (
          prelude.imap0 (
            i: go (depth + 1) via' file' (if id == null then null else "${id} import ${toString i}")
          ) (r.require or [ ] ++ r.imports or [ ])
        );
    in
    # the function itself is imported by its definition
    go 1 [ ] file0 null m0;
  inherit (import ./push-down.nix { inherit prelude merge; })
    returnedModules
    isReturned
    standingUnder
    standing
    isFinishedGuard
    layoutOf
    ;

  # A guard under a condition or a merge its definition's priority left standing (`mkForce (mkIf c <guard>)`). The module
  # system hands a property down to the keys, and a guard record's keys are not an aspect's. So such a definition is
  # taken apart into the ones standing in it, each guard whole. It is done only where a guard stands in one.
  guardUnder =
    v:
    if isContentV v && v._type == "if" then
      guardUnder v.content
    else if isMergeV v then
      builtins.any guardUnder v.contents
    else
      builtins.isAttrs v && (v.__guard or false) == true;
  guardUnderProperty = d: d.value ? _type && isProperty d.value && guardUnder d.value;
  partsOf =
    v:
    if isContentV v && v._type == "if" then
      if v.condition then partsOf v.content else [ ]
    else if isMergeV v then
      builtins.concatMap partsOf v.contents
    else
      [ v ];
  # one definition as those standing in it; where none stands, the aspect nobody wrote into
  apart =
    d:
    if guardUnderProperty d then
      (
        let
          vs = partsOf d.value;
        in
        if vs == [ ] then [ (d // { value = { }; }) ] else map (value: d // { inherit value; }) vs
      )
    else
      [ d ];
  # the same as one definition, where no guard is left in it
  joinedApart =
    d:
    let
      ds = apart d;
    in
    if builtins.length ds == 1 then
      builtins.head ds
    else
      d // { value = merge.mkMerge (map (p: p.value) ds); };

  isProperty = v: v ? _type && (isContentV v || isMergeV v);
  # a condition that fails
  isOff = v: v._type == "if" && !v.condition;
  holdsFunction =
    isModuleFn: v:
    if isContentV v then
      holdsFunction isModuleFn v.content
    else if isMergeV v then
      builtins.any (holdsFunction isModuleFn) v.contents
    else
      builtins.isFunction v && isModuleFn v;
  # A module function under properties, as ONE module at its own depth whose content carries them.
  stackedModule =
    isModuleFn:
    let
      go =
        under: args: x:
        if builtins.isFunction x && isModuleFn x then
          (
            let
              r = applyTo args x;
            in
            (if r ? config || r ? options then r else builtins.intersectAttrs moduleKeySet r)
            // {
              config = under (moduleConfig r);
            }
          )
        else if isContentV x then
          if x._type == "if" && !x.condition then
            { config = under { }; }
          else
            go (c: under (x // { content = c; })) args x.content
        else if isMergeV x then
          (
            let
              rs = map (go under args) x.contents;
            in
            # a key no module carries stays, for the module system to refuse
            removeAttrs (builtins.foldl' (acc: r: acc // r) { } rs) [ "require" ]
            // {
              config = merge.mkMerge (map (r: r.config) rs);
              options = builtins.foldl' (acc: r: acc // r.options or { }) { } rs;
              imports = builtins.concatMap (r: r.require or [ ] ++ r.imports or [ ]) rs;
            }
          )
        else
          { config = under x; };
    in
    x: { config, ... }@args: go (c: c) args x;
  # A module the evaluation applies must name its keys before any option is read, so a function that reads what it
  # decides is a cycle nothing can catch: its trace names the way out.
  inAspect =
    file:
    builtins.addErrorContext "while applying a module function written as a definition of an aspect, in ${toString file}. If this is an infinite recursion, the function reads, through the configuration around it, something of its own aspect that it helps to decide: its keys, its `imports`, or a key it writes. Write `mkIf <condition> { … }` in place of `if <condition> then { … } else { }` or `optionalAttrs`, with a condition that reads only keys the function does not write.";

  # A MODULE FUNCTION IS A DEFINITION OF ITS ASPECT. nixpkgs' `submodule` imports it one level below a plain one, and the
  # module system reads shallow modules first: its content stands after the plain definitions, and, at a nested
  # aspect, after what an aspect module writes. An aspect at a declared position has its own modules one level lower
  # still (`lowered`). Its result carries the definition's file.
  # The module system discharges a priority or an order, then reads what is left as a definition: a condition or a
  # merge standing there is a record to it, and a function below one is never applied. So a function under
  # stacked properties is applied here, its result carrying them (`stackedModule`).
  placedEntry =
    isModuleFn: classKeys: entry: d:
    # nothing is bound here: a plain definition pays for none of it
    if builtins.isFunction d.value then
      importedAs (toString (d.file or "<def>")) {
        __functionArgs = prelude.functionArgs d.value;
        __functor =
          _: args:
          let
            r = inAspect (d.file or "<def>") (d.value args);
          in
          if builtins.isAttrs r then { _file = toString (d.file or "<def>"); } // r else r;
      }
    else if isProperty d.value && holdsFunction isModuleFn d.value then
      importedAs (toString (d.file or "<def>")) (
        { config, ... }@args:
        {
          _file = toString (d.file or "<def>");
        }
        // inAspect (toString (d.file or "<def>")) (stackedModule isModuleFn d.value args)
      )
    else if isTypedAspect d.value then
      entry (d // { value = contentOf classKeys d.value; })
    else if isProperty d.value then
      entry (laidIn classKeys d)
    else
      entry d;
  # A finished aspect taken by value beside other definitions (`ed = config.aspects.other;`) brings what it holds. Where it
  # was declared stays its own: the aspect that takes it has a path of its own, which the type writes. So has each aspect
  # nested in it. One that `other` itself took from elsewhere is a reference, and stays one.
  contentOf =
    classKeys: v0:
    let
      v = laidAgain classKeys v0;
    in
    builtins.mapAttrs (k: x: if isTypedAspect x && nestedIn v k x then contentOf classKeys x else x) (
      removeAttrs v [
        "key"
        "id_hash"
      ]
    )
    // {
      meta =
        removeAttrs v.meta [
          "loc"
          "aspect-chain"
        ]
        # the aspect that takes it says so (`facts.nix` `siteAt`)
        // {
          takenBeside = true;
        };
    };
  # AN ASPECT THAT IS ONLY ANOTHER ONE (`other = config.aspects.first;`) was taken over there once more, which nothing merged:
  # `meta.importsLower` says how often (`listedValue`). Taken in turn, its content is laid that much deeper first.
  laidAgain =
    classKeys: v:
    let
      n = v.meta.importsLower or 0;
    in
    # the count is asked where a key is read, not for the keys: they may be what decides whether there is content
    builtins.mapAttrs (
      k: x:
      if k == "meta" then
        removeAttrs x [ "importsLower" ]
      else if k == "includes" then
        if n == 0 then x else lifted.elementsLower n classKeys x
      else if isTypedAspect x && nestedIn v k x then
        laidAgain classKeys x
      else if builtins.elem k classKeys && hasClassContent x && n != 0 then
        lifted.below n x
      else
        x
    ) v;
  # an aspect nested in `v` at `k`, and no other aspect given there; told by the keys, for `meta` may ask for content
  nestedIn =
    v: k: x:
    x.key == "${v.key}/${(import ./path.nix).render [ k ]}";
  # the same in a definition, under the properties it was taken with
  laidIn =
    classKeys: d:
    let
      asked =
        v:
        if isContentV v then
          asked v.content
        else if isMergeV v then
          builtins.any asked v.contents
        else
          isTypedAspect v;
      go =
        v:
        if isContentV v then
          v // { content = go v.content; }
        else if isMergeV v then
          v // { contents = map go v.contents; }
        else if asked v then
          laidAgain classKeys v
        else
          v;
    in
    if asked d.value then d // { value = go d.value; } else d;
  importedAs = file: m: {
    _file = file;
    imports = [ m ];
  };

  # Palmer's flat type. One type, dispatch in merge, no recursive type construction.
  # A union (above) over its two nesting members: the plain aspect submodule, and the same submodule
  # whose function definitions are applied here (`placedEntry`).
  #
  # `nesting` is the position's relation to its nearest DECLARATION SITE, carried by the type rather
  # than read off the path (den-hoag-nwshf). `null`: the position is itself declared, which is every
  # aspect-typed position a caller writes (the container root, an `includes` element, an option or
  # facet typed `aspectType`). `{ anchor; deep; }`: the position is an element of an aspect
  # submodule's FREEFORM slot, the one place an undeclared key nests (`aspectSubmoduleAt`), where
  # `anchor` is the declared aspect's own loc and `deep` says the enclosing aspect was itself reached
  # through the freeform slot. A scalar or list at a `deep` position is the orphan leaf `orphanLeaf`
  # refuses; how the key is spelled plays no part.
  # MUTANT MB (32jgz v1.1): the view's declared defaults, evaluated at the aspect's OWN name (gen-merge
  # `declaredOptions`, declarations without values), read lazily per key: the declaration evaluation
  # runs only where a module reads a key no definition sets.
  # C1 (theory's ruling, arm (a)): the declarations are evaluated per position with the module view as their
  # `config`, as nixpkgs evaluates a submodule's declarations against its final config, so an `apply` or `default`
  # that reads `config` reads the instance's value, never the declaration-time placeholder. The view reaches a
  # declaring module through one special argument: each module function is wrapped once per guard record that
  # carries the view (its `meta`), never per position, to read its `config` from it.
  amViewArg = "__genAspectsView";
  amViewWrap =
    m0:
    let
      m =
        if builtins.isPath m0 || (builtins.isString m0 && builtins.substring 0 1 m0 == "/") then
          {
            key = toString m0;
            _file = toString m0;
            imports = [ (import m0) ];
          }
        else
          m0;
      res =
        r:
        if builtins.isAttrs r && builtins.isList (r.imports or null) then
          r // { imports = map amViewWrap r.imports; }
        else
          r;
      fa = prelude.functionArgs m;
    in
    # Every module function is wrapped, whatever its formals: one written with `config`, one that reaches `config`
    # through an @-pattern (`{ name, ... }@a`, `{ ... }@a`) or one written without formals (`args:`). Each receives the
    # argument set gen-merge hands it, with `config` replaced by the view.
    if prelude.isFunction m then
      {
        __functionArgs = removeAttrs fa [ "config" ] // {
          ${amViewArg} = false;
        };
        __functor =
          _: args:
          let
            base = removeAttrs args [ amViewArg ];
          in
          res (
            m (
              if fa ? config || fa == { } || base ? config then base // { config = args.${amViewArg}; } else base
            )
          );
      }
    else
      res m;
  # Only an option an aspect-module source (`amSourcesWith`) declares can read `config` (the aspect type's own and the
  # schema's declarations are closed records), so a type none of whose sources declares an option keeps the plain
  # declaration evaluation and pays nothing per position. Which it is (`amDeclaringOf`) is read from the sources' own
  # declarations once per cnf, beside `contributed` (`aspectTypeAt`); a source whose declarations cannot be read counts
  # as declaring.
  amDeclaringOf =
    cnf:
    let
      srcs = amSourcesWith cnf;
      r = builtins.tryEval (
        builtins.any (k: k != "_module" && k != "_freeformOptions") (
          builtins.attrNames (
            merge.declaredOptions {
              specialArgs.name = "‹name›";
              prefix = [ ];
            } srcs
          )
        )
      );
    in
    srcs != [ ] && (!r.success || r.value);
  # The value the declared key `k` gives the definitions `ds`, whose join is `fold`, by its reading (`readingsOf`) and the
  # declarations `D`.
  valuedBy =
    readings: D: loc: k: fold: ds:
    let
      o = D.${k};
      applied = v: if (o.apply or null) != null then o.apply v else v;
    in
    if readings.${k} == "joined" then
      applied fold
    else if readings.${k} == "merged" then
      applied (merge.mergeDefs (loc ++ [ k ]) o.type ds)
    else
      let
        # an evaluation turns its definitions once more than the position they stand at
        alone =
          gs:
          ((merge.submodule { options.${k} = o; }).merge loc (
            map (d: d // { value.${k} = d.value; }) (prelude.reverseList gs)
          )).${k};
        whole = merge.types.defineType {
          name = "aspectDeclaredValue";
          mergeDefs = o.type.merge;
        };
      in
      # a submodule is that evaluation itself; the one around it is spared, and refuses what is no module
      if (o.type.name or null) == "submodule" && builtins.all (d: builtins.isAttrs d.value) ds then
        applied (merge.mergeDefs (loc ++ [ k ]) whole ds)
      else
        alone ds;
  # Where a value of a type may take on more definitions without being merged again: a list as a whole (`list`), an
  # attribute set of elements (`each`) and a submodule (`fields`) key by key. Null for any other type, and for a submodule
  # whose fields do more than merge. Lazy, so a type that holds itself has a shape too.
  shapeOf =
    t:
    let
      name = t.name or null;
      element = t.nestedTypes.elemType or null;
      fields = removeAttrs (t.getSubOptions [ ]) engineKeys;
      typed =
        type:
        let
          o = {
            _type = "option";
            inherit type;
          };
          reading = (readingsOf { value = o; }).value;
        in
        {
          shape = shapeOf type;
          # by the type alone, as a declared key's own (`valuedBy`)
          merged =
            at: ds:
            let
              k = prelude.last at;
            in
            if reading == null then
              merge.mergeDefs at type ds
            else
              valuedBy { ${k} = reading; } { ${k} = o; } (prelude.init at) k null ds;
        };
      isOption = o: (o._type or null) == "option";
      # whether an option, or each one of a group of options, does no more than merge
      merges =
        o:
        if isOption o then
          o ? type && !(o.readOnly or false) && !(joins o)
        else
          builtins.isAttrs o && !(o ? _type) && builtins.all merges (builtins.attrValues o);
      member =
        o:
        if isOption o && (o.apply or null) != null then
          # its `apply` runs at every link, on this field alone
          {
            shape = null;
            merged =
              at:
              let
                k = prelude.last at;
              in
              valuedBy (readingsOf { ${k} = o; }) { ${k} = o; } (prelude.init at) k null;
          }
        else if isOption o then
          typed o.type
        else
          {
            shape.group = prelude.mapAttrs (_: member) o;
            merged =
              at:
              let
                k = prelude.last at;
              in
              valuedBy { ${k} = "evaluated"; } { ${k} = o; } (prelude.init at) k null;
          };
      # a list or a scalar behind alternatives: joining what a join gave is joining all at once. Only gen-merge's own
      # records say so by name, and a type that holds itself is not followed far
      flat =
        fuel: t:
        fuel > 0
        && merge.types.stampOk t
        && (
          builtins.elem (t.name or null) [
            "string"
            "int"
            "bool"
            "float"
            "path"
          ]
          ||
            builtins.elem (t.name or null) [
              "either"
              "nullOr"
              "listOf"
            ]
            && builtins.all (flat (fuel - 1)) (builtins.attrValues (t.nestedTypes or { }))
        );
    in
    if name == "listOf" then
      { list = true; }
    else if (name == "either" || name == "nullOr") && flat 6 t then
      { parts = true; }
    else if (name == "attrsOf" || name == "lazyAttrsOf") && element != null then
      { each = typed element; }
    else if name == "submodule" && builtins.all merges (builtins.attrValues fields) then
      {
        fields = prelude.mapAttrs (_: member) fields;
        grouped = builtins.any (o: !(isOption o)) (builtins.attrValues fields);
      }
    else
      null;
  amViewWith =
    nested: sub: declaredKeys: declaring:
    let
      mods = map amViewWrap sub.getSubModules;
      readings = readingsOf declaredKeys;
    in
    {
      inherit declaring nested;
      inherit readings;
      applies = k: (declaredKeys.${k}.apply or null) != null;
      # What a finished aspect holds at a key nobody wrote, for the one that takes it by value. Each default is evaluated only
      # where it is read. One computed from the aspect's `name` or `config` is not known here, and is refused by name.
      unwritten =
        let
          computed =
            what:
            throw "gen-aspects: the default of an option an aspect module declares reads `${what}`, and an aspect that holds a guard was taken by value beside a definition of that option weaker than a plain one (`mkDefault`). The default stands there and depends on the taken aspect, which is not known to this evaluation. Give the option a plain definition, or a default that is fixed.";
          still = merge.declaredOptions {
            specialArgs = {
              name = computed "name";
              ${amViewArg} = computed "config";
            };
            prefix = [ ];
          } mods;
        in
        prelude.mapAttrs
          (
            k: _:
            let
              o = still.${k};
            in
            # a submodule's fields have defaults of their own: what it holds with nothing written, field by field
            if (o.type.name or null) == "submodule" && o.default != null then
              valuedBy readings { ${k} = removeAttrs o [ "apply" ]; } [ ] k null [
                {
                  file = "<default>";
                  value = o.default;
                }
              ]
            else
              o.default
          )
          (
            prelude.filterAttrs
              (k: o: readings.${k} or null != null && (o._type or null) == "option" && o ? default)
              (
                removeAttrs declaredKeys [
                  "name"
                  "description"
                  "meta"
                  "includes"
                  "key"
                  "id_hash"
                ]
              )
          );
      # where no aspect module declares an option, none reads its position: the aspect type's own declarations answer
      valued = valuedBy readings declaredKeys;
      shapes = prelude.mapAttrs (_: o: shapeOf o.type) (
        prelude.filterAttrs (_: o: (o._type or null) == "option" && o ? type) declaredKeys
      );
      # what the type alone makes of them, as a finished aspect holds it for the one that takes it by value: that one's
      # reading applies `apply`
      merged =
        loc: k:
        valuedBy readings {
          ${k} = removeAttrs declaredKeys.${k} [ "apply" ];
        } loc k null;
      # a type none of whose sources declares: the declarations need no view
      at0 =
        loc:
        let
          D = merge.declaredOptions {
            specialArgs.name = prelude.last loc;
            prefix = loc;
          } sub.getSubModules;
        in
        {
          defaults =
            prelude.mapAttrs (
              k: o:
              (D.${k} or o).default
                or (throw "gen-aspects: aspect `${prelude.concatStringsSep "." loc}`: an aspect module read `config.${k}`, which no definition sets and which declares no default")
            ) declaredKeys
            // {
              name = prelude.last loc;
            };
          # a declared key's value as its option gives it: the instance's value, as one definition, through the
          # option's type and `apply` (a submodule option's defaulted fields, an `apply`'s result), both read from
          # the position's own declaration evaluation `D`, so a type or `apply` that reads `name` or `config` reads
          # this aspect's, never the aspect type's placeholder. The value is handed over once: a value already through
          # `typed` is never typed again.
          typed =
            k: v:
            let
              o = D.${k} or declaredKeys.${k} or null;
              f = if builtins.isAttrs o && (o.apply or null) != null then o.apply else (x: x);
            in
            if builtins.isAttrs o && o ? type && builtins.isAttrs o.type && o.type ? merge then
              f (
                o.type.merge (loc ++ [ k ]) [
                  {
                    file = "the instance's value of `${prelude.concatStringsSep "." (loc ++ [ k ])}`";
                    value = v;
                  }
                ]
              )
            else
              v;
          valued = valuedBy readings (declaredKeys // D) loc;
        };
      # the declarations evaluated with `view` as their `config`. The record is written out twice, not shared
      # through a helper, so that `at0` costs a position exactly what the view cost before C1.
      at =
        loc: view:
        let
          D = merge.declaredOptions {
            specialArgs = {
              name = prelude.last loc;
              ${amViewArg} = view;
            };
            prefix = loc;
          } mods;
        in
        {
          defaults =
            prelude.mapAttrs (
              k: o:
              (D.${k} or o).default
                or (throw "gen-aspects: aspect `${prelude.concatStringsSep "." loc}`: an aspect module read `config.${k}`, which no definition sets and which declares no default")
            ) declaredKeys
            // {
              name = prelude.last loc;
            };
          # a declared key's value as its option gives it: the instance's value, as one definition, through the
          # option's type and `apply` (a submodule option's defaulted fields, an `apply`'s result), both read from
          # the position's own declaration evaluation `D`, so a type or `apply` that reads `name` or `config` reads
          # this aspect's, never the aspect type's placeholder. The value is handed over once: a value already through
          # `typed` is never typed again.
          typed =
            k: v:
            let
              o = D.${k} or declaredKeys.${k} or null;
              f = if builtins.isAttrs o && (o.apply or null) != null then o.apply else (x: x);
            in
            if builtins.isAttrs o && o ? type && builtins.isAttrs o.type && o.type ? merge then
              f (
                o.type.merge (loc ++ [ k ]) [
                  {
                    file = "the instance's value of `${prelude.concatStringsSep "." (loc ++ [ k ])}`";
                    value = v;
                  }
                ]
              )
            else
              v;
          valued = valuedBy readings (declaredKeys // D) loc;
        };
    };
  # OQ6 (MB): every module source T4's aspect submodule applies, in its import order
  amSourcesWith =
    cnf:
    let
      # the content-capable test of guard.nix `amModsOf`, applied before labelling
      capable =
        m:
        prelude.isFunction m
        || !(builtins.isAttrs m)
        || m ? config
        || m ? imports
        || (
          !(m ? options)
          &&
            removeAttrs m [
              "_class"
              "_file"
              "key"
              "disabledModules"
              "imports"
              "options"
              "config"
              "meta"
              "freeformType"
            ] != { }
        );
      # each source labelled by its origin, so a refusal names it (`_file` is read by the collector)
      label =
        file: m:
        if capable m then
          [
            {
              _file = file;
              imports = [ m ];
            }
          ]
        else
          [ ];
      facets = prelude.filterAttrs (
        _: e: builtins.isAttrs e && (e.category or null) == "facet" && e ? module
      ) cnf.keySemantics;
    in
    builtins.concatLists (
      prelude.mapAttrsToList (k: e: label "cnf.keySemantics.${k}.module" e.module) facets
    )
    # the schema module's own imports (empty where no kind extension declares any), not its wrapper
    ++ builtins.concatLists (
      prelude.imap0 (i: label "cnf.schemaDefs (schema kind extension ${toString i})") (
        if cnf.schemaDefs or null != null then
          cnf.schemaDefs.module.imports or [ cnf.schemaDefs.module ]
        else
          [ ]
      )
    )
    ++ builtins.concatLists (
      prelude.imap0 (i: label "cnf.aspectModules[${toString i}]") cnf.aspectModules
    );
  aspectType = cnf: aspectTypeAt cnf null;
  publishingCnf =
    cnf:
    extendCnf cnf { aspectModules = cnf.aspectModules ++ [ argumentsModule ]; }
    // {
      publishing = true;
    };
  # What the aspect modules of a cnf define themselves, `{ <key> = <priority, or null for nothing>; }`, over the class
  # keys, the declared keys, `includes`, `description` and every option such a module declares: read from an aspect
  # nobody wrote into. Their content reaches no guard carrier, so its content law asks here whether a value it hands
  # out would be short of theirs.
  contributionsOf =
    cnf:
    let
      nobodys =
        (aspectType (if cnf.publishing or false then cnf else publishingCnf cnf)).merge
          [ "<aspect modules>" ]
          [
            {
              file = "<aspect modules>";
              value = { };
            }
          ];
      inherit (nobodys.${argumentsKey}) options;
      priorityOf =
        k:
        let
          r = builtins.tryEval (
            # an option's own default is no contribution
            if
              (options.${k}.isDefined or false)
              && options.${k}.highestPrio < (merge.mkOptionDefault null).priority
            then
              options.${k}.highestPrio
            else
              null
          );
        in
        if r.success then r.value else null;
    in
    if
      cnf.aspectModules == [ ]
      && cnf.schemaDefs == null
      && !(builtins.any (e: builtins.isAttrs e && e ? module) (builtins.attrValues cnf.keySemantics))
    then
      { }
    else
      # the aspect type's own other options (`name`, `key`, `meta`, ..) it defines itself, for a carrier too
      builtins.mapAttrs (k: _: priorityOf k) (
        removeAttrs options (
          [
            argumentsKey
            "_module"
          ]
          ++ builtins.filter (k: !(cnf.keySemantics ? ${k}) && k != "includes" && k != "description") (
            builtins.attrNames (
              (aspectSubmodule (extendCnf cnf { aspectModules = [ ]; } // { schemaDefs = null; })).getSubOptions
                [ ]
            )
          )
        )
      );
  aspectTypeAt =
    cnf0: nesting:
    let
      # what the aspect modules define, evaluated once for a type and every position nested in it, and only if read;
      # outside the vocabulary, so no identity reads it
      cnf =
        if cnf0 ? contributed then
          cnf0
        else
          cnf0
          // {
            contributed = contributionsOf cnf0;
            amDeclaring = amDeclaringOf cnf0;
          };
      sub = aspectSubmoduleAt cnf nesting;
    in
    aspectTypeOver cnf nesting [
      sub
      (entryCoercedWith {
        entry =
          let
            placed = placedEntry (mkIsModuleFn cnf) (builtins.filter (k: keyCategory cnf k == "class") (
              builtins.attrNames cnf.keySemantics
            )) sub.nests.entry;
          in
          if cnf.publishing or false then
            d: unpublishedModule (placed d)
          else if cnf.unguarded or false then
            d: guardlessModule cnf.payloads (placed d)
          else
            placed;
      } sub (d: d))
    ];
  aspectTypeOver =
    cnf: nesting: alternatives:
    let
      sub = builtins.elemAt alternatives 0;
      coerced = builtins.elemAt alternatives 1;
      # nixpkgs mounts the type of an option one import lower, so at a declared position the aspect's modules are read
      # after a module function
      lowered = entryCoercedWith { modules = [ { imports = coerced.nests.modules; } ]; } coerced (d: d);
      isPlacedDef =
        { value, ... }:
        builtins.isFunction value || value ? _type && isProperty value && holdsFunction isModuleFn value;
      isModuleFn = mkIsModuleFn cnf;
      # Arm B (witness 2, den-hoag-sezf §2): a def at a multi-def key is guard-shaped as a guard
      # RECORD (guard.nix, `__guard`). A CONTEXT CLOSURE (a function that is not a module fn) is
      # refused by name at any arity (`bareClosureRefusal`, below).
      isGuardRecordDef = d: builtins.isAttrs d.value && (d.value.__guard or false) == true;
      # A carrier carried by value: an aspect's merged carrier, placed at another aspect position
      # (den-hoag-dmdou). It is already checked; it passes through, re-stamped, or splices its fragments.
      isCarrierValue = v: builtins.isAttrs v && (v.__guard or false) == true && v ? fragments;
      isClosureDef = d: builtins.isFunction d.value && !(isModuleFn d.value);
      # A FUNCTOR-FORM MODULE FUNCTION (an attrset with `__functor`, as `lib.setFunctionArgs` builds it,
      # whose formals are satisfiable by `cnf.moduleArgs`). The submodule reads an attrset def as CONFIG,
      # so a functor's `__functor`/`__functionArgs` land in the freeform slot and the class value stays
      # null. Told from a functor context closure (`isFunctorClosureDef`, carried unlowered by gen-rules)
      # by `isModuleFn`, exactly as a lambda module function is told from a closure.
      # A malformed `__functionArgs` is not a formals declaration: `isModuleFn` is total on it (false), so
      # it is left to the freeform read as before.
      isFunctorModuleDef = d: builtins.isAttrs d.value && d.value ? __functor && isModuleFn d.value;
      # A functor CONTEXT closure: an attrset whose `__functor` yields a closure that is not a module function.
      # gen-rules' lowering carries it unlowered (design open item 9: lowering it is the framework's), so here
      # it is refused by name as an unlowered lambda closure is, never read as config.
      isFunctorClosureDef =
        d:
        builtins.isAttrs d.value
        && d.value ? __functor

        && prelude.isFunction d.value
        && !(isModuleFn d.value)
        # a malformed `__functionArgs` declares no formals: left to the freeform read, as for a module function
        && (
          let
            a = prelude.functionArgs d.value;
          in
          builtins.isAttrs a && builtins.all builtins.isBool (builtins.attrValues a)
        );
      functorClosureRefusal =
        loc:
        "gen-aspects: aspect `${prelude.concatStringsSep "." loc}`: an attrset whose `__functor` yields a context "
        + "closure reached an aspect position. A submodule reads an attrset definition as config, so nothing would be "
        + "delivered, and gen-rules' lowering does not lower a functor at an aspect position. Write it as a lambda "
        + "closure (`{ thimble, ... }: { ... }`), or have the framework lower its own form first.";
      functorModuleRefusal =
        loc:
        "gen-aspects: aspect `${prelude.concatStringsSep "." loc}`: a functor-form module function (an attrset with "
        + "`__functor`, as `setFunctionArgs` builds) reached an aspect position. A submodule reads an attrset "
        + "definition as config, never as a module, so its `__functor` key would be kept as an aspect attribute and "
        + "nothing would be delivered. Write it as a lambda: `{ config, ... }: { ... }`.";
      # Every definition at a guard-bearing multi-def key becomes a FRAGMENT — nothing rejected,
      # nothing shredded (spec §2 Arm B, table). `__guard = true` here is a literal Boolean, not
      # the unresolved gen-merge marker witness 1 produces, so `walk.nix`'s `isGuardLeaf` already
      # admits this carrier as a leaf with no edit of its own.
      toFragment =
        loc: d:
        if isGuardRecordDef d then
          (
            let
              g = GT.checkGuardIn guardVocab loc cnf "aspect `${prelude.concatStringsSep "." loc}`" d.value;
            in
            {
              kind = "record";
              guard = g;
              inherit (g) condition body __mint;
            }
          )
        else
          # A primitive def alongside a guard-shaped sibling: an UNCONDITIONAL fragment, condition ≡ true,
          # riding beside the guarded ones (F4(a)'s dissolution made mechanism — the heterogeneous list
          # has defined semantics, no refusal owed). A plain attrset def does not reach here:
          # `mkGuardCarrier` splits it into the typed positions and its raw remainder (den-hoag-3849t).
          {
            kind = "unconditional";
            body = d.value;
          };
      # ROUTE (a) (den-hoag-3849t): of a plain definition beside a guard, only its `includes` lists are
      # typed, at every aspect position.
      # The carrier's content law (lib/guard.nix `contentLaw`) folds `includes` by its declared list,
      # which concatenates without entering its elements, a class key by its declared type and any other
      # key per key; so the typed contribution adds nothing a definition did not write, apart from an
      # empty `includes` at a nested position, and no typed default can meet a fired value. Every other
      # value stays its raw fragment (`remainderOf`).
      declaredKeys = sub.getSubOptions [ ];
      # the reading without a guard, for the definitions of the aspect at `loc`, this one or one nested in it
      unguardedAt = loc: unguardedOf cnf nesting (toFragment loc);
      # the vocabulary a guard placed at this position is judged under
      guardVocab = keyVocab cnf (builtins.attrNames declaredKeys) // {
        inherit nesting;
      };
      # The carrier's member. Its one position, adding no step, holds its module functions under
      # `carrierCoerced`, so gen-merge evaluates their elements in this evaluation (a nested tree is a
      # child of the one evaluation that holds it, selected by its fold's split).
      # Bound inside, so an aspect no guard stands beside pays for none of it.
      carrierType =
        let
          # The typed tree of a carrier: of every definition that is not a guard record, its POSITIONS
          # (`positionsOf`), the `includes` list at each of its aspect positions. A module function
          # contributes the positions of what it returned, at the place it was written, so the closures in it
          # register in one table and the root reaches them (S1; den-hoag-cgobz).
          carrierCoerced =
            loc: defs0: values:
            let
              # beside what a function returned every definition of a nested key keeps its place (`posVal`)
              placed = builtins.any (holdsReturned loc) values;
            in
            entryCoercedWith { index = true; } carrierSub (
              if !(builtins.any guardUnderProperty defs0) then
                d: d // { value = positionsIn placed loc [ d.index ] (builtins.elemAt values d.index); }
              else
                let
                  sizes = map (d: builtins.length (apart d)) defs0;
                  startOf = i: builtins.foldl' (n: k: n + builtins.elemAt sizes k) 0 (prelude.genList (k: k) i);
                in
                d:
                d
                // {
                  value = merge.mkMerge (
                    prelude.genList (
                      k:
                      let
                        at = startOf d.index + k;
                      in
                      positionsIn placed loc [ at ] (builtins.elemAt values at)
                    ) (builtins.elemAt sizes d.index)
                  );
                }
            );
          # what the aspect modules of this type define themselves, the schema's among them; read only by a carrier's
          # content law
          contributed = cnf.contributed or (contributionsOf cnf);
          # an undeclared key of an aspect: a nested aspect position (the freeform slot)
          isNestedKey = k: k != "includes" && !(declaredKeys ? ${k});
          # a derivation, by ADR-0034's term: `outPath` present, tested first so `type` is forced only there and
          # `outPath` never is. Not an aspect position at any depth: it is carried whole, as nixpkgs'
          # `anything` carries a string-coercible set (`mergeOneOption`), and its `out` is itself.
          isDrv = v: v ? outPath && (v.type or null) == "derivation";
          # a value the projection enters: a plain attrset, not a property, a guard record, a functor or a
          # derivation
          isPlainNode =
            v: builtins.isAttrs v && !(v ? _type) && (v.__guard or false) != true && !(v ? __functor) && !(isDrv v);
          # a functor the typed element refuses by name, as T4's does: a functor-form module function
          # (`functorModuleRefusal`) or a functor context closure (`functorClosureRefusal`); it is coerced as a
          # lambda is, so the refusal names it at its position. A functor with a malformed `__functionArgs` is
          # neither, and is held raw, as the freeform read leaves it.
          isRefusedFunctor = v: isFunctorModuleDef { value = v; } || isFunctorClosureDef { value = v; };
          isCoercible = v: builtins.isFunction v || isRefusedFunctor v;
          # a nested value's positions: a property is projected through
          # keeping its wrapper, a plain node recurses, and anything else has none. Every call spends one
          # unit of `identityDepth`, property wrappers included (a wrapper holding itself is a cycle with no
          # `positionsOf` frame); `root` is the carrier's aspect, which the refusal names.
          # A module function's positions are those of the modules it returned. They are told without applying it.
          # In them (`placed`) a definition of a nested key is a position untested: telling whether it holds an
          # `includes` would ask its conditions, and that is owed where the key is read, as in a plain definition. So is
          # every other definition beside them, with its priority: were one without `includes` left out, a definition it
          # outranks would win here, and its condition be asked.
          posVal =
            placed: root: depth: tag: x:
            if depth > identityDepth then
              throw (positionsDepthRefusal root)
            else if isReturned x then
              merge.mkMerge (prelude.imap0 (i: m: posVal true root (depth + 1) (tag ++ [ i ]) m.body) x.modules)
            else if isCoercible x then
              { includes = tagged tag [ x ]; }
            else if isContentV x then
              (
                let
                  c = posVal placed root (depth + 1) tag x.content;
                in
                if !placed && c == { } then { } else x // { content = c; }
              )
            else if isMergeV x then
              (
                let
                  cs = builtins.filter (c: placed || c != { }) (
                    prelude.imap0 (i: posVal placed root (depth + 1) (tag ++ [ i ])) x.contents
                  );
                in
                if cs == [ ] then { } else x // { contents = cs; }
              )
            else if isPlainNode x then
              positionsOf placed root depth tag x
            else
              { };
          # the `includes` lists of a plain value's aspect positions
          positionsOf =
            placed: root: depth: tag: v:
            prelude.optionalAttrs (v ? includes) { includes = mapLeaf tagged tag v.includes; }
            // prelude.filterAttrs (_: x: placed || x != { }) (
              prelude.mapAttrs (_: posVal placed root (depth + 1) tag) (
                prelude.filterAttrs (k: _: isNestedKey k) v
              )
            );
          isApplied = x: builtins.isFunction x && isModuleFn x;
          # The aspect over its unconditional definitions alone, evaluated as any aspect is, for the arguments its
          # module functions receive. It is read only where a function is applied, so a carrier without one never
          # evaluates it. `config` in such a function is THIS aspect, so it holds no guard's content.
          # `clean` is that evaluation, `published` the same with the arguments published: what it publishes shows as a
          # name of its `config`, so a function takes `config` from the first and the rest from the second.
          settledOf =
            loc: defs:
            let
              plain = builtins.filter (d: !(isGuardRecordDef d) && !(isDrv d.value)) defs;
              evaluated = {
                clean = (aspectTypeAt cnf nesting).merge loc plain;
                published = (aspectTypeAt (publishingCnf cnf) nesting).merge loc plain;
              };
            in
            kind: evaluated.${kind};
          # the arguments of the aspect at `loc` in the settled evaluation `v` of the aspect at `root`
          argumentsAt =
            root: v: loc:
            let
              inner = kind: w: if builtins.isAttrs w && w ? fragments then w.settled kind else w;
              under =
                kind:
                builtins.foldl' (w: k: if builtins.isAttrs w && w ? ${k} then inner kind w.${k} else null)
                  (inner kind (v kind))
                  (
                    prelude.genList (i: builtins.elemAt loc (i + builtins.length root)) (
                      builtins.length loc - builtins.length root
                    )
                  );
              at = under "published";
              args = at.${argumentsKey};
              config = under "clean" // {
                _module = args.config._module // {
                  args = args.config._module.args // {
                    aspect = config;
                  };
                };
              };
            in
            if builtins.isAttrs at && at ? ${argumentsKey} then
              args
              // {
                inherit config;
                options = removeAttrs args.options [ argumentsKey ];
              }
            else
              throw "gen-aspects: internal: aspect `${prelude.concatStringsSep "." loc}`: a module function beside a guard is read where the aspect's own evaluation holds no such aspect, so it has no arguments. This is a fault in gen-aspects, not in the function; please report it with the definitions of this aspect.";
          # A PLAIN DEFINITION AS ITS FRAGMENT'S BODY: the value as written, every property where it stands, with
          # each leaf holding its typed elements. `node` is the typed tree at this position (`null` where it has
          # none). A leaf the plain definitions alone already outrank is empty there, and is outranked again when
          # the fragments fold. An `includes` nobody wrote is the declared default, at `mkOptionDefault`.
          typedVal =
            node: tag: x:
            if isReturned x then
              x
              // {
                modules = prelude.imap0 (i: m: m // { body = typedVal node (tag ++ [ i ]) m.body; }) x.modules;
              }
            else if isCoercible x then
              { includes = leafOf node tag null; }
            else if isContentV x then
              x // { content = typedVal node tag x.content; }
            else if isMergeV x then
              x // { contents = prelude.imap0 (i: typedVal node (tag ++ [ i ])) x.contents; }
            else if isPlainNode x then
              typedOf node tag x
            else
              x;
          typedOf =
            node: tag: v:
            prelude.optionalAttrs (node != null) { includes = merge.mkOptionDefault includesDefault; }
            // prelude.mapAttrs (
              k: x:
              if k == "includes" then
                mapLeaf (leafOf node) tag x
              else if isNestedKey k then
                typedVal (if node != null && node ? ${k} then unwrapped node.${k} else null) tag x
              else
                x
            ) v;
          # The position its module functions are applied at declares `includes` alone, typed as every
          # aspect's is, and imports no aspect module, so the coerced definitions are the list's only
          # contributors and each adds exactly one element, in definition order (den-hoag-cgobz C1). A
          # carrier is not an aspect submodule (F4(a): its fragments' bodies are held raw), so an aspect
          # module's content reaches no carrier, as before; each element is a full include element, so
          # the aspect modules apply inside it, as they do to T4's.
          carrierSub = merge.partialSubmodule {
            # a nested key is a position of the same shape, an `includes` list and nested keys, and nothing else
            # A nested position's typed body is a PARTIAL fold: the plain definitions' positions, merged here,
            # meet the remainders and a fired record's content at fire time. So each nested key keeps the
            # priority that selected its winners (`partialAttrsOf`), and the content law's one priority pass
            # ranges over all of them, as the module system's does (ADR-0029; den-hoag-fjdnf). The declared
            # `includes` folds partially too (`partialSubmodule`, den-hoag-5ov3p): its value is its winners
            # under their priority, and with no definition the declared default at `mkOptionDefault`.
            freeformType = merge.partialAttrsOf carrierSub;
            options.includes = merge.mkOption {
              # what fires is read as a fired list, which counts its reading (`listedValue`)
              type = leavesOf (includesElemType (cnf // { fired = true; }));
              default = includesDefault;
            };
          };
          # Each definition becomes ONE fragment, in order. A module function's is what it returned, applied in the
          # aspect's own evaluation (`settledOf`), and is applied only where its body is read; a plain
          # definition's is the definition as written, minted over itself (`decl`). In both the `includes`
          # lists are typed (`typedOf`), from the one typed tree. A carrier carried by value splices its own
          # fragments. `settled` is read by an enclosing carrier whose functions stand inside this one.
          mkGuardCarrier =
            fold: loc: defs0:
            let
              defs = builtins.concatMap apart defs0;
              settled = settledOf loc defs;
              byValue = builtins.any (d: isFinishedGuard d.value) defs;
              # the typed tree is folded over the definitions the evaluation was handed
              built = carrierFragments (values: fold (carrierCoerced loc defs0 values) defs0) loc settled defs;
            in
            {
              inherit settled;
              __guard = true;
              fragments = map (p: p.f) built.fragments;
              inherit (built) positions;
              meta = {
                inherit loc;
                file = (builtins.head defs).file or "<unknown>";
                # the position's declared class keys, first-order: the carrier's content law folds a class
                # key's survivors by the class's DECLARED type (ADR-0039, Artemis 01MAGVJFBS)
                inherit (guardVocab) classKeys declared;
                # whether a module function stands among the definitions
                functions = builtins.any (d: !(isGuardRecordDef d) && holdsFunctionIn 0 d.value) defs;
                inherit contributed;
                # where this aspect's definitions hand their lifted nodes over
                table = lifted.tableOf cnf;
                # 32jgz content half: the view's declared defaults at a position (the aspect's own loc, or a nested
                # one), and every module source T4's submodule applies. Only as a function of the position: an
                # attrset here would hold a refusal per key without a default, and the carrier, used as a value,
                # would throw where it is forced whole
                optionViewAt = amViewWith (nesting != null) sub declaredKeys (
                  cnf.amDeclaring or (amDeclaringOf cnf)
                );
                amSources = amSourcesWith cnf;
                # each fragment's defining file, aligned with `fragments` (provenance of the class definitions)
                files = map (p: p.file) built.fragments;
                # a finished guard among the definitions: how its fragments stood there
                ${if byValue then "layout" else null} = map (
                  d: if isFinishedGuard d.value then layoutOf 0 d.value else 0
                ) defs;
                unguarded = unguardedAt loc defs;
                inherit unguardedAt;
              };
              name = prelude.last loc;
            };
          # Whether a module function stands anywhere in a definition. Past the walk's budget the answer is yes, and the
          # walk that follows refuses by name.
          holdsFunctionIn =
            depth: x:
            depth > identityDepth
            || isApplied x
            || isContentV x && holdsFunctionIn (depth + 1) x.content
            || isMergeV x && builtins.any (holdsFunctionIn (depth + 1)) x.contents
            ||
              isPlainNode x
              && builtins.any (k: isNestedKey k && holdsFunctionIn (depth + 1) x.${k}) (builtins.attrNames x);
          # the definitions of a carrier, its module functions applied; a guard record and a derivation hold none
          valuesOf =
            loc: settled: defs:
            let
              # bound here, not beside the type: an aspect without a guard pays nothing for them
              # A definition with every module function in it replaced by the modules it returned (`standing` reads them),
              # each under the properties it was written under. `args loc` are the arguments of the aspect at `loc`.
              # In a function's `result` a condition is asked before what stands under it is opened: `config` is known there.
              # A function is applied only where its definition STANDS among all the unconditional definitions of its
              # position (`standingAt`): one under a false condition, or outranked, returns nothing, and neither does one
              # below such a definition. So the functions applied here are those the settled evaluation applies too.
              applied =
                result: args: file: loc: at: x:
                let
                  here =
                    state: x:
                    if isApplied x then
                      returnedModules (if state.live && state.priority == at.highest then modules x else [ nothing ])
                    else if isContentV x then
                      x // { content = if result && isOff x then { } else here (stepped state x) x.content; }
                    else if isMergeV x then
                      x // { contents = map (here state) x.contents; }
                    else if isPlainNode x then
                      prelude.mapAttrs (
                        k: v:
                        if isNestedKey k then
                          applied result args file (loc ++ [ k ]) (
                            if state.live && state.priority == at.highest then at.nested.${k} else noneStands
                          ) v
                        else
                          v
                      ) x
                    else
                      x;
                  modules =
                    f:
                    let
                      ms = modulesOf (args loc) file f;
                      declaredHere = builtins.concatMap (m: builtins.attrNames (m.r.options or { })) ms;
                      dropped = [ "_module" ] ++ declaredHere;
                      clean =
                        v:
                        if isContentV v then
                          v // { content = clean v.content; }
                        else if isMergeV v then
                          v // { contents = map clean v.contents; }
                        else if builtins.isAttrs v then
                          builtins.removeAttrs v dropped
                        else
                          v;
                      # what stands in a function's result stands at the function's own position
                      inResult =
                        file: v:
                        if isContentV v then
                          v // { content = if isOff v then { } else inResult file v.content; }
                        else if isMergeV v then
                          v // { contents = map (inResult file) v.contents; }
                        else if isPlainNode v then
                          prelude.mapAttrs (
                            k: w: if isNestedKey k then applied true args file (loc ++ [ k ]) at.nested.${k} w else w
                          ) v
                        else
                          v;
                    in
                    map (m: removeAttrs m [ "r" ] // { body = inResult m.file (clean (moduleConfig m.r)); }) ms
                    # an option the function declares folds by its own type, in the aspect's evaluation
                    ++ prelude.optional (declaredHere != [ ]) (
                      nothing
                      // {
                        inherit file;
                        body = prelude.genAttrs declaredHere (k: (args loc).config.${k});
                      }
                    );
                in
                here unread x;
              # the module a function that does not stand returned
              nothing = {
                depth = 1;
                id = null;
                via = [ ];
                disables = [ ];
                file = null;
                body = { };
              };
              # How the module system reads a definition: conditions first, then ONE priority; what is left under that
              # priority, or under an order, belongs to the content.
              unread = {
                live = true;
                priority = 100;
                read = false;
              };
              stepped =
                state: x:
                # a condition is asked wherever it stands, also under the priority: what it switches off is not applied
                if x._type == "if" then
                  state // { live = state.live && x.condition; }
                else if state.read then
                  state
                else if x._type == "override" then
                  state
                  // {
                    inherit (x) priority;
                    read = true;
                  }
                else
                  state // { read = true; };
              # The definitions of one position, all but the guards' own content: the priority that stands, and the same for
              # each nested key of those that stand. A guard is a definition like any other here, and holds no key. Lazy:
              # only a module function asks, so a carrier without one reads no condition here.
              standingAt =
                loc: values:
                let
                  leaves =
                    state: x:
                    if isContentV x && !(state.read && x._type == "if") then
                      leaves (stepped state x) x.content
                    else if isMergeV x && !state.read then
                      builtins.concatMap (leaves state) x.contents
                    else
                      [ (state // { inherit x; }) ];
                  live = builtins.filter (l: l.live) (builtins.concatMap (leaves unread) values);
                  highest = builtins.foldl' (p: l: if p == null || l.priority < p then l.priority else p) null live;
                  bodies = map (d: d.value) (
                    standingUnder loc (
                      map (l: {
                        file = null;
                        value = l.x;
                      }) (builtins.filter (l: l.priority == highest) live)
                    )
                  );
                in
                {
                  inherit highest;
                  nested = builtins.zipAttrsWith (k: standingAt (loc ++ [ k ])) (
                    map (prelude.filterAttrs (k: _: isNestedKey k)) (builtins.filter isPlainNode bodies)
                  );
                };
              noneStands = {
                highest = null;
                nested = { };
              };
              values = map (
                d:
                if isGuardRecordDef d || isDrv d.value || !(holdsFunctionIn 0 d.value) then
                  d.value
                else
                  applied false (argumentsAt loc settled) (d.file or null) loc at d.value
              ) defs;
              # the priorities at the aspect's own key are settled before its type is asked
              at = standingAt loc values;
            in
            values;
          # the positions of one definition of a carrier
          positionsIn =
            placed: loc: tag: x:
            if isReturned x then
              posVal placed loc 0 tag x
            else if !(builtins.isAttrs x) || (x.__guard or false) == true || isDrv x then
              { }
            else if isProperty x then
              posVal placed loc 0 tag x
            else
              positionsOf placed loc 0 tag x;
          carrierFragments =
            fold: loc: settled: defs:
            let
              values = valuesOf loc settled defs;
              hasTyped = builtins.any (x: positionsIn false loc [ ] x != { }) values;
              tree = if hasTyped then unwrapped (fold values) else null;
              byValue = builtins.filter isCarrierValue (map (d: d.value) defs);
              held = builtins.filter (holdsReturned loc) values;
              own =
                plainPositions tree
                // prelude.optionalAttrs (held != [ ]) (
                  let
                    plain = plainPositions tree;
                  in
                  unitedPositions [
                    plain
                    (returnedPositions loc values)
                  ]
                );
            in
            {
              positions =
                if byValue == [ ] then own else unitedPositions ([ own ] ++ map (v: v.positions) byValue);
              # the walk for a position is made where the fragments are read, so a value past the budget is refused
              # there by name, at the key and at the firing alike
              fragments = builtins.seq hasTyped (
                prelude.concatLists (
                  prelude.imap0 (
                    i: d:
                    let
                      x = builtins.elemAt values i;
                    in
                    if isCarrierValue d.value then
                      prelude.genList (j: {
                        f = builtins.elemAt d.value.fragments j;
                        file = builtins.elemAt (d.value.meta.files or (map (_: d.file or null) d.value.fragments)) j;
                      }) (builtins.length d.value.fragments)
                    else
                      [
                        {
                          f =
                            if isReturned x then
                              {
                                kind = "unconditional";
                                coerced = true;
                                body = typedVal tree [ i ] x;
                              }
                            else if !(isGuardRecordDef d) && builtins.isAttrs x && !(isDrv x) then
                              {
                                kind = "unconditional";
                                body = if isProperty x then typedVal tree [ i ] x else typedOf tree [ i ] x;
                                decl = d.value;
                              }
                            else
                              toFragment loc d;
                          file = d.file or null;
                        }
                      ]
                  ) defs
                )
              );
            };
          # whether a module function stands in a value, told without applying one
          holdsReturned = loc: returnedIn false loc 0;
          # the same, where a condition is not to be asked: what stands under one may hold a function
          mayHoldReturned = loc: returnedIn true loc 0;
          # the walk for a position has the same budget (`posVal`), so a value past it is refused in the same words
          returnedIn =
            unasked: loc: depth: x:
            if depth > identityDepth then
              throw (positionsDepthRefusal loc)
            else
              let
                inner = returnedIn unasked loc (depth + 1);
              in
              isReturned x
              || isContentV x && (unasked && x._type == "if" || inner x.content)
              || isMergeV x && builtins.any inner x.contents
              || isPlainNode x && builtins.any (k: isNestedKey k && inner x.${k}) (builtins.attrNames x);
          # What the module functions of a carrier returned, as positions (`carrierPositions`), each where it stands, so a
          # reader asks the deepest position first and reads no list above it. The unconditional definitions fold by
          # their own priorities and conditions, so a function none of them serves is not applied.
          returnedPositions =
            loc: values:
            returnedLaw.mergeDefs loc (
              map (value: {
                file = "<unknown>";
                inherit value;
              }) (builtins.filter (holdsReturned loc) values)
            );
          returnedLaw = merge.types.defineType {
            name = "aspectReturnedModules";
            mergeDefs =
              loc: defs:
              let
                ms = standing loc defs;
              in
              {
                includes = [ ];
                returned = builtins.concatMap (d: builtins.concatMap contentsOf d.returned) ms;
                nested =
                  prelude.genAttrs
                    (prelude.unique (
                      builtins.concatMap (
                        d:
                        builtins.filter (k: isNestedKey k && mayHoldReturned loc d.value.${k}) (builtins.attrNames d.value)
                      ) (builtins.filter (d: builtins.isAttrs d.value) ms)
                    ))
                    (
                      k:
                      # a key whose definitions are all discharged is read as the aspect's own evaluation reads it (`orEmpty`)
                      merge.mergeDefs (loc ++ [ k ]) returnedLaw (
                        orEmpty k (
                          builtins.concatMap (
                            d: prelude.optional (builtins.isAttrs d.value && d.value ? ${k}) (d // { value = d.value.${k}; })
                          ) ms
                        )
                      )
                    );
              };
          };
          # a value's attrsets, read through every property, whatever its condition or priority
          contentsOf =
            v:
            if isContentV v then
              contentsOf v.content
            else if isMergeV v then
              builtins.concatMap contentsOf v.contents
            else if builtins.isAttrs v then
              [ v ]
            else
              [ ];
        in
        merge.types.defineType {
          name = "aspectGuardCarrier";
          split =
            loc: defs00:
            let
              defs0 = map (laidIn guardVocab.classKeys) defs00;
              defs = builtins.concatMap apart defs0;
            in
            [
              {
                step = [ ];
                inherit loc;
                defs = defs0;
                type = carrierCoerced loc defs0 (valuesOf loc (settledOf loc defs) defs);
              }
            ];
          mergeDefs = {
            __functor =
              _: loc: defs:
              mkGuardCarrier (m: m.mergeDefs loc) loc (map (laidIn guardVocab.classKeys) defs);
            threaded =
              ev: loc: defs:
              mkGuardCarrier (m: m.mergeDefs.threaded ev loc) loc (map (laidIn guardVocab.classKeys) defs);
          };
        };
      # Design Section 3: a context closure handed to gen-aspects is refused by name, naming the gen-rules
      # door and the remedy (ADR-0025). gen-aspects holds terms only. The last sentences state when a
      # closure inside an aspect-position module function's result is lowered: only where the framework
      # mounts gen-rules' registration table in the aspect submodule (S1 arm (a), den-hoag-lwbb1). The
      # text names the mount by gen-aspects' own vocabulary, never by a gen-rules parameter.
      bareClosureRefusal =
        loc:
        "gen-aspects: aspect `${prelude.concatStringsSep "." loc}`: a context closure reached a gen-aspects-typed "
        + "position. gen-aspects holds first-order guards only; a closure crosses the gen-rules door. Declare the "
        + "aspect through the framework's surface, so that gen-rules' lowering turns the closure into a door node, "
        + "or write it as a guard term (`guard (pred.has <coordinate>) <body>`). If the closure sits in the result "
        + "of a module function written at an aspect position (`{ config, ... }: { includes = [ ({ thimble, ... }: …) ]; }`), "
        + "the lowering reaches it only where the framework mounts gen-rules' registration table inside the aspect "
        + "submodule (`cnf.aspectModules`); "
        + "without that mount the closure arrives here unlowered. A closure that reads none of the module function's "
        + "arguments can also be written beside the function instead of inside it.";
      # The plain plane's reading of `refusalShapeOf` (top of file): an encoding whose keys this aspect
      # type DECLARES is not recognised, because a declared key is the author's and the value is that
      # author's aspect. The declared set is read only once a shape matched, inline, so an aspect pays
      # no binding for it (§2.3's bound).
      refusalOf =
        v:
        let
          r = refusalShapeOf v;
        in
        if r != null && !(builtins.any (k: (sub.getSubOptions [ ]) ? ${k}) (builtins.attrNames v)) then
          r
        else
          null;
      refusalRefusal =
        loc: r: "gen-aspects: aspect `${prelude.concatStringsSep "." loc}`: " + refusalReachedText r;
      dispatch =
        loc: defs:
        if nesting ? off && isSwitchedOff (builtins.head defs).value then
          {
            value = throw "gen-merge: option `${prelude.concatStringsSep "." loc}' has no definitions after priority resolution";
          }
        else if
          nesting ? off
          && builtins.elem (prelude.last loc) (
            builtins.genList (i: builtins.elemAt loc (nesting.off - 1 + i)) (builtins.length loc - nesting.off)
          )
        then
          { value = throw (offRepeatRefusal loc); }
        # read per aspect, so nothing is bound where no guard stands under a property
        else if builtins.any guardUnderProperty defs then
          (
            let
              resolved = builtins.concatMap apart defs;
              r = dispatch loc resolved;
            in
            if r ? value || builtins.any isGuardRecordDef resolved then
              r
            else
              { member = entryCoercedWith { } r.member joinedApart; }
          )
        else if builtins.any isFunctorModuleDef defs then
          { value = throw (functorModuleRefusal loc); }
        else if builtins.any isFunctorClosureDef defs then
          { value = throw (functorClosureRefusal loc); }
        else if builtins.any isClosureDef defs then
          { value = throw (bareClosureRefusal loc); }
        else if builtins.any (d: refusalOf d.value != null) defs then
          {
            value = throw (
              refusalRefusal loc (
                refusalOf (builtins.head (builtins.filter (d: refusalOf d.value != null) defs)).value
              )
            );
          }
        else if builtins.length defs != 1 then
          if builtins.all (d: !(builtins.isAttrs d.value) && !(builtins.isFunction d.value)) defs then
            { value = orphanLeaf loc (merge.mergeDefaultOption loc defs); }
          else if builtins.any isGuardRecordDef defs then
            if cnf.unguarded or false then { value = firedOnly cnf loc null; } else { member = carrierType; }
          else if nesting == null && builtins.any isPlacedDef defs then
            { member = lowered; }
          else
            { member = coerced; }
        else
          let
            v = (builtins.head defs).value;
          in
          # Single-def guard record: dispatched here directly (never reaches the multi-def
          # branch above, whose `mkGuardCarrier` is what supports a guard record defined more
          # than once under one key; den-hoag-sezf Arm B).
          if isCarrierValue v then
            {
              value = firedOnly cnf loc v // {
                name = prelude.last loc;
                meta =
                  (v.meta or { })
                  // {
                    inherit loc;
                    file = (builtins.head defs).file or "<unknown>";
                    # placed in a list: the step `passedAgain` counts is laid on what the value brings when it fires (lib/guard.nix), under
                    # what the aspect modules write into the element, and gen-delivery takes it off the site's `lower`
                    laidInside = builtins.elem "includes" (builtins.tail loc);
                  }
                  // passedAgain v;
              };
            }
          else if builtins.isAttrs v && (v.__guard or false) == true then
            # Guard record (guard.nix) — guard PAYLOAD (pred/body) untouched; only tracing
            # name/meta attached (meta.loc gives an opaque-body guard a site-distinguished key;
            # not hashed by guardKey).
            {
              value =
                GT.checkGuardIn guardVocab loc cnf "aspect `${prelude.concatStringsSep "." loc}`" (
                  firedOnly cnf loc v
                )
                // {
                  name = prelude.last loc;
                  meta =
                    (v.meta or { })
                    // {
                      inherit loc;
                      file = (builtins.head defs).file or "<unknown>";
                      # 32jgz content half: the lone guard's declared law, as the carrier carries it. The view's
                      # defaults only as a function of the position: a guard is a value, and forcing it whole
                      # (`deepSeq`, a comparison, a door's output) must not meet a per-key refusal
                      inherit (guardVocab) classKeys declared;
                      table = lifted.tableOf cnf;
                      optionViewAt = amViewWith (nesting != null) sub declaredKeys (
                        cnf.amDeclaring or (amDeclaringOf cnf)
                      );
                      amSources = amSourcesWith cnf;
                      unguarded = unguardedAt loc defs;
                      inherit unguardedAt;
                    }
                    // passedAgain v;
                };
            }
          else if isTypedAspect v then
            if cnf.unguarded or false then
              { value = guardless "aspect `${prelude.concatStringsSep "." loc}`" v; }
            else
              { value = anotherName guardVocab.classKeys (lifted.listedBack (lifted.tableOf cnf) v); }
          else if builtins.isFunction v || isProperty v && holdsFunction isModuleFn v then
            { member = if nesting == null then lowered else coerced; }
          else if v ? _type && isSwitchedOff v && !(sub.nests.declAt or false) then
            {
              member = entryCoercedWith { } (aspectSubmoduleAt cnf (
                (if nesting == null then { } else nesting) // { off = builtins.length loc; }
              )) (d: d // { value = placeheld (prelude.last loc); });
            }
          else if builtins.isAttrs v then
            { member = sub; }
          else
            { value = orphanLeaf loc (prelude.last defs).value; };
      # A scalar or list at a `deep` freeform position (above) is neither class content (no class key
      # declared it) nor an aspect (it has no body), and nothing gave it a meaning: refused by name,
      # catchably (ADR-0025 item 1). `null` passes: it is this library's representation of absence.
      orphanLeaf =
        loc: v:
        if nesting == null || !nesting.deep || v == null then v else throw (orphanLeafRefusal loc v);
      orphanLeafRefusal = loc: v: orphanLeafText (keyVocab cnf null) nesting.anchor loc v;
    in
    mkUnion "aspect" cnf {
      inherit alternatives dispatch;
      # A freeform position's nesting is distinguishing content (it decides `orphanLeaf`), so it
      # enters the construction; a declared position states none, and its construction is the cnf's.
      minted = if nesting == null then { } else { inherit nesting; };
      recarry = c: aspectTypeOver cnf nesting c.alternatives;
      rebuild = c: aspectTypeAt c nesting;
      # The sub-option protocol is answered by the branch that declares options: every attrset and
      # module-function aspect merges through `aspectSubmodule`, so its option set IS this type's.
      # The guard branch declares none. Left on the protocol's `{ }` default this type would read as a
      # leaf.
      # A published channel for foreign tools only: gen introspects aspects by graph query
      # (`graphFacts`), never through this function (ADR-0012 clause 3).
      declares = prefix: sub.getSubOptions prefix;
    };

  # THE canonical content-address for an aspect of ANY kind — plain or guard (__guard). Routed through the ecosystem's ONE hashIdentity formula (`gen-identity/lib/default.nix`,
  # binding `hashIdentity`, injected above); origin is just another identity key (design §Identity).
  # The key is `identity.aspectKey` (the dispatch in `identity.nix`), so a guard record — NOT
  # a submodule instance, carries no `id_hash` option — gets the SAME id as a plain aspect via the
  # SAME formula, over its declared path (identity design §1; its term's mint, `guardKey`, is not
  # the declaration's identity), and it is an IDENTITY, not a vertex name: gen-link NAMES a federation node by its
  # origin-qualified `aspects.aspectKey`, never this. Consumers (the `id_hash` default; den-hoag, which retired
  # `sha256 "den-aspect:${key}"`) call THIS, never re-derive the preimage. `origin` is the source label as
  # a path list, entering the preimage as the list; default [] is the local partition.
  # A DECLARATION mints over its declared path as a LIST, never its rendering (identity design §1:
  # "no preimage is a rendered string"), so `[ "f/x" ]` and `[ "f" "x" ]` mint apart by construction.
  # A record with no declared path keeps the key-labelled shape, a disjoint key space.
  aspectId = origin: aspect: builtins.seq (aspect.key or null) (mintAspectId origin aspect);
  mintAspectId =
    origin: aspect:
    if identity.isDeclared aspect then
      hashIdentity "aspect" [ "origin" "path" ] (
        k:
        {
          inherit origin;
          path = identity.checkedPath aspect;
        }
        .${k}
      )
    else
      hashIdentity "aspect" [ "origin" "key" ] (
        k:
        {
          inherit origin;
          key = identity.rawKey aspect;
        }
        .${k}
      );

  # Recursion-safe binding: either doesn't force subtypes during construction.
  aspectOrFn = cnf: merge.either (aspectType cnf) (aspectSubmodule cnf);
  # The same member at an include position, its submodule stamping the declared site.
  includeAspectOrFn =
    cnf:
    let
      sub = includeEntryCoerced (aspectSubmodule cnf) stampUnnamed;
    in
    # an include element is one definition, so both members are the stamping one
    merge.either (aspectTypeOver cnf null [
      sub
      sub
    ]) (aspectSubmodule cnf);

  # Closed-key typo-gate (design decision 2, opt-in). With `cnf.closedKeys` on, an UNDECLARED aspect key
  # (declared class/channel/facet/structural keys are handled by the submodule `options` and never reach
  # the freeform elem type) is rejected with a NAMED throw unless it is listed in `cnf.freeformKeys`. A
  # listed key opens an UNGATED subtree (closedKeys=false for descendants) so legitimate nested aspects
  # still nest freely. `prelude.last loc` is the undeclared key name (lazyAttrsOf merges each attr at
  # `loc ++ [key]`).
  # A union (above) over the two aspect types it can pick: this cnf's on the recursive-closed arm, and
  # the ungated one on a listed freeform key. The pick reads `loc`, so the same definitions give
  # different members by key.
  # Always a freeform position, so it carries its members' `nesting` (`aspectType`, above).
  gatedFreeformElem =
    cnf: nesting:
    gatedFreeformElemOver cnf nesting [
      (aspectTypeAt cnf nesting)
      (aspectTypeAt (extendCnf cnf { closedKeys = false; }) nesting)
    ];
  gatedFreeformElemOver =
    cnf: nesting: alternatives:
    mkUnion "gatedFreeformKey" cnf {
      inherit alternatives;
      minted = { inherit nesting; };
      recarry = c: gatedFreeformElemOver cnf nesting c.alternatives;
      rebuild = c: gatedFreeformElem c nesting;
      dispatch =
        loc: defs:
        let
          k = prelude.last loc;
          at = "aspect `${prelude.concatStringsSep "." (prelude.init loc)}`";
          # den feeds ONE pre-merged config def per freeform child, so `head defs` is THE value; the all-defs
          # form generalises for a native multi-def author (recurse iff SOME def is an attrset namespace; an
          # all-primitive undeclared multi-def key is not a namespace → throw). Decides on WHNF
          # (`isAttrs d.value`) — no deep forcing, strictly less than a spine-walk.
          anyAttrs = builtins.any (d: builtins.isAttrs d.value) defs;
        in
        if cnf.recursiveClosed then
          if anyAttrs then
            # a namespace node — recurse as a nested aspect, gate RETAINED (recursive-closed).
            { member = builtins.elemAt alternatives 0; }
          else
            {
              value = throw (recursiveGateRefusal at k);
            }
        else if builtins.elem k cnf.freeformKeys then
          { member = builtins.elemAt alternatives 1; }
        else
          {
            value = throw (closedGateRefusal at k);
          };
    };

  # The closed keySemantics category vocabulary (ADR-0027 ruling 2). ONE binding so aspectSubmodule's
  # per-key refusal and the standalone `keyCategory` read below can never drift apart.
  validCategories = [
    "class"
    "channel"
    "facet"
  ];

  # checkCategory k e -> e.category — the ONE validation a keySemantics entry must pass before its
  # category is trusted anywhere: `e` must be an attrset carrying a `category` from the closed
  # vocabulary. A malformed entry refuses BY NAME here, naming both the offending key and (where
  # present) its bogus category value, rather than surfacing as a generic Nix type error several
  # layers downstream (den-hoag-7cya: a bare-string entry, or an unrecognised category string, was
  # reaching `aspects.keyCategory` — the documented "single classification surface" — silently,
  # because that read path never went through aspectSubmodule's check at all).
  checkCategory =
    k: e:
    if !(builtins.isAttrs e) then
      throw "gen-aspects: keySemantics key '${k}' must be an attrset with a 'category' field (got ${builtins.typeOf e}); expected { category = \"class\" | \"channel\" | \"facet\"; … }"
    else if !(e ? category) then
      throw "gen-aspects: keySemantics key '${k}' is missing its 'category' field (expected class|channel|facet)"
    else if !(builtins.elem e.category validCategories) then
      throw "gen-aspects: keySemantics key '${k}' has unknown category '${e.category}' (expected class|channel|facet)"
    else
      e.category;

  # An `includes` element is EITHER a by-value aspect OR a keyRef (an origin-qualified reference to a
  # node possibly outside the local fixpoint, §Kernel fixes / decision 6). keyRef is detected by its
  # `__keyRef` marker and passed through opaquely (gen-link resolves it against the merged graph).
  # A union (above) over its nesting members: the element reading a bare module AS a module; the
  # aspect member, which stamps an unnamed element's declared site (`stampUnnamed`); a named element,
  # stamped at its `name` (`stampIncludeSite`); and a typed content COPY, re-declared at this site
  # (`restampCopy`). Every member reads the seed's declaration address and is evaluated at its
  # declared site (`includeEntryCoerced`; the named member at its `name`, `includeSite`), the
  # bare module stamped as a module (`stampUnnamed`). A
  # node's value is a reference and passes through as itself.
  includesElemType =
    cnf:
    includesElemTypeOver cnf [
      # Default OFF: the bare module is absorbed AS A MODULE. The aspect submodule reads an
      # attrset def as config (gen-merge `types.submodule`, as nixpkgs), which would make
      # `imports` a freeform key and drop the imported content, so the def is handed over as a
      # function module, which the submodule reads as a module. It is an unnamed declaration like
      # any other, so it is stamped at its declared site (`stampUnnamed`'s module arm). An authored
      # `id` beside its `imports` refuses here, before the wrap hides it, as at the other members.
      (includeEntryCoerced (aspectSubmodule cnf) (
        d:
        if d.value ? id then
          throw (
            if d.value ? name then
              "gen-aspects: an include element named `${
                if builtins.isString d.value.name then d.value.name else "<a ${builtins.typeOf d.value.name}>"
              }' writes `id', which is reserved and keys nothing: an include element is keyed by its declaring position. Declare the node as an aspect and include it, or remove the definition."
            else
              "gen-aspects: an unnamed include element writes `id', which is reserved and keys nothing: an include element is keyed by its declaring position. Declare the node as an aspect and include it, or remove the definition."
          )
        else
          stampUnnamed (d // { value = _: d.value; })
      ))
      (includeAspectOrFn cnf)
      (includeEntryCoercedAt includeSite (aspectSubmodule cnf) stampIncludeSite)
      (includeEntryCoerced (aspectSubmodule cnf) restampCopy)
    ];
  # A guard record placed at an include position is an ANONYMOUS DECLARATION, keyed at its declaration
  # address like every unnamed element (`unnamedSite`): it is routed through the include member that
  # receives the seed's `declAt` (gen-merge `nests.declAt`), and the guard is checked and stamped from
  # the tree's own record. Without an address (a called fold) it keeps the merge loc, as `stampUnnamed`
  # leaves an unaddressed element unstamped.
  placedGuardMember =
    cnf:
    let
      inner = merge.submodule {
        options.guard = merge.mkOption { type = merge.types.raw; };
        options.site = merge.mkOption { type = merge.types.raw; };
      };
      vocab = keyVocab cnf (builtins.attrNames ((aspectSubmodule cnf).getSubOptions [ ])) // {
        nesting = null;
      };
      # What the aspect modules define is content of such a function too (guard.nix `takesContent`), so it says what a declared one says of its
      # aspect: the aspect type is asked. Without a module that writes, nothing is said.
      facts =
        at: file: guard:
        if amSourcesWith cnf == [ ] then
          { }
        else
          builtins.intersectAttrs {
            classKeys = null;
            declared = null;
            table = null;
            optionViewAt = null;
            amSources = null;
            unguarded = null;
            unguardedAt = null;
          } (merge.mergeDefs at (aspectTypeAt cnf null) [ { inherit file; value = guard; } ]).meta
          // {
            element = true;
          };
      t = includeEntryCoerced inner (
        d:
        d
        // {
          value =
            {
              _prefix ? [ ],
              ...
            }:
            {
              config.guard = removeAttrs d.value [ "meta" ];
              config.site = {
                at = if d ? declAt then unnamedSite d _prefix else _prefix;
                # a guard that already has a position was placed before: it is taken by value from a finished aspect
                copied = if (d.value.meta or { }) ? loc then d.value.meta else null;
                # a class function, content of the aspect that wrote it, and no aspect itself (`liftedElement`)
                lifted =
                  (d.value.meta or { }) ? holds
                  || builtins.any (a: builtins.isAttrs a && a ? lifted) (if builtins.isList (d.declAt or null) then d.declAt else [ ]);
              };
            };
        }
      );
      post =
        file: c:
        GT.checkGuardIn vocab c.site.at cnf "aspect `${prelude.concatStringsSep "." c.site.at}`" c.guard
        // {
          name = prelude.last c.site.at;
          meta = {
            loc = c.site.at;
            inherit file;
          }
          // (if c.site.lifted then { } else facts c.site.at file c.guard)
          // prelude.optionalAttrs (c.site.copied != null) (
            {
              copied = true;
            }
            # a class function stands in its slot; any other lies one import deeper each time it is taken (`listedValue`)
            // (
              if c.site.copied ? holds then
                { inherit (c.site.copied) holds; }
              else
                { importsLower = c.site.copied.importsLower or 0 + 1; }
            )
          );
        };
      fileOf = defs: (builtins.head defs).file or "<unknown>";
    in
    merge.types.defineType (
      t
      // {
        mergeDefs = {
          __functor =
            _: loc: defs:
            post (fileOf defs) (t.mergeDefs loc defs);
          threaded =
            ev: loc: defs:
            post (fileOf defs) (t.mergeDefs.threaded ev loc defs);
        };
      }
    );
  # A guard record stamped at a NAMED position (its `meta.loc` has no `includes` segment past the
  # first): a by-value include of a named guard, a reference candidate `facts.nix` resolves (G5).
  isNamedGuardValue =
    v:
    builtins.isAttrs v
    && (v.__guard or false) == true
    && !(v ? fragments)
    && v ? __mint
    && builtins.isList ((v.meta or { }).loc or null)
    && !(builtins.elem "includes" (builtins.tail v.meta.loc));
  # HOW DEEP A LISTED VALUE LIES. nixpkgs merges an element given by value each time a list that holds it is merged: once
  # where it is written, once more wherever the list is taken over by value. Each time it lies one import deeper than the
  # same element listed by name. So does an aspect that is only another one (`ed = config.aspects.other;`), however listed.
  # Here such a value is a reference and is not merged again, so `meta.importsLower` counts it, and gen-delivery lays the
  # element that deep (`facts.nix` `siteAt`). A list that fires counts when it is read, not here (`cnf.fired`): a guard's
  # body never passes this type, and the plain definitions beside it do.
  # A value that brings no class content anywhere is the same value however often nixpkgs merges it: it gets no count, and
  # `==` holds between it and the aspect. Whether it brings some is asked where its `meta` is read, never for its keys.
  listedValue =
    classKeys: v:
    # a registry built by hand may hold a value without a `meta`
    if v ? meta then
      v
      // {
        meta =
          let
            m = v.meta;
            n = m.importsLower or 0;
          in
          if builtins.isAttrs m && (n > 0 || bears classKeys v) then m // { importsLower = n + 1; } else m;
      }
    else
      v;
  # Whether an aspect, or what stands unnamed or by value below it, has class content; what it lists by name does not count.
  # A guard may bring some. By key, so aspects that list each other by value are asked once.
  bears =
    classKeys: v:
    let
      own =
        x:
        builtins.any (k: hasClassContent (x.${k} or null)) classKeys
        || builtins.any (e: builtins.isAttrs e && !(isTypedAspect e) && (e.__keyRef or false) != true) (
          x.includes or [ ]
        );
    in
    (v.__guard or false) == true
    || own v
    || builtins.any (x: own x.value) (
      builtins.genericClosure {
        startSet = [
          {
            inherit (v) key;
            value = v;
          }
        ];
        operator =
          x:
          map (e: {
            inherit (e) key;
            value = e;
          }) (builtins.filter isTypedAspect (x.value.includes or [ ]));
      }
    );
  # an aspect that is only another one, and with it the aspects nested in it, read through it
  anotherName =
    classKeys: v:
    builtins.mapAttrs (_: x: if isTypedAspect x then anotherName classKeys x else x) (
      listedValue classKeys v
    );
  # the same for a guard, which is stamped again where it is only another one
  passedAgain =
    v: if (v.meta or { }) ? loc then { importsLower = v.meta.importsLower or 0 + 1; } else { };
  includesElemTypeOver =
    cnf: alternatives:
    let
      # once per type, never once per guard record: the member reads the cnf alone
      placed = placedGuardMember cnf;
      classKeys = builtins.filter (k: keyCategory cnf k == "class") (builtins.attrNames cnf.keySemantics);
    in
    mkUnion "includesElem" cnf {
      inherit alternatives;
      recarry = c: includesElemTypeOver cnf c.alternatives;
      rebuild = includesElemType;
      dispatch =
        loc: defs:
        let
          v = (builtins.head defs).value;
          # a bare MODULE at the include position — an attrset with a non-empty top-level `imports` list (the
          # deferredModule merge slot, UNIQUELY the class-content collapse artifact; `imports` is never a valid
          # aspect content key). This is a class-named node mis-included AS an aspect. Structural, not a heuristic.
          isBareModuleInclude =
            builtins.isAttrs v && (v ? imports) && builtins.isList v.imports && v.imports != [ ];
        in
        # A keyRef has `key` and no `id_hash` (lib/identity.nix `keyRef`) and its tag is the literal
        # `true`: a typed aspect, which may hold a nested aspect NAMED `__keyRef`, is never one
        # (den-hoag-04woi). `isTypedAspect` is written inline, as a call costs per element.
        if
          builtins.length defs == 1
          && builtins.isAttrs v
          && !(v ? id_hash && v ? key && (v.__guard or false) != true)
          && (v.__keyRef or false) == true
        then
          { value = v; }
        else if builtins.length defs == 1 && isNamedGuardValue v then
          if cnf.unguarded or false then
            { value = firedOnly cnf loc null; }
          else
            { value = if cnf.fired or false then v else listedValue classKeys v; }
        else if
          builtins.length defs == 1 && builtins.isAttrs v && (v.__guard or false) == true && !(v ? fragments)
        then
          if cnf.unguarded or false then { value = firedOnly cnf loc null; } else { member = placed; }
        else if builtins.length defs == 1 && isTypedAspect v && isContentCopy v then
          { member = builtins.elemAt alternatives 3; }
        else if builtins.length defs == 1 && isTypedAspect v then
          {
            value = (if cnf.fired or false then (x: x) else listedValue classKeys) (
              if cnf.unguarded or false then
                guardless "aspect `${prelude.concatStringsSep "." loc}`" v
              else
                lifted.listedBack (lifted.tableOf cnf) v
            );
          }
        else if cnf.rejectBareModuleInclude && builtins.length defs == 1 && isBareModuleInclude then
          {
            value = throw (
              "gen-aspects: includes element is a bare module ({ imports = [ … ]; }) with no aspect identity — "
              + "a class-content node included AS an aspect? An include must be an aspect (by value or fixpoint "
              + "ref), a keyRef, or a deferred fn/policy; `imports` is the module merge slot, never an aspect "
              + "content key."
            );
          }
        else if builtins.length defs == 1 && isBareModuleInclude then
          { member = builtins.elemAt alternatives 0; }
        else if
          builtins.length defs == 1
          && builtins.isAttrs v
          && v ? name
          && (v.__guard or false) != true
          && !(v ? _type)
          && !(isTypedAspect v)
        then
          { member = builtins.elemAt alternatives 2; }
        else
          { member = builtins.elemAt alternatives 1; };
    };

  # keyCategory cnf key : "structural" | "class" | "channel" | "facet" | null. The single classification
  # surface — a consumer reads a key's category from HERE, never a parallel membership list. null = the key is
  # neither native-structural nor a declared keySemantics key (a typo, a freeform nested-aspect child, or an
  # option declared by a schema extension or `aspectModules`; the closed gate distinguishes the first
  # two). A key that IS declared but malformed (not an attrset, or an
  # attrset with an unrecognised category) refuses BY NAME via checkCategory — this is the read site
  # den-hoag-7cya measured as a silent pass-through (it never went through aspectSubmodule's own
  # check, so a bad entry rode all the way to a consumer as an unvalidated string, or an attribute
  # lookup on a non-attrset that threw a generic, unnamed Nix error).
  # The membership test on `cnf.keySemantics` (not `or null` on the dynamic lookup) is what makes
  # "key absent from keySemantics" (→ null, unchanged) and "key present but malformed" (→ throw, new)
  # two different outcomes instead of one `or` collapsing them.
  keyCategory =
    cnf: key:
    if builtins.elem key nativeStructuralKeys then
      "structural"
    else if cnf.keySemantics ? ${key} then
      checkCategory key cnf.keySemantics.${key}
    else
      null;

  # THE UNDECLARED-KEY JUDGEMENT over raw data (den-hoag-ucgg7): what the aspect type's freeform slot
  # makes of an undeclared key (`gatedFreeformElem`, `orphanLeaf`), stated over a guard body, which the
  # type never merges. The vocabulary is plain data, so a checked guard carries the one it was checked
  # under to its firing (as `__checkedUnder`, P3). `declared` is the position's option names where an aspect
  # type checked the guard (extension options included), else null and `keyCategory` decides. `nesting`
  # is the position's (`aspectType`): non-null, the body's own keys already sit below an undeclared one.
  keyVocab = cnf: declared: {
    declared =
      if declared != null then declared else nativeStructuralKeys ++ builtins.attrNames cnf.keySemantics;
    nesting = null;
    inherit (cnf) closedKeys recursiveClosed freeformKeys;
    classKeys = builtins.attrNames (
      prelude.filterAttrs (_: e: builtins.isAttrs e && (e.category or null) == "class") cnf.keySemantics
    );
    extensible = cnf.schemaDefs != null;
  };
  closedGateRefusal =
    at: k:
    "gen-aspects: ${at}: undeclared aspect key '${k}' (closed-key gate on; declare it in keySemantics or list it in freeformKeys)";
  recursiveGateRefusal =
    at: k:
    "gen-aspects: ${at}: undeclared aspect key '${k}' (value is not a nested aspect — a closed "
    + "aspect vocabulary admits an undeclared key only as a namespace attrset that recurses to a "
    + "declared class/channel/facet; a primitive/function/list value here is a typo or misplaced "
    + "content). Declare it in keySemantics, or nest it under a declared key.";
  orphanLeafText =
    vocab: anchor: loc: v:
    let
      run = builtins.genList (i: builtins.elemAt loc (builtins.length anchor + i)) (
        builtins.length loc - builtins.length anchor - 1
      );
      remedy =
        if vocab.extensible then
          "Declare the key — a keySemantics class/channel/facet, or a schema extension "
          + "`schema.aspect.options.<key>` — or correct its spelling."
        else
          "Declare the key as a keySemantics class/channel/facet (this aspect type reads no schema "
          + "extension; `mkAspectModule` threads them), or correct its spelling.";
    in
    "gen-aspects: aspect `${merge.showOption anchor}`: orphan leaf at `${merge.showOption loc}` "
    + "(a value of type ${builtins.typeOf v} below the undeclared key path `${merge.showOption run}` "
    + "is neither class content nor an aspect). "
    + remedy
    + " Declared class keys: ${
       if vocab.classKeys == [ ] then "none" else builtins.concatStringsSep ", " vocab.classKeys
     }.";
  # The first refusal the freeform slot would throw for `v` placed at `anchor`, or null. `deep` judges
  # values (the orphan leaf, a recursive or listed descent); without it only the key NAMES are judged
  # (the closed-key gate), and no field value is forced. A guard record, a term, a refusal value, a
  # property marker or a functor below is not entered (the carrier route's `isPlainNode`). The walk
  # spends the lift's depth budget, so a cyclic body ends where `liftAt` refuses it. Per field it
  # allocates no thunk: the undeclared part is `removeAttrs`, and a value is typed by a primop.
  undeclaredRefusal =
    deep: vocab: anchor: v:
    let
      inherit (vocab) declared;
      # Below an undeclared key (a non-null `nesting`), a first-level scalar is already an orphan leaf,
      # named from the declared aspect above it, as `orphanLeaf` names it.
      shallow = vocab.nesting == null;
      orphanAnchor = if shallow then anchor else vocab.nesting.anchor;
      opaque =
        c:
        (c.__guard or false) == true
        || c ? _type
        || c ? __functor
        || T.isTerm c
        || T.isRefusal c
        || isTypedAspect c;
      first = builtins.foldl' (acc: r: if acc == null then r else acc) null;
      go =
        gated: depth: run: w:
        let
          u = removeAttrs w declared;
          here = "aspect `${prelude.concatStringsSep "." (anchor ++ run)}`";
          # a slow path, entered only where some undeclared value is an attrset or the position is deep
          each =
            f:
            first (
              map (k: if builtins.isAttrs u.${k} && opaque u.${k} then null else f k u.${k}) (
                builtins.attrNames u
              )
            );
          nest =
            g: k: c:
            if builtins.isAttrs c then go g (depth + 1) (run ++ [ k ]) c else null;
        in
        if depth > GT.maxLiftDepth || u == { } then
          null
        else if gated && !vocab.recursiveClosed then
          let
            bad = builtins.attrNames (removeAttrs u vocab.freeformKeys);
          in
          if bad != [ ] then
            closedGateRefusal here (builtins.head bad)
          else if deep then
            each (nest false)
          else
            null
        else if !deep then
          null
        else if gated then
          each (k: c: if builtins.isAttrs c then nest true k c else recursiveGateRefusal here k)
        else if run == [ ] && shallow && !(builtins.any builtins.isAttrs (builtins.attrValues u)) then
          null
        else
          each (
            k: c:
            if builtins.isAttrs c then
              nest false k c
            else if c == null || builtins.isFunction c || (run == [ ] && shallow) then
              null
            else
              orphanLeafText vocab orphanAnchor (anchor ++ run ++ [ k ]) c
          );
    in
    if builtins.isAttrs v && !(opaque v) then go vocab.closedKeys 0 [ ] v else null;

  # hasClassContent v : does this class VALUE carry a definition. The has-content fact `classOptions`
  # below makes representable, NAMED here so a consumer composes with it instead of re-deriving it
  # privately — ADR-0012 clause 2: every derived view has a name and a defining query at its source,
  # or it is not a view. The companion of `keyCategory`, and deliberately the same thin shape: a key
  # is a class WITH content when `keyCategory cnf k == "class" && hasClassContent entry.${k}`, two
  # composable primitives rather than one composite that also takes the cnf and the entry.
  #
  # BOTH CLAUSES ARE LOAD-BEARING, and the second is not incidental to the first.
  #   `v != null` is this library's own representation of absence (`classOptions`, below).
  #   The attrset arm is the FABRICATED EMPTY deferredModule — a module carrying nothing, the state
  #   ADR-0028's Rider hazard turns on. This library never PRODUCES it (that is the whole point of
  #   the `null` default), but the predicate is exported, so it answers for values it did not build:
  #   a registry handed in directly, or another representation of emptiness arriving from a
  #   framework. A consumer that realizes on the mere DECLARATION is the defect, whichever way the
  #   emptiness was spelled, so the exported predicate excludes both spellings rather than only the
  #   one this library happens to emit. The test is on the WHOLE key set, not on `imports` alone, so
  #   a module carrying a definition beside an empty `imports` still counts as content.
  #
  # DOMAIN: class VALUES only. An undeclared key never reaches here — it falls through to the
  # freeform fallback and becomes a nested aspect (it has a `name`), a different node kind entirely.
  #
  # WHAT IT DOES NOT ANSWER: whether the merged module carries non-vacuous FIELDS. A class declared
  # with an empty def (`aspects.x.classKey = { }`) reads `true`, identically to real content, because
  # the deferredModule merge wraps any non-null def into a one-entry `imports` list regardless of
  # that def's own contents. Telling those two apart would mean forcing the deferred body, which is
  # exactly the invariant `test-inspection-does-not-force-class-body` holds. The question this
  # predicate answers is "was this class key given a defining module", and that is the question a
  # delivery projection needs.
  #
  # LAZINESS: forces the value's own outermost tag, its top-level key set, and (on the fabricated
  # shape alone) one list's spine. Never the deferred body.
  hasClassContent =
    v: v != null && !(builtins.isAttrs v && builtins.attrNames v == [ "imports" ] && v.imports == [ ]);

  # labelEntry cnf { loc; file; folded; } entry : an applied entry (an instance's fired body) with each
  # class value placed and labelled. Two steps per class value, in order:
  #   1. a class-ROOT `mkIf` is discharged (`true` -> its content, recursively; `false` -> null, the
  #      class's absence), and nothing else: `mkOverride`, `mkOrder` and `mkMerge` stay at the root,
  #      because they rank against sibling definitions and the terminal ranks them;
  #   2. the value takes the shape the static fold gives one definition (gen-merge `deferredModule`):
  #      `{ imports = [ { _file = "<file>, via option <loc>.<class>"; imports = [ v ]; } ]; }`, inline
  #      content at `<loc>.includes.<i>.<class>`. So a part stands at one import depth whether a plain
  #      definition or a function wrote it, and a terminal, which reads shallow modules first, keeps the
  #      authored order. The value itself is as authored: its own `_file`, function or root `mkOverride`
  #      is read by the module system. A value with no content (`hasClassContent`) is returned as it is.
  # `folded`: which of the entry's own class keys lib/guard.nix `contentLaw` has already folded by the class's declared
  # type, so that they have their depth: a Boolean for all of them (a guard carrier's: yes), or `<class key> -> bool`
  # where aspect modules wrote beside a lone guard. The raw `includes` elements are not folded.
  # Covered: the entry's own class keys and, recursively, those of its key-less unnamed plain inline
  # `includes` elements. Named content, guards, references, terms and keyed elements are as authored.
  labelEntry =
    cnf:
    let
      category = keyCategory cnf;
      place =
        F: v:
        if hasClassContent v then
          {
            imports = [
              {
                _file = F;
                imports = [ v ];
              }
            ];
          }
        else
          v;
      # what a body holds and the merge of the body goes through: no reference, guard or term
      written = e: builtins.isAttrs e && unmarked e;
      unmarked = e: !(e ? _type) && (e.__guard or false) != true && !(e ? __bodyTerm) && (e.__keyRef or false) != true;
      # an element of a list: content written there, or in the aspect a finished value came from. A finished aspect given by value is a
      # reference, and its site counts it.
      isContent = x: written x && (!(x ? id_hash) || x ? key && lifted.isContentKey x.key);
      # An element is an aspect of its own: a priority on its whole class value ranks inside it (ADR-0029). At a declared aspect the terminal ranks it.
      settled = v: if builtins.isAttrs v && (v._type or null) == "override" then settled (discharge v.content) else v;
      isElement = loc: builtins.head loc == "<instance>" || builtins.elem "includes" (builtins.tail loc);
      # a class-key `mkIf` is a condition on the class DEFINITION, discharged where the class option
      # would discharge it; it ranks against no sibling, so no order or precedence moves
      discharge =
        v:
        if builtins.isAttrs v && (v._type or null) == "if" then
          # gen-merge `dischargeIn`'s arm: a bare `if` on a non-Boolean is a type error `tryEval` cannot catch
          if v.condition == true then
            discharge v.content
          else if v.condition == false then
            null
          else
            throw "‘mkIf’ called with a non-Boolean condition"
        else
          v;
      go =
        merged: folded: loc: file: e:
        let
          cls = builtins.filter (k: category k == "class") (builtins.attrNames e);
          inc = e.includes;
        in
        if cls == [ ] && !(e ? includes) then
          e
        else
          e
          // prelude.genAttrs cls (
            k:
            if (if builtins.isBool folded then folded else folded k) then
              e.${k}
            else
              place "${file}, via option ${builtins.concatStringsSep "." (loc ++ [ k ])}" ((if isElement loc then settled else (v: v)) (discharge e.${k}))
          )
          // (
            if e ? includes && builtins.isList inc then
              {
                includes = prelude.imap0 (
                  i: x:
                  # what the content law's own type merged there (`merged`) has its step
                  if isContent x && !(merged && x ? id_hash) then
                    lifted.asWritten x (go false (x.${lifted.foldedMark} or false) (
                      loc
                      ++ [
                        "includes"
                        (toString i)
                      ]
                    ) file (if x ? ${lifted.foldedMark} then removeAttrs x [ lifted.foldedMark ] else x))
                  else
                    x
                ) inc;
              }
            else
              { }
          );
    in
    {
      loc,
      file,
      element ? false,
      folded,
    }:
    e:
    if builtins.isAttrs e && unmarked e then go (folded == true && !element) folded loc file e else e;

  # The `includes` option's declared default, ONE binding: `graphFacts` reads it for a member of a
  # directly-supplied registry, which bypasses this type and so lacks the key the type always supplies.
  includesDefault = [ ];

  lifted = import ./place-lifted.nix { inherit prelude merge; };
  # A lifted node as an element of `includes`. It is declared where its function was written (`slot`, the function's own
  # identifier), so what stands before it in the list, or in another definition, does not move its id.
  liftedElement =
    elemType: loc: node:
    let
      placed = elemType.merge loc [
        {
          file = "<lifted>";
          value = removeAttrs node [
            "slot"
            "holds"
          ];
          declAt = [ { lifted = node.slot; } ];
        }
      ];
    in
    # the slot it left, read by gen-delivery where the element cannot be delivered
    if node ? holds then
      placed
      // {
        meta = placed.meta // {
          inherit (node) holds;
        };
      }
    else
      placed;

  # Aspect entry submodule.
  # Structural options (name, includes, meta) give each aspect identity.
  # Each DECLARED aspect key gets its option built generically FROM cnf.keySemantics:
  #   class   → deferredModule option (lazy class content; inspectable before forcing)
  #   channel → raw passthrough (mkOption { type = raw; default = null; }); value rides verbatim
  #   facet   → the entry's own bare `option`, or a full `module` mounted via imports
  # A key that isn't declared and isn't structural falls through the freeform fallback → a nested
  # aspect (gets identity). No hardcoded class arm: a class is just a keySemantics category.
  # cnf.aspectModules still extends with pipeline-specific options AND carries gen-schema's
  # __defsModule seam (schema.nix injects config.schema.aspect.__defsModule into it), so it MUST
  # stay live in `imports` even though per-key channels no longer ride it: it rides the unkeyed
  # payload module beside the keyed core, so two declarations' lists concatenate.
  # `nesting` is the aspect's own position (`aspectType`, above): its freeform slot's elements are
  # anchored at this aspect's loc when it is declared, and inherit its anchor, `deep`, when it is not.
  aspectSubmodule = cnf: aspectSubmoduleAt cnf null;
  # the aspect submodule of the reading without a guard: every definition of an aspect passes `guardlessModule`
  guardlessSubmodule =
    payloads: modules:
    let
      sub = merge.submodule modules;
    in
    entryCoercedWith { entry = d: guardlessModule payloads (sub.nests.entry d); } sub (d: d);
  aspectSubmoduleAt =
    cnf: nesting:
    let
      ks = cnf.keySemantics;
      # categoryOf e : "class" | "channel" | "facet" | null — the TOTAL classifier the option
      # construction partitions on; null = malformed. Validation is LAZY and PER KEY (den-hoag-2ejx):
      # a malformed entry must refuse where its key is read, never while reading an unrelated
      # aspect's `name` — a deepSeq of checkCategory over every entry made one bad declaration poison
      # every read of every aspect. It also must not silently never-match a keyOf filter, so a
      # malformed key is not dropped: it gets `refusedOptions` below.
      categoryOf =
        e:
        if builtins.isAttrs e && e ? category && builtins.elem e.category validCategories then
          e.category
        else
          null;
      keyOf = category: builtins.attrNames (prelude.filterAttrs (_: e: categoryOf e == category) ks);
      # A malformed key stays DECLARED (so it neither falls through to the freeform fallback nor
      # trips the closed-key gate) and its value is checkCategory's named refusal: reading or
      # forcing that key on any aspect throws it, catchably, and nothing else does.
      refusedOptions = prelude.genAttrs (keyOf null) (
        k:
        merge.mkOption {
          description = "Malformed keySemantics key `${k}` (refuses by name when read)";
          default = null;
          type = t.raw;
          apply = _: checkCategory k ks.${k};
        }
      );
      # A declared class with no content reads `null`, never an empty deferredModule. Absence must be
      # REPRESENTABLE in the value: a `{ }` default merges to `{ imports = [ { } ]; }`, which is
      # shape-indistinguishable from real content, so a delivery class would realize on the mere
      # DECLARATION (ADR-0028's Rider: a delivery class realizes only on declared content, never on
      # structural shape). The distinction does survive in the deferredModule's `_file` marker, but
      # recovering it there is a repair that sniffs a fabricated intermediate and binds a consumer to
      # merge-internal diagnostic text — `null` is the construction in which the intermediate never
      # forms. `channelOptions` below already represents absence this way.
      classOptions = prelude.genAttrs (keyOf "class") (
        _:
        merge.mkOption {
          description = "Class content (deferred module); `null` when the class is declared but never given content";
          default = null;
          type = classContentType;
        }
      );
      channelOptions = prelude.genAttrs (keyOf "channel") (
        name:
        ks.${name}.option or (merge.mkOption {
          description = "Channel `${name}` (default raw passthrough)";
          default = null;
          type = t.raw;
        })
      );
      facetOptions = prelude.mapAttrs (_: e: e.option) (
        prelude.filterAttrs (_: e: categoryOf e == "facet" && e ? option) ks
      );
      facetModules = prelude.mapAttrsToList (_: e: e.module) (
        prelude.filterAttrs (_: e: categoryOf e == "facet" && e ? module) ks
      );
      # the keyed core's cnf: its identity content, the merged lists empty (lib/cnf.nix regimes)
      corePayload =
        (cnfFunctor "gen-aspects.aspectSubmodule" cnf (
          if nesting == null then { } else { inherit nesting; }
        ) null).payload;
      listsEmpty = cnf.aspectModules == [ ] && cnf.metaModules == [ ];
      # Built once per cnf: it reads neither the aspect's path nor its name nor its definitions.
      fullElem = includesElemType cnf;
      fullIncludes = t.listOf fullElem;
      # the table a framework's loader hands lifted nodes over in, null where none is mounted
      table = lifted.tableOf cnf;
      # `meta` keeps a type in both modules: a nested option (`options.meta.<name>`) is admitted only
      # where every declaration of `meta` states one.
      meta = merge.submodule {
        freeformType = t.lazyAttrsOf t.raw;
      };
      metaModulesType = merge.submodule { imports = cnf.metaModules; };
      freeformOf =
        prefix:
        let
          below =
            if nesting == null then
              {
                anchor = prefix;
                deep = false;
              }
            else if nesting ? off then
              {
                anchor = nesting.anchor or prefix;
                deep = nesting ? anchor;
                inherit (nesting) off;
              }
            else
              {
                inherit (nesting) anchor;
                deep = true;
              };
        in
        aspectsUnderWith (if cnf.closedKeys then gatedFreeformElem cnf below else aspectTypeAt cnf below);
    in
    (if cnf.unguarded or false then guardlessSubmodule cnf.payloads else merge.submodule) (
      [
        (keyedConstruction "gen-aspects-aspect" corePayload (
          {
            name,
            config,
            _prefix ? [ ],
            ...
          }@args:
          let
            # The type's identity values, computed once: the option's default and its write check share them.
            # A tree position's declared path is `_prefix`; a `meta.loc` that says otherwise (an mkForce'd
            # write) is refused here, where key and id read it.
            treeLoc =
              if _prefix != [ ] && !(builtins.elem "includes" (builtins.tail _prefix)) then _prefix else null;
            locChecked =
              treeLoc == null
              || (config.meta.loc or null) == treeLoc
              || throw "gen-aspects: the option `${
                merge.showOption (
                  _prefix
                  ++ [
                    "meta"
                    "loc"
                  ]
                )
              }' is written by the aspect type; remove the definition.";
            stampedKey = builtins.seq locChecked (identity.rawKey config);
            stampedId = builtins.seq locChecked (mintAspectId cnf.providerPrefix config);
          in
          {
            key = constructionKey "gen-aspects-aspect" corePayload;
            # A type that carries the module lists has one writer per declaration: this module where the
            # lists are empty, the payload module below where they are not. Never both: the two would be
            # joined again for every aspect. So where a list is set the modules belong together: this one,
            # taken alone out of `getSubModules`, leaves `includes` untyped and admits no nested aspect.
            ${if listsEmpty then "freeformType" else null} = freeformOf _prefix;
            config._module.args.aspect = config;
            # __defsModule seam: facet modules first, then aspectModules (which gen-schema's
            # mkAspectModule appends config.schema.aspect.__defsModule into). Dropping the tail breaks
            # schema-declared instance-option propagation.
            imports =
              if nesting ? off && builtins.length _prefix == nesting.off then
                [ (placeheldArgs config args.options) ]
                ++ map (placeheldModule cnf) (
                  facetModules ++ prelude.optional (cnf.schemaDefs != null) cnf.schemaDefs.module
                )
              else if cnf.unguarded or false then
                map (guardlessModule cnf.payloads) (
                  facetModules ++ prelude.optional (cnf.schemaDefs != null) cnf.schemaDefs.module
                )
              else
                facetModules ++ prelude.optional (cnf.schemaDefs != null) cnf.schemaDefs.module;

            # A-IDENT (intrinsic path identity): the aspect's option path — the eval `_prefix`
            # gen-merge threads into every module body (= the merge `loc`) — IS the identity. The
            # top container (`aspectsRoot`) re-roots the mount away, so `_prefix` here is
            # CONTAINER-RELATIVE (2b, owner ruling): `[ apps media spicetify ]`, no mount segment.
            # Stamped here as `meta.loc`, the DECLARED PATH and the one identity input (identity
            # design §1): `identity.aspectKey` reads `pathKey meta.loc`, never `name` or `meta.aspect-chain`,
            # so the key is path-bearing AT MERGE, born in the type and never reconstructed downstream.
            # Distinct paths ⇒ distinct keys (fixes the name-only collapse: hardware.cpu.intel ≠
            # hardware.gpu.intel). The relative path UNIFIES with the guard branch (also loc-keyed and
            # re-rooted, `aspectType`'s `__guard` branch), is origin-invariant (§3a: the container root
            # is the proto-namespace root; an origin qualifier prepends additively), and byte-matches
            # den-hoag's root-relative `__provider`. `name` (`last _prefix` by default) and
            # `meta.aspect-chain` (`init _prefix`) are its RENDERINGS: a caller may set `name`, which moves
            # no identity, and a chain that contradicts the declared path refuses by name at `aspectKey`
            # (identity design Q4). The type is the one writer of `meta.loc`, `key` and `id_hash` (see
            # `isTypedAspect`): a typed value carried by value (an include, an alias at a tree position)
            # is passed through as a reference and never re-merged against these definitions.
            #
            # No `meta.loc` here at the container root (`prefix == [ ]`), which declares nothing, nor on
            # an element written in an `includes` list, whose `meta.loc` its include member's stamp writes
            # (`stampIncludeSite`, `stampUnnamed`, `restampCopy`); the same `includes`-past-the-first test
            # `facts.nix`' `isIncludeContent` reads. Such an element's tree is evaluated at its DECLARED
            # position (`includeEntryCoercedAt`), so its `_prefix`, and the `name` and `aspect-chain`
            # rendered from it, name the declaration and never move with module order (ADR-0034's
            # den-module rider); an unnamed element's default `name` is its declaration-address segment.
            # That holds in gen's engine; under a nixpkgs mount an unnamed element's declaration address is
            # its position in nixpkgs' hand-over order and moves with it (see `declSegment` above).
            config.meta = {
              aspect-chain = merge.mkDefault (if _prefix == [ ] then [ ] else prelude.init _prefix);
            }
            // prelude.optionalAttrs (treeLoc != null) { loc = treeLoc; };

            options = {
              name = merge.mkOption {
                description = "Aspect name";
                default = name;
                type = t.str;
              };

              description = merge.mkOption {
                description = "Aspect description";
                default = "Aspect ${name}";
                type = t.str;
              };

              # Not `readOnly`: a readOnly option counts its default as a setting, as nixpkgs does, so a write
              # equal to the stamped value would be refused by gen-merge's generic message. The `apply` is
              # the enforcer, accepting the equal write and refusing any other by name (den-hoag-1gv6r).
              key = merge.mkOption {
                internal = true;
                type = t.str;
                default = stampedKey;
                apply =
                  v:
                  if v == stampedKey then
                    v
                  else
                    throw "gen-aspects: the option `${
                      merge.showOption (_prefix ++ [ "key" ])
                    }' is written by the aspect type; remove the definition.";
              };

              # Convenience content-address on plain submodules, mirroring gen-schema's `id_hash` — computed
              # via the SAME exported `aspectId` (no second formula). Wrapped-fn / guard aspects are bare
              # records (no submodule, no option); consumers id them uniformly via `aspects.aspectId`.
              id_hash = merge.mkOption {
                internal = true;
                type = t.str;
                default = stampedId;
                apply =
                  v:
                  if v == stampedId then
                    v
                  else
                    throw "gen-aspects: the option `${
                      merge.showOption (_prefix ++ [ "id_hash" ])
                    }' is written by the aspect type; remove the definition.";
              };

              meta = merge.mkOption {
                description = "Aspect metadata";
                default = { };
                type = meta;
              };

              includes = merge.mkOption {
                description = "Aspects to include";
                ${if listsEmpty then "type" else null} = fullIncludes;
                default = includesDefault;
              };
            }
            // classOptions
            // channelOptions
            // facetOptions
            // refusedOptions;
          }
        ))
      ]
      ++
        prelude.optional (!listsEmpty)
          # the cnf's MERGED payload, unkeyed: two declarations' module lists concatenate (lib/cnf.nix),
          # here and, through the per-cnf relation, at the positions whose types carry the cnf
          (
            {
              _prefix ? [ ],
              config,
              options,
              ...
            }:
            {
              imports =
                if nesting ? off && builtins.length _prefix == nesting.off then
                  map (placeheldModule cnf) cnf.aspectModules
                else if cnf.unguarded or false then
                  map (guardlessModule cnf.payloads) cnf.aspectModules
                else
                  cnf.aspectModules;
              freeformType = freeformOf _prefix;
              options.includes = merge.mkOption (
                {
                  type = fullIncludes;
                }
                // prelude.optionalAttrs (table != null) {
                  apply =
                    v:
                    let
                      handed = config.${table}.handed;
                    in
                    # the reading without a guard is a module's, which sees the list as written (lib/guard.nix `listedOnly`)
                    if cnf.unguarded or false || !(lifted.hasNodes handed) then
                      v
                    else
                      lifted.place (liftedElement fullElem (_prefix ++ [ "includes" ])) (
                        # an aspect module's priority counts too
                        lifted.ranked options.includes.highestPrio (lifted.entriesOf handed)
                      ) v;
                }
              );
              options.meta = merge.mkOption { type = metaModulesType; };
            }
          )
    );

  # aspectsRoot — the top aspect-container element type. A `lazyAttrsOf aspectType` that
  # RE-ROOTS: each first-level aspect is merged at `prefix = [ key ]` (NOT `containerLoc ++
  # [ key ]`), so the module-system mount segment (the option this container is mounted under —
  # `aspects`, or `den/aspects` in den) is dropped and A-IDENT identity is CONTAINER-RELATIVE
  # (2b, owner ruling 2026-07-13). Descendants keep accumulating relative through
  # `aspectSubmodule`'s own freeform (`aspectsUnderWith (aspectType cnf)`, still additive), so a deep
  # aspect keys as `apps/media/spicetify` — origin-invariant (§3a north-star: the container root
  # IS the proto-namespace root; an origin qualifier prepends additively) and byte-matching
  # den-hoag's root-relative `__provider` reconstruction. The reset is a per-container `mergeDefs
  # [ key ]` — no mount-depth arithmetic (portable across consumers), a uniform reset that keeps
  # plain and guard aspects in ONE relative namespace (collision law: plain+guard at the same
  # path dedup). MUST wrap only the TOP container, never `aspectSubmodule`'s nested freeform
  # (which must stay additive, else every level would reset to `[ ]` → name-only collapse).
  #
  # Element-parameterised, like gen-merge's own `attrsOfWith` (lib/types.nix, `attrsOf`/`lazyAttrsOf`):
  # a container that CARRIES an element type owes the nixpkgs sub-protocol over that element
  # (getSubOptions/getSubModules/substSubModules), and `substSubModules` can only answer by rebuilding
  # ITSELF over the substituted element — so the constructor has to take the element, not `cnf`.
  # The protocol's own defaults for those three (`{ }` / null / `_m: null`) are a LEAF's answers: on a
  # wrapper they report "declares nothing" indistinguishably from "protocol unimplemented here", which
  # is the ambiguity a supplied field cannot fall into.
  #
  # `getSubOptions` threads the caller's prefix (`prefix ++ [ "<name>" ]`, the per-key placeholder
  # segment) rather than re-rooting the way `merge` does. The two are not in tension: this type keeps
  # two distinct path notions, and each half reports the one it owns. `getSubOptions` is the ADDRESS —
  # where a consumer writes the value, which is still under the mount (`den.aspects.<name>.…`); the
  # re-rooting governs the merged aspect's IDENTITY (`key`, `meta.aspect-chain`), which `merge` derives
  # from its own re-rooted loc and which no introspection answer reports. Dropping the mount here would
  # hand an introspecting consumer an address that resolves nowhere.
  #
  # `getSubModules`/`substSubModules` propagate whatever the element answers. With `aspectType` as the
  # element that is `null` / a rebuild over `null`. That is not because a dispatcher cannot name a
  # module set: nixpkgs' `attrTag` dispatches and names one, rebuilding itself. `aspectType` is Palmer's
  # flat dispatching type, whose `aspectSubmodule` branch carries a module set while its guard and
  # wrapped-fn branches do not, and `null` is ITS answer for what a non-null one would set off: gen-merge
  # derives `carries.moduleSet` from `getSubModules` alone, so the element would cross the carries
  # boundary; gen-merge's identity walk stops at an element carrying no element and no module set, and
  # would otherwise descend into aspects and read them as `id_hash` instances; and nixpkgs'
  # `fixupOptionType` would `substSubModules` the type, which delegated to the branch swaps the
  # dispatcher for a bare submodule and drops the guard and wrapped-fn branches. (Its `getSubOptions`
  # does answer, with that branch's options: that field sets off none of the three.) nixpkgs
  # calls `substSubModules` only where `getSubModules != null` (`fixupOptionType`, lib/modules.nix), so
  # the rebuild is live exactly when the element really does carry modules.
  #
  # Both propagations are guarded the way `attrsOfWith`/`listOf` guard theirs: an element that carries
  # no protocol AT ALL — a gen-types PARAMETRIC leaf (`enum`/`struct`/`union`) reaches the unified
  # namespace as a bare constructor and is never protocol-completed — must answer "nothing to
  # substitute" rather than abort on a missing attribute. `or null` covers the read; the `?` test
  # covers the rebuild, which falls back to the element unchanged.
  # Merges two ELEMENT types for `aspectsRootWith`'s own functor below. `mergeElemTypes` IS that
  # functor's `binOp`, and it is gen-merge's own `mergeTypes` (ADR-0008: one engine), never the
  # element's own foreign `typeMerge`. The difference is the check-family witness: asked directly, a
  # foreign `port`'s `typeMerge` joins `port ∥ int` to bare `int` and nothing sees the dropped check,
  # so `aspectsRoot(port) ∥ aspectsRoot(int)` accepted 70000 (den-hoag-plm1h). Through `mergeTypes`
  # the join is met with every operand (ADR-0039, the meet; den-hoag-rmxbx), so `port`'s check is
  # still owed and 70000 is refused by name at the value (ADR-0025 item 1). gen-schema's `refined`
  # joins its base the same way.
  #
  # ★ IT IS TOTAL ON WHAT IT IS CALLED WITH, and that is a property of the caller, not a guard here:
  # `protoTypeMerge` (gen-merge `lib/interface.nix`) reaches `binOp` only once it has established
  # both operands carry a non-null payload, so a null second operand is a state this function is
  # never handed.
  mergeElemTypes = merge.mergeTypes;

  # `aspectsUnderWith` is an aspect's freeform slot: gen-merge's `lazyAttrsOf`, whose keys read `orOff` definitions.
  # It overlays the split and the threaded fold, as gen-merge's own `partialAttrsOf` does, and a merge (`typeMergeRel`)
  # or a re-carry of it is overlaid again; `substructure.rebuild` is not, and an element's own `check` or `verify` is not
  # read here: an aspect position states neither.
  aspectsUnderWith = elemType: aspectsUnder (t.lazyAttrsOf elemType);
  aspectsUnder =
    base:
    base
    // {
      split =
        loc: defs: map (e: e // { defs = orOff (builtins.head e.step) e.defs; }) (base.split loc defs);
      recarry = c: aspectsUnder (base.recarry c);
      typeMergeRel = base.typeMergeRel // {
        __functor =
          _: other:
          let
            r = base.typeMergeRel other;
          in
          if r ? merged then { merged = aspectsUnder r.merged; } else r;
      };
      mergeDefs = base.mergeDefs // {
        threaded =
          ev: loc: defs:
          builtins.listToAttrs (
            map (e: {
              name = builtins.head e.step;
              value = merge.mergeDefs e.loc {
                mergeDefs = e.type.mergeDefs.threaded (ev // { position = ev.position ++ e.step; });
              } (orOff (builtins.head e.step) e.defs);
            }) (base.split loc defs)
          );
      };
    };
  aspectsRootWith =
    elemType:
    let
      # The container's element positions, stated ONCE (gen-merge's `split`): one per key, each
      # re-rooted at `[ k ]` — drop the container `loc` (the mount) so children are relative — with
      # the position extended by that key. Each key's definitions are collected in ONE pass over the
      # definitions, in definition order: a per-key scan of every definition is O(keys × defs), the
      # 4n² thunks a fired guard carrier paid per aspect (den-hoag-gkar9).
      split =
        _loc: defs:
        let
          byKey = builtins.zipAttrsWith (_: vs: vs) (
            map (
              d:
              builtins.mapAttrs (_: value: {
                inherit (d) file;
                inherit value;
              }) d.value
            ) defs
          );
        in
        map (k: {
          step = [ k ];
          loc = [ k ];
          defs = orOff k byKey.${k};
          type = elemType;
        }) (builtins.attrNames byKey);
      foldWith =
        foldElement: loc: defs:
        builtins.listToAttrs (
          map (e: {
            name = builtins.head e.step;
            value = foldElement e;
          }) (split loc defs)
        );
      functor = {
        name = "aspectsRoot";
        payload = elemType;
        binOp = mergeElemTypes;
        type = aspectsRootWith;
      };
      # The protocol's reading of that functor against a partner's (gen-merge `protoTypeMerge`, over
      # this one functor): two roots merge when their elements do, rebuilt over the merged element.
      typeMerge =
        f:
        let
          merged =
            if !(builtins.isAttrs f) || (f.name or null) != "aspectsRoot" || (f.payload or null) == null then
              null
            else
              mergeElemTypes elemType f.payload;
        in
        if merged == null then null else aspectsRootWith merged;
    in
    merge.types.defineType {
      name = "aspectsRoot";
      inherit elemType split;
      carries.element = elemType;
      recarry = c: aspectsRootWith c.element;
      # THE FIX (den-hoag-a0gc): a descriptor that states NO relation of its own gets the protocol's
      # nullary one, which merges ANY two same-named operands unconditionally — two `aspectsRoot`
      # declarations typeMerged on the CONTAINER'S NAME ALONE, blind to their elements, the
      # silent-collision shape den-hoag-k1uv named one layer down. Stating `functor` here is the
      # elemTypeFunctor pattern: `payload` carries the element type, `binOp` decides whether two
      # elements merge (via `mergeElemTypes`, recursively), and `type` rebuilds this same container
      # over the merged element on success.
      #
      # ★★ WHY STATING IT IS ENOUGH: gen-merge's export publishes a relation its author STATED
      # (`retainedRelation`, the owner's 2026-09-08 fork-1 ruling) rather than deriving one from
      # `carries`, so what is stated here is what a foreign engine reads back, and gen's own relation
      # is the same functor read against the partner's (`statedRelation`). ⇒ THAT RULING IS WHAT
      # A FUTURE PIN BUMP MUST BE CHECKED AGAINST. The revision itself belongs to the lock, which is
      # the coordinate; a rev written into this comment is a figure that decays the moment the relock
      # runs.
      inherit (statedRelation "aspectsRoot" functor typeMerge) typeMergeRel retainedRelation;
      substructure = {
        declares = prefix: elemType.getSubOptions (prefix ++ [ "<name>" ]);
        modules = elemType.getSubModules or null;
        rebuild =
          m: aspectsRootWith (if elemType ? substSubModules then elemType.substSubModules m else elemType);
      };
      # Each element folds through the engine's fold, called or threaded. The threaded one is the
      # engine's threaded twin composed from its published halves: the called spine (`mergeDefs`)
      # over the element whose fold is its threaded form, with the position extended by the key.
      mergeDefs = {
        __functor = _: foldWith (e: merge.mergeDefs e.loc e.type e.defs);
        threaded =
          ev:
          foldWith (
            e:
            merge.mergeDefs e.loc (
              if builtins.isAttrs e.type && e.type ? mergeDefs.threaded then
                e.type // { mergeDefs = e.type.mergeDefs.threaded (ev // { position = ev.position ++ e.step; }); }
              else
                e.type
            ) e.defs
          );
      };
    };
  aspectsRoot = cnf: aspectsRootWith (aspectType cnf);

  # Top-level aspect container. Provides fixpoint: aspects can reference siblings.
  # Freeform is `aspectsRoot` (re-rooting) so nested identity is container-relative (A-IDENT 2b).
  aspectsType =
    cnf:
    merge.submodule (
      { config, ... }:
      {
        freeformType = aspectsRoot cnf;
        config._module.args.aspects = config;
      }
    );

in
{
  # PUBLIC entry points — every export whose first argument is a `cnf` takes it through `cnfDoor`
  # (a `prelude.door` over `checkedEntry`), so a key outside the vocabulary refuses BY NAME here instead of being silently
  # inert. The recursion above (aspectType ↔ aspectSubmodule, gatedFreeformElem, includesElemType,
  # aspectsRoot's per-key mergeDefs) refers to the LOCAL bindings, which already hold a constructed
  # record: the check runs once per consumer call, not once per aspect node.
  aspectType = cnfDoor prelude "gen-aspects.aspectType" aspectType;
  aspectSubmodule = cnfDoor prelude "gen-aspects.aspectSubmodule" aspectSubmodule;
  aspectsType = cnfDoor prelude "gen-aspects.aspectsType" aspectsType;
  aspectsRoot = cnfDoor prelude "gen-aspects.aspectsRoot" aspectsRoot;
  aspectOrFn = cnfDoor prelude "gen-aspects.aspectOrFn" aspectOrFn;
  mkIsModuleFn = cnfDoor prelude "gen-aspects.mkIsModuleFn" mkIsModuleFn;
  keyCategory = cnfDoor prelude "gen-aspects.keyCategory" keyCategory;
  # Not entry points, and the reason is structural rather than per-name: `canTake` carries no
  # configuration at all, `aspectId` takes an origin path, `hasClassContent`'s is a class value, and
  # `structuralKeys` is a value.
  inherit
    canTake
    aspectId
    hasClassContent
    labelEntry
    includesDefault
    namedSegment
    isTypedAspect
    GT
    classContentType
    ;
  structuralKeys = nativeStructuralKeys;
  # For the ci-side cell on the refusal (`ci/tests/nested-include-identity.nix`), NOT re-exported from
  # `lib/default.nix`: no published route reaches `unnamedSite` without an address.
  inherit unnamedSite siteRefusal carrierPositions;
  inherit (lifted)
    tableMount
    returnedMark
    mayHoldSlot
    arriving
    ;
  # For the ci-side cells straddling the guard carrier's positions budget and asserting its refusal's
  # text, NOT re-exported from `lib/default.nix`: a consumer reads the refusal, never renders it.
  inherit identityDepth positionsDepthRefusal;
  # the construction key, for `mkAspectModule` (lib/schema.nix)
  inherit keyedConstruction constructionKey;
  # for the guard carrier's content law (lib/guard.nix)
  inherit
    orEmpty
    placeholderName
    placeheldNames
    keyVocab
    survives
    ;
  constructionPayload = name: cnf: (cnfFunctor name cnf { } null).payload;
}
