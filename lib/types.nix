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
  isDrv = import ./is-derivation.nix;
  # the options every aspect has that are text, as the submodule declares them (`aspectSubmoduleAt`)
  textOptions = {
    name = t.str;
    description = t.str;
  };
  ownPlainOptions = (import ./plain-options.nix).plainIn (
    builtins.mapAttrs (_: type: [ { inherit type; } ]) textOptions
  );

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
  # What its type says of one, and an edit does not (lib/typed-with.nix).
  typedWith = import ./typed-with.nix;
  submoduleSaying = nesting: modules: typedWith.fold nesting (merge.submodule modules);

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
  isContentCopy =
    v:
    let
      chain = v.meta.aspect-chain or null;
    in
    builtins.isList chain && chain != [ ] && builtins.elem "includes" (builtins.tail chain);
  # What it was typed with beyond the options of its type here stays an option of it.
  restampCopy =
    keyLaws: cnf: d:
    let
      v = d.value;
      more = removeAttrs (prelude.genAttrs v.meta.__typed.names or [ ] (
        _: merge.mkOption { type = t.raw; }
      )) (optionNames keyLaws cnf);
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
          ${if more == { } then null else "options"} = more;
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
  # at a declaration site does not state, so that type's construction is the cnf's alone. `stated` is the relation's
  # `parameters`, `join` and `rebuild`, or `null` where only the construction's payload is read.
  cnfFunctor =
    name: cnf: minted: stated: self:
    let
      c = cnfConstruction cnf;
      components = c // {
        minted = c.minted // minted;
      };
    in
    schema.constructionRelation (if stated == null then components else components // stated) name self;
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
    name: keyLaws: cnf: minted: rebuild: self:
    let
      functor = cnfFunctor name cnf minted {
        # what two types of one cnf may still differ in: the module lists, and where the type stands
        parameters = {
          modules = prelude.genAttrs mergedKeys (k: cnf.${k});
          position =
            if minted ? nesting then
              "the freeform slot ${
                if minted.nesting.deep then "nested below" else "of"
              } `${merge.showOption minted.nesting.anchor}`"
            else
              null;
        };
        # the lists concatenate in operand order, as a nixpkgs submodule's `modules` do
        join = a: b: { modules = builtins.mapAttrs (k: l: l ++ b.modules.${k}) a.modules; };
        # A caller may edit the payload before applying functor.type.
        rebuild =
          p:
          let
            # `withModules`, written out: this is asked at each redeclaration
            c =
              cnf
              // (
                p.modules
                // {
                  __modules = moduleAccount.of (extendCnf cnf p.modules);
                }
              );
          in
          rebuild (if p.modules ? keySemantics then keyLawsOf c else keyLaws) c;
      } self;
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
      [ (builtins.head defs // { value = { }; }) ];
  orOff =
    k: defs:
    if builtins.any (d: survives d.value) defs || prelude.hasPrefix "__" k then
      defs
    else
      [ (builtins.head defs // { value = switchedOff; }) ];
  switchedOff = merge.mkForce (merge.mkMerge [ ]);
  # Its content, as the type's fold receives it. No condition is read to tell it.
  isSwitchedOff = v: (v._type or null) == "merge" && v.contents == [ ];
  # BELOW A SWITCHED-OFF ASPECT (`nesting.off`, the length of its path) every key is written by an aspect module, for
  # nobody else wrote into it. A module that writes a nested key under a condition writes it there again, so a
  # switched-off one is refused as undefined, in gen-merge's words, or the tree would have no end. A live one is an
  # aspect, until its name recurs on the way down: that module writes itself without end, and is refused by name.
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
        v._type != "merge" || builtins.any survives v.contents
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
    name: keyLaws: cnf:
    {
      alternatives,
      recarry,
      rebuild,
      dispatch,
      declares ? _prefix: { },
      minted ? { },
    }:
    let
      rel = cnfRelation name keyLaws cnf minted rebuild self;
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
          entry = d: n.entry (coerce d);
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
              typedWith.stamp null (
                ev.child {
                  inherit (ev) position;
                  inherit nests loc defs;
                }
              )
            else
              sub.mergeDefs.threaded ev loc defs;
        };
      }
    );

  # Palmer's flat type. One type, dispatch in merge, no recursive type construction.
  # A union (above) over its one nesting member, the plain aspect submodule. A module function is a definition of its
  # aspect, as a module is one of a submodule: alone or among several it is applied in the aspect's own fold, so the
  # aspect's modules run once and the function reads the aspect as all its definitions make it.
  #
  # `nesting` is the position's relation to its nearest DECLARATION SITE, carried by the type rather
  # than read off the path (den-hoag-nwshf). `null`: the position is itself declared, which is every
  # aspect-typed position a caller writes (the container root, an `includes` element, an option or
  # facet typed `aspectType`). `{ anchor; deep; }`: the position is an element of an aspect
  # submodule's FREEFORM slot, the one place an undeclared key nests (`aspectSubmoduleAt`), where
  # `anchor` is the declared aspect's own loc and `deep` says the enclosing aspect was itself reached
  # through the freeform slot. A scalar or list at a `deep` position is the orphan leaf `orphanLeaf`
  # refuses; how the key is spelled plays no part.
  aspectType = keyLaws: cnf: aspectTypeAt keyLaws cnf null;
  aspectTypeAt =
    keyLaws: cnf: nesting:
    let
      sub = aspectSubmoduleAt keyLaws cnf nesting;
    in
    aspectTypeOver keyLaws cnf nesting [ sub ];
  aspectTypeOver =
    keyLaws: cnf: nesting: alternatives:
    let
      sub = builtins.elemAt alternatives 0;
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
          # A value that is no attribute set is judged as it is alone at this position: by the recursive
          # closed-key gate above it, then as an orphan leaf.
          {
            kind = "unconditional";
            body =
              if builtins.isAttrs d.value then
                d.value
              else if nesting != null && guardVocab.closedKeys && guardVocab.recursiveClosed then
                throw (
                  recursiveGateRefusal "aspect `${prelude.concatStringsSep "." (prelude.init loc)}`" (
                    prelude.last loc
                  )
                )
              else
                orphanLeaf loc d.value;
          };
      # A module function among guard-shaped siblings is applied where the definitions that fired are folded
      # (`moduleFunctions`, below), never in this evaluation, where no guard has fired: it has no position here.
      # A plain definition contributes its POSITIONS (`positionsOf`, den-hoag-3849t):
      # the `includes` list at each of its aspect positions, and a module function at a nested key in
      # the same coercion, one level down. A guard record contributes nothing here.
      carrierCoerced =
        loc:
        entryCoerced carrierSub (
          d:
          d
          // {
            value =
              if isGuardRecordDef d || !(builtins.isAttrs d.value) || isDrv d.value then
                { }
              else
                positionsOf loc 0 loc d.value;
          }
        );
      # ROUTE (a) (den-hoag-3849t): of a plain definition beside a guard, only its `includes` lists are
      # typed, at every aspect position, and a module function at a nested key is coerced into one.
      # The carrier's content law (lib/guard.nix `contentLaw`) folds `includes` by its declared list,
      # which concatenates without entering its elements, a class key by its declared type and any other
      # key per key; so the typed contribution adds nothing a definition did not write, apart from an
      # empty `includes` at a nested position, and no typed default can meet a fired value. Every other
      # value stays its raw fragment (`remainderOf`).
      declaredKeys = sub.getSubOptions [ ];
      # the vocabulary a guard placed at this position is judged under
      guardVocab = keyVocab cnf (builtins.attrNames declaredKeys) // {
        inherit nesting;
      };
      # an undeclared key of an aspect: a nested aspect position (the freeform slot)
      isNestedKey = k: k != "includes" && !(declaredKeys ? ${k});
      # a value the projection enters: a plain attrset, not a property, a guard record, a functor or a
      # derivation
      isPlainNode =
        v:
        builtins.isAttrs v
        && !(v ? _type)
        && (v.__guard or false) != true
        && !(v ? __functor)
        && !(isDrv v);
      # a functor the typed element refuses by name, as T4's does: a functor-form module function
      # (`functorModuleRefusal`) or a functor context closure (`functorClosureRefusal`); it is coerced as a
      # lambda is, so the refusal names it at its position. A functor with a malformed `__functionArgs` is
      # neither, and is held raw, as the freeform read leaves it.
      isRefusedFunctor = v: isFunctorModuleDef { value = v; } || isFunctorClosureDef { value = v; };
      isCoercible = v: builtins.isFunction v || isRefusedFunctor v;
      # a property wrapper is projected through and kept, so the typed child discharges it as T4 would
      isContentV =
        v:
        builtins.isAttrs v
        && builtins.elem (v._type or null) [
          "if"
          "override"
          "order"
        ];
      isMergeV = v: builtins.isAttrs v && (v._type or null) == "merge";
      # Where an aspect module may write, the firing folds the definitions with the aspect's own type (lib/guard.nix
      # `foldedIn`), which takes a module function at a nested key as the definition it is, so it stays where it was
      # written. Elsewhere the firing keeps its own law, which applies no function, and it is coerced.
      foldsFunctions = guardVocab.modules.active or false;
      isFunctionDef = { value, ... }: builtins.isFunction value;
      ownFunctions = loc: defs: [
        {
          f = {
            kind = "unconditional";
            coerced = true;
            ofFunctions = true;
            fires = { };
            body = merge.mkIf false { includes = standingFor loc (builtins.filter isFunctionDef defs); };
          };
          file = null;
        }
      ];
      # The typed positions as the carrier shows them: themselves, and for who reads where closures are registered (gen-rules
      # opens a property to its content) the list with what stands for the functions at nested keys.
      shown =
        loc: defs: typed:
        typed
        // {
          _type = "if";
          condition = true;
          content = typed // {
            includes =
              let
                list = typed.includes or [ ];
              in
              (if builtins.isList list then list else list.content or [ ])
              ++ standingFor loc (builtins.filter (d: !(isFunctionDef d)) defs);
          };
        };
      # whether a plain definition has a position
      hasPositions =
        loc:
        builtins.any (
          { value, ... }:
          builtins.isAttrs value
          && (value.__guard or false) != true
          && !(isDrv value)
          && positionsOf loc 0 loc value != { }
        );
      # WHAT STANDS FOR THE MODULE FUNCTIONS IN THE CARRIER AS IT IS DECLARED. gen-rules registers a closure in a function's
      # result with the aspect the function is applied in, and reads the carrier's typed elements to find it. So each
      # function has an element here, applied by itself with no guard fired. It is content of nobody: the fragment that
      # holds them is switched off, and the firing takes the functions themselves. So what such a closure reads of `config`
      # is no instance's, and is refused; where the closures themselves depend on it, none is registered.
      #
      # Nobody searches the definitions for a function at a nested key to make it. Where there may be one, the fragment of their
      # typed positions shows it beside them to whoever looks for a closure, and is fired without it (`fires`), so
      # that no instance has more to fire. One of the carrier's own aspect is a definition that always holds, and has a
      # fragment; a carrier that holds it has no identity (lib/identity.nix).
      standingFor =
        loc: defs:
        let
          applied =
            at: d:
            builtins.mapAttrs
              (
                _: v:
                let
                  r = builtins.tryEval v;
                in
                if r.success then r.value else { }
              )
              (merge.evalModuleTree { prefix = at; } (
                sub.getSubModules
                ++ [
                  {
                    _file = d.file or "<unknown-file>";
                    config._module.args.name = prelude.last at;
                    imports = [
                      (moduleAccount.applied {
                        loc = at;
                        visible = builtins.mapAttrs (
                          k: v:
                          if k == "name" then
                            v
                          else
                            throw "gen-aspects: aspect `${prelude.concatStringsSep "." at}`: a function at a class key or in the list that a module function of this aspect returns reads `config.${k}`. The aspect has definitions with a guard, and the closure is registered before any of them fires, so it would read a value that is no instance's. Write that function in a definition of its own, or read the value in the module function's own content."
                        );
                        returned = v: v;
                      } d.value)
                    ];
                  }
                ]
              )).config;
          standing =
            at: d:
            let
              v = d.value;
            in
            if builtins.isFunction v then
              [ (applied at d) ]
            else if !foldsFunctions || builtins.length at - builtins.length loc > identityDepth then
              [ ]
            else if isContentV v then
              standing at (d // { value = v.content; })
            else if isMergeV v then
              builtins.concatMap (value: standing at (d // { inherit value; })) v.contents
            else if isPlainNode v then
              builtins.concatMap (k: standing (at ++ [ k ]) (d // { value = v.${k}; })) (
                builtins.attrNames (removeAttrs v guardVocab.declared)
              )
            else
              [ ];
        in
        builtins.concatMap (standing loc) defs;
      # a nested value's positions: a module function is coerced, a property is projected through
      # keeping its wrapper, a plain node recurses, and anything else has none. Every call spends one
      # unit of `identityDepth`, property wrappers included (a wrapper holding itself is a cycle with no
      # `positionsOf` frame); `root` is the carrier's aspect, which the refusal names.
      posVal =
        root: depth: loc: x:
        if depth > identityDepth then
          throw (positionsDepthRefusal root)
        else if isCoercible x then
          # A function that the fold takes where it stands says nothing here. It is a position all the same, so that an
          # aspect with no position is known to hold no such function (`carrierFragments`).
          if foldsFunctions && builtins.isFunction x then merge.mkIf false { } else { includes = [ x ]; }
        else if isContentV x then
          (
            let
              c = posVal root (depth + 1) loc x.content;
            in
            if c == { } then { } else x // { content = c; }
          )
        else if isMergeV x then
          (
            let
              cs = builtins.filter (c: c != { }) (map (posVal root (depth + 1) loc) x.contents);
            in
            if cs == [ ] then { } else x // { contents = cs; }
          )
        else if isPlainNode x then
          positionsOf root depth loc x
        else
          { };
      # the `includes` lists of a plain value's aspect positions, and its nested module functions coerced
      positionsOf =
        root: depth: loc: v:
        prelude.optionalAttrs (v ? includes) { inherit (v) includes; }
        // prelude.filterAttrs (_: x: x != { }) (
          prelude.mapAttrs (k: posVal root (depth + 1) (loc ++ [ k ])) (
            prelude.filterAttrs (k: _: isNestedKey k) v
          )
        );
      # The rest of a plain definition placed at `root`, held raw: every declared key and every value that is not
      # a position. `defs` are the carrier's definitions.
      #
      # An undeclared key is judged here as the freeform slot judges it with no guard beside the definition
      # (`gatedFreeformElem`, `orphanLeaf`), with the same texts. The refusal is the key's own value, so a
      # direct read of the key meets it and one of a sibling key does not; the tree walk meets them all
      # (`judgePlain`). A refused value stands at the default priority, as the value it replaces does, so a
      # definition that loses to another is not judged. `gated`: the closed-key gate holds at the position; `run`: the
      # undeclared keys above it.
      remainderOf =
        defs: root: plain:
        # with declared keys alone there is nothing to judge
        if removeAttrs plain guardVocab.declared == { } then
          removeAttrs plain [ "includes" ]
        else
          let
            inherit (guardVocab) recursiveClosed freeformKeys;
            refused = text: merge.mkOverride 100 (throw text);
            at = run: "aspect `${prelude.concatStringsSep "." (root ++ run)}`";
            anchor = if nesting == null then root else nesting.anchor;
            recursiveRefused = run: refused (recursiveGateRefusal (at (prelude.init run)) (prelude.last run));
            # Whether a plain definition writes an attribute set at `run`: the recursive gate then admits the key,
            # and a function beside the set is coerced.
            namespaceAt =
              run:
              let
                contents =
                  v:
                  if isContentV v then
                    contents v.content
                  else if isMergeV v then
                    builtins.concatMap contents v.contents
                  else
                    [ v ];
              in
              builtins.any builtins.isAttrs (
                builtins.foldl' (
                  vs: k: builtins.concatMap (v: if builtins.isAttrs v && v ? ${k} then contents v.${k} else [ ]) vs
                ) (builtins.concatMap (d: if isGuardRecordDef d then [ ] else contents d.value) defs) run
              );
            remVal =
              gated: run: x:
              if isContentV x then
                x // { content = remVal gated run x.content; }
              else if isMergeV x then
                x // { contents = map (remVal gated run) x.contents; }
              else if isCoercible x then
                if gated && builtins.isFunction x && !(namespaceAt run) then
                  recursiveRefused run
                else if isFunctorModuleDef { value = x; } then
                  refused ((import ./type-refusals.nix { inherit prelude; }).functorModuleRefusal (root ++ run))
                else if isFunctorClosureDef { value = x; } then
                  refused ((import ./type-refusals.nix { inherit prelude; }).functorClosureRefusal (root ++ run))
                else if isClosureDef { value = x; } then
                  refused ((import ./type-refusals.nix { inherit prelude; }).bareClosureRefusal cnf (root ++ run))
                else if foldsFunctions then
                  x
                else
                  # a module function is a position (`posVal`)
                  { }
              else if isPlainNode x then
                remainderAt gated run x
              else if builtins.isAttrs x then
                if (x.__guard or false) == true && !(x ? fragments) then
                  # a guard below an undeclared key: checked as the aspect type checks it at that position
                  builtins.seq ((GT.checkGuardIn (
                    guardVocab
                    // {
                      closedKeys = gated;
                      nesting = {
                        inherit anchor;
                        deep = nesting != null || builtins.length run > 1;
                      };
                    }
                  ) (root ++ run) cnf (at run) x).__refused or null
                  ) x
                else
                  x
              else if !gated && (x == null || nesting == null && builtins.length run == 1) then
                x
              else
                let
                  # What the definitions beside the guards come to at the position above. An aspect that stands there by itself
                  # and was declared at the top is carried as it is with no guard beside it. Where another definition that
                  # no priority takes away writes there too, the two are merged as a new aspect.
                  survivors = contents: valuesOf (at run) (merge.mkMerge contents);
                  above =
                    builtins.foldl'
                      (
                        vs: k:
                        survivors (builtins.concatMap (v: if builtins.isAttrs v && v ? ${k} then [ v.${k} ] else [ ]) vs)
                      )
                      (survivors (builtins.concatMap (d: if isGuardRecordDef d then [ ] else [ d.value ]) defs))
                      (prelude.init run);
                  owner = builtins.head above;
                in
                if
                  builtins.length above == 1
                  && isTypedAspect owner
                  && (
                    if gated then
                      typedWith.isLeft owner (prelude.last run) x
                    else
                      typedWith.isTop owner && owner ? ${prelude.last run}
                  )
                then
                  x
                else if gated then
                  recursiveRefused run
                else
                  refused (orphanLeafText guardVocab anchor (root ++ run) x);
            # An aspect taken by its value keeps the options that it was typed with and what its type left in it.
            remainderAt =
              gated: run: v:
              prelude.mapAttrs (
                k: x:
                if !(isNestedKey k) || typedWith.owns v k then
                  x
                else if
                  gated && !recursiveClosed && !(builtins.elem k freeformKeys) && !(typedWith.isLeft v k x)
                then
                  # refused for its name, whatever defines it and at whatever priority
                  throw (closedGateRefusal (at run) k)
                else if
                  builtins.isAttrs x
                  && (x.__guard or false) == true
                  && !(typedWith.isLeft v k x)
                  && edited.edits x != [ ]
                then
                  # nobody reads it there, so who reads the aspect is told
                  refused (editText (root ++ run ++ [ k ]) (edited.edits x))
                else
                  remVal (gated && recursiveClosed) (run ++ [ k ]) x
              ) (removeAttrs v [ "includes" ]);
          in
          remainderAt guardVocab.closedKeys [ ] plain;
      # THE PLAIN DEFINITIONS OF A CARRIER, JUDGED AS THEY ARE ALONE. The tree walk forces every undeclared key of
      # an aspect, at every depth, and so meets what the freeform slot refuses; it enters no guard leaf, so it
      # meets the refusals `remainderOf` holds by forcing this value (lib/walk.nix). Null, or the refusal. Read
      # by the walk alone: firing the carrier (`instanceOf`) does not judge it, so a direct read of a good key
      # is served as it is with no guard there.
      judgePlain =
        loc: parts:
        let
          open = builtins.filter (
            p: !(builtins.isAttrs p.f.body && removeAttrs p.f.body guardVocab.declared == { })
          ) parts;
        in
        if open == [ ] then
          null
        else
          let
            # The carrier's own law with no guard among the definitions, except that values which are no attribute
            # set merge as the aspect type merges them, so two it accepts are not refused here.
            judgedLaw = import ./content-law.nix {
              inherit
                prelude
                merge
                classContentType
                kindOf
                orEmpty
                mintAspectId
                ;
              # A module function is judged where it is applied, so the definitions beside it are judged without it.
              leaf =
                loc: defs:
                if builtins.any (d: builtins.isFunction d.value) defs then
                  (
                    let
                      others = builtins.filter (d: !(builtins.isFunction d.value)) defs;
                    in
                    if others == [ ] then { } else judged loc others
                  )
                else if builtins.any (d: builtins.isAttrs d.value) defs then
                  merge.types.anything.merge loc defs
                else
                  merge.mergeDefaultOption loc defs;
            };
            guardFields = [
              "condition"
              "body"
              "fragments"
            ];
            # A derivation is carried whole beside a guard, and alone the freeform slot reads it as an aspect, whose
            # `type` is no key of one: judged at that key, so its output is never read.
            drvJudged =
              run:
              let
                at = "aspect `${prelude.concatStringsSep "." (loc ++ run)}`";
              in
              if guardVocab.closedKeys && guardVocab.recursiveClosed then
                throw (recursiveGateRefusal at "type")
              else if run == [ ] && guardVocab.closedKeys && !(builtins.elem "type" guardVocab.freeformKeys) then
                throw (closedGateRefusal at "type")
              else if run != [ ] || nesting != null then
                throw (
                  orphanLeafText guardVocab (if nesting == null then loc else nesting.anchor) (
                    loc ++ run ++ [ "type" ]
                  ) "derivation"
                )
              else
                false;
            judged = judgedLaw {
              inherit (guardVocab) classKeys declared;
              inherit keyLaws;
              ${if cnf.providerPrefix == [ ] then null else "origin"} = cnf.providerPrefix;
            };
            copyRefusal =
              run: v:
              undeclaredRefusal true guardVocab loc (
                builtins.foldl' (acc: k: { ${k} = acc; }) v (prelude.reverseList run)
              );
            # Forces every undeclared key; whether a property stands among them. A typed aspect met again inside
            # itself ends the descent, as it does in the walk, and any other value holding itself is refused as
            # `positionsOf` refuses it.
            enter =
              run: seen: v:
              if !(builtins.isAttrs v) || v ? __functor then
                false
              else if isDrv v then
                drvJudged run
              else if v ? _type then
                true
              else if builtins.length run > identityDepth then
                throw (positionsDepthRefusal loc)
              else if isTypedAspect v && builtins.elem v.id_hash seen then
                false
              # The law hands on an aspect that stands alone as it is, with what an edit wrote on it.
              else if seen == [ ] && isTypedAspect v && copyRefusal run v != null then
                throw (copyRefusal run v)
              else
                builtins.foldl'
                  (
                    acc: k: enter (run ++ [ k ]) (if isTypedAspect v then seen ++ [ v.id_hash ] else seen) v.${k} || acc
                  )
                  false
                  (
                    if (v.__guard or false) == true then
                      builtins.filter (k: !(prelude.hasPrefix "__" k)) (
                        builtins.attrNames (removeAttrs v (guardVocab.declared ++ guardFields))
                      )
                    else
                      builtins.attrNames (removeAttrs v guardVocab.declared)
                  );
          in
          # One definition with no property on the way holds its values as the fold would answer them.
          if builtins.length open == 1 && !(enter [ ] [ ] (builtins.head open).f.body) then
            null
          else
            builtins.seq (enter [ ] [ ] (
              judged loc (
                prelude.reverseList (
                  map (p: {
                    file = if p.file == null then "<unknown>" else p.file;
                    value = p.f.body;
                  }) open
                )
              )
            )) null;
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
          type = t.listOf (includesElemType keyLaws cnf);
          default = includesDefault;
        };
      };
      # the child's value as data: `_module` dropped at every level
      positionsData =
        v:
        if v ? _type then
          v // { content = positionsData v.content; }
        else
          prelude.mapAttrs (k: x: if k == "includes" then x else positionsData x) (
            removeAttrs v [ "_module" ]
          );
      # The carrier's member. Its one position, adding no step, holds its module functions under
      # `carrierCoerced`, so gen-merge evaluates their elements in this evaluation (a nested tree is a
      # child of the one evaluation that holds it, selected by its fold's split).
      carrierType = merge.types.defineType {
        name = "aspectGuardCarrier";
        split = loc: defs: [
          {
            step = [ ];
            inherit loc defs;
            type = carrierCoerced loc;
          }
        ];
        mergeDefs = {
          __functor =
            _: loc: defs:
            mkGuardCarrier (m: m.mergeDefs loc) loc defs;
          threaded =
            ev: loc: defs:
            mkGuardCarrier (m: m.mergeDefs.threaded ev loc) loc defs;
        };
      };
      # Each definition becomes a fragment, in order. The module functions are one unconditional fragment that says
      # nothing (`standingFor`): a function is a definition that always holds, so the aspect is there whichever guard
      # fires. The typed positions of the plain definitions form ONE
      # unconditional `coerced` fragment, placed at the first definition that is not a guard record, and only
      # when there is a position; each plain definition also keeps its
      # remainder as an unconditional fragment, minted over the definition as written (`decl`). A carrier
      # carried by value splices its own fragments.
      mkGuardCarrier =
        fold: loc: defs:
        let
          split = carrierFragments fold loc defs;
          built = split.fs;
        in
        {
          __guard = true;
          # only where a plain definition that holds an undeclared key stands beside the guards, here or in a
          # carrier carried by value
          # or an edited guard. Asked by names alone: a reader of the carrier's names may be what an edit says.
          ${
            if
              split ? open
              || split ? carried
              || split ? edits && builtins.any (d: isGuardRecordDef d && edited.mayEdit d.value) defs
            then
              "__judged"
            else
              null
          } =
            if split ? edits && split.edits != [ ] then
              editRefusal loc split.edits
            else
              judgePlain loc (split.carried or [ ] ++ split.plain or [ ]);
          ${if split ? edits then "__edits" else null} = split.edits;
          fragments = map (p: p.f) built;
          meta = {
            inherit loc;
            file = (builtins.head defs).file or "<unknown>";
            # the position's declared class keys, first-order: the carrier's content law folds a class
            # key's survivors by the class's DECLARED type (ADR-0039, Artemis 01MAGVJFBS)
            inherit (guardVocab) classKeys;
            inherit keyLaws;
            # the vocabulary of the position, with the type's account of its modules
            vocab =
              if split ? functions then
                guardVocab // { modules = moduleAccount.withFunctions cnf guardVocab split.functions; }
              else
                guardVocab;
            # The module functions among the definitions, as written. The firing mounts them in the aspect's fold beside its
            # modules (lib/module-fold.nix), so each reads the aspect as one instance has it, guards that fired included.
            ${if split ? functions then "moduleFunctions" else null} = split.functions;
            # the tree's `providerPrefix`, where it has one: the content law mints `id_hash` under it
            ${if cnf.providerPrefix == [ ] then null else "origin"} = cnf.providerPrefix;
            # each fragment's defining file, aligned with `fragments` (provenance of the class definitions)
            files = map (p: p.file) built;
          };
          name = prelude.last loc;
        };
      carrierFragments =
        fold: loc: defs:
        builtins.foldl'
          (
            acc: d:
            if isGuardRecordDef d then
              acc
              // {
                fs =
                  acc.fs
                  ++ (
                    if isCarrierValue d.value then
                      prelude.genList (i: {
                        f = builtins.elemAt d.value.fragments i;
                        file = builtins.elemAt (d.value.meta.files or (map (_: d.file or null) d.value.fragments)) i;
                      }) (builtins.length d.value.fragments)
                    else
                      [
                        {
                          f = toFragment loc d;
                          file = d.file or null;
                        }
                      ]
                  )
                  ++ (
                    if edited.asks d.value && edited.edits d.value != [ ] then
                      [
                        {
                          f = saysNothing;
                          file = null;
                        }
                      ]
                    else
                      [ ]
                  );
                # and its module functions with it
                ${if d.value ? meta.moduleFunctions then "functions" else null} =
                  acc.functions or [ ] ++ d.value.meta.moduleFunctions;
                # the edits of the guards among the definitions (lib/edited-copy.nix)
                ${if acc ? edits || edited.asks d.value then "edits" else null} =
                  acc.edits or [ ] ++ (if edited.asks d.value then edited.edits d.value else [ ]);
                # A carrier carried by value that holds something to judge brings its plain definitions with it,
                # to be judged among these under one priority. Its guard records and typed positions are no
                # plain definition.
                ${if acc ? carried || d.value ? __judged then "carried" else null} =
                  acc.carried or [ ]
                  ++ map (f: {
                    inherit f;
                    file = d.file or null;
                  }) (builtins.filter (f: f.kind != "record" && !(f ? coerced)) (d.value.fragments or [ ]));
              }
            else
              let
                inherit (d) value;
                part =
                  if builtins.isFunction value then
                    [ ]
                  else
                    [
                      {
                        f =
                          if builtins.isAttrs value && !(isDrv value) then
                            {
                              kind = "unconditional";
                              body = remainderOf defs loc value;
                              decl = value;
                            }
                          else
                            toFragment loc d;
                        file = d.file or null;
                      }
                    ];
              in
              acc
              // {
                # the definitions that are no guard, as `judgePlain` reads them; absent until there is one
                plain = acc.plain or [ ] ++ part;
                ${if builtins.isFunction value then "functions" else null} = acc.functions or [ ] ++ [ d ];
                # one of them holds an undeclared key, so there is something to judge
                ${
                  if
                    acc ? open
                    || !(
                      builtins.isFunction value || builtins.isAttrs value && removeAttrs value guardVocab.declared == { }
                    )
                  then
                    "open"
                  else
                    null
                } =
                  true;
                fs =
                  acc.fs
                  ++ (
                    if acc ? plain then
                      [ ]
                    else if hasPositions loc defs then
                      # asked once, for both
                      (if builtins.any isFunctionDef defs then ownFunctions loc defs else [ ])
                      ++ [
                        {
                          f =
                            let
                              typed = positionsData (fold (carrierCoerced loc) defs);
                            in
                            {
                              kind = "unconditional";
                              coerced = true;
                              # identity: it repeats what the definitions' `decl`s mint; only one of functions is opaque
                              ofFunctions = false;
                              body = if foldsFunctions then shown loc defs typed else typed;
                              ${if foldsFunctions then "fires" else null} = typed;
                            };
                          file = null;
                        }
                      ]
                    else if builtins.any isFunctionDef defs then
                      ownFunctions loc defs
                    else
                      [ ]
                  )
                  ++ part;
              }
          )
          {
            fs = [ ];
          }
          defs;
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
          { value = throw ((import ./type-refusals.nix { inherit prelude; }).offRepeatRefusal loc); }
        else if builtins.any isFunctorModuleDef defs then
          { value = throw ((import ./type-refusals.nix { inherit prelude; }).functorModuleRefusal loc); }
        else if builtins.any isFunctorClosureDef defs then
          { value = throw ((import ./type-refusals.nix { inherit prelude; }).functorClosureRefusal loc); }
        else if builtins.any isClosureDef defs then
          { value = throw ((import ./type-refusals.nix { inherit prelude; }).bareClosureRefusal cnf loc); }
        else if builtins.any (d: refusalOf d.value != null) defs then
          {
            value = throw (
              (import ./type-refusals.nix { inherit prelude; }).refusalRefusal refusalReachedText loc (
                refusalOf (builtins.head (builtins.filter (d: refusalOf d.value != null) defs)).value
              )
            );
          }
        else if builtins.length defs != 1 then
          # Sets alone are asked nothing more: no function is among them, and no aspect taken by its value.
          if builtins.all ({ value, ... }: builtins.isAttrs value && !(value ? id_hash)) defs then
            if builtins.any isGuardRecordDef defs then { member = carrierType; } else { member = sub; }
          else if builtins.all (d: !(builtins.isAttrs d.value) && !(builtins.isFunction d.value)) defs then
            { value = orphanLeaf loc (merge.mergeDefaultOption loc defs); }
          else if builtins.any isGuardRecordDef defs then
            { member = carrierType; }
          else
          # A module function may force the list, and a function at a class key that stands in it is no part of it
          # (lib/class-functions.nix). So each definition beside one keeps such functions.
          if builtins.any (d: builtins.isFunction d.value || d.value ? id_hash) defs then
            {
              member =
                let
                  inherit (import ./class-functions.nix { inherit prelude merge; }) keeping classOf;
                in
                entryCoerced sub (
                  d:
                  d
                  // {
                    value =
                      if builtins.isFunction d.value then
                        { ... }:
                        {
                          imports = [
                            (moduleAccount.applied {
                              inherit loc;
                              # its list as it is written: such a function is no part of it
                              visible = config: config // { includes = builtins.filter (e: classOf e == null) config.includes; };
                              returned = keeping;
                            } d.value)
                          ];
                        }
                      else if d.value ? id_hash && isTypedAspect d.value then
                        (
                          let
                            # AN ASPECT TAKEN BY ITS VALUE BESIDE OTHER DEFINITIONS of a second name is a definition of that name: what it says enters,
                            # and where it is declared does not, at its nested aspects too. Alone it stays the reference it is. What the type itself
                            # wrote into it is told from what somebody wrote by the type's own rule, never by the field's name: a `key`, an `id_hash`,
                            # a `meta.loc` or an `aspect-chain` that its declared path does not give is a definition like any other, and refused as one.
                            # A `name` and a `description` that are not the generated ones are definitions. What the value says of a class is settled
                            # in its aspect, so one that is `null` there is given nothing, as an include by name gives nothing. Each is asked where its option is read, and not where another definition forces it, so what loses
                            # stays unread.
                            takenBeside =
                              {
                                cnf,
                                # whether the aspect type declares the key
                                isOption,
                                # a module function is among the definitions, and may force what is not seen here
                                functions ? false,
                                # the value stands below a taken aspect
                                nested ? false,
                              }@given:
                              defs: d:
                              if !(isTypedAspect d.value) then
                                d
                              else
                                let
                                  inherit (d) value;
                                  inherit (import ./class-functions.nix { inherit prelude merge; }) classOf;
                                  # the declared path, as the key renders it: an edit may have replaced `meta` whole
                                  at = if builtins.isString value.key then identity.parsePath value.key else [ ];
                                  isStamped = v: at: at != [ ] && v.id_hash == mintAspectId cnf.providerPrefix { meta.loc = at; };
                                  stamped = nested || isStamped value at;
                                  ownName = if at == [ ] then null else prelude.last at;
                                  isClass = k: (cnf.keySemantics.${k}.category or null) == "class";
                                  # a declared key that reads `null` where nobody wrote it
                                  isBare =
                                    k:
                                    isClass k
                                    || (cnf.keySemantics.${k}.category or null) == "channel" && !(cnf.keySemantics.${k} ? option);
                                  # Whether a definition forces the key, as far as its conditions are conditions: the merge refuses one that is not.
                                  forces =
                                    v:
                                    builtins.isAttrs v
                                    && v ? _type
                                    && (
                                      if v._type == "override" then
                                        v.priority < 100
                                      else if v._type == "if" then
                                        v.condition == true && forces v.content
                                      else
                                        v._type == "merge" && builtins.any forces v.contents
                                    );
                                  # Who takes an aspect gives no priority unless by an edit, so the definitions written here are asked first and mostly
                                  # alone. One that refuses forces nothing, and is refused where its key is read.
                                  ranked = builtins.partition (o: isTypedAspect o.value) defs;
                                  outranked =
                                    k:
                                    let
                                      forcing =
                                        o:
                                        builtins.isAttrs o.value
                                        && o.value ? ${k}
                                        && (
                                          let
                                            t = builtins.tryEval (forces o.value.${k});
                                          in
                                          t.success && t.value
                                        );
                                    in
                                    builtins.any forcing ranked.wrong || builtins.any forcing ranked.right;
                                  # A plain value loses to one that is forced, and is not opened there. An edit may have given this one a priority.
                                  loses =
                                    k:
                                    outranked k
                                    && !(
                                      let
                                        t = builtins.tryEval (value.${k} ? _type);
                                      in
                                      t.success && t.value
                                    );
                                  unless = generated: k: merge.mkIf (!(loses k) && !(generated value.${k})) value.${k};
                                  # an element that refuses is no function at a class key, and is left to who reads it
                                  classKeyOf =
                                    e:
                                    let
                                      k = builtins.tryEval (classOf e);
                                    in
                                    if k.success then k.value else null;
                                  said =
                                    k: v:
                                    if isOption k then
                                      if isBare k then unless (x: x == null) k else v
                                    else if isTypedAspect v && v.key == identity.pathKey (at ++ [ k ]) && isStamped v (at ++ [ k ]) then
                                      # a nested aspect of this one: its place goes with it, since at its key here it may stand alone
                                      (takenBeside (given // { nested = true; }) (builtins.concatMap (
                                        o: prelude.optional (builtins.isAttrs o.value && o.value ? ${k}) { value = o.value.${k}; }
                                      ) defs) { value = v; }).value
                                    else
                                      v;
                                  # An element's own refusals stand at its key, and who reads an element of another aspect's list asks for none. Here it is
                                  # asked where a class of the element is read, so the tree around a wrong one stands.
                                  elements = askedIn value.includes;
                                  askedIn = map (
                                    e:
                                    if isTypedAspect e then
                                      e
                                      // prelude.mapAttrs (k: v: if isClass k then builtins.seq e.key v else v) (
                                        builtins.intersectAttrs cnf.keySemantics e
                                      )
                                      // {
                                        ${if builtins.isList (e.includes or null) then "includes" else null} = askedIn e.includes;
                                      }
                                    else
                                      e
                                  );
                                  # A function at a class key stands in the list and is part of its class: a forced list leaves it, and a forced class
                                  # takes it. No other class is opened for the list: one that is broken is refused where it is read.
                                  listed =
                                    if !(builtins.isList value.includes) then
                                      value.includes
                                    else
                                      let
                                        split = builtins.partition (e: classKeyOf e == null) elements;
                                        stays = e: !(outranked (classKeyOf e));
                                      in
                                      if split.wrong == [ ] then
                                        elements
                                      else if functions || outranked "includes" then
                                        merge.liftedMerge (split.right != [ ]) split.right (builtins.filter stays split.wrong)
                                      else
                                        builtins.filter (e: classKeyOf e == null || stays e) elements;
                                in
                                d
                                // {
                                  value =
                                    builtins.mapAttrs said (
                                      removeAttrs value (
                                        [ "_module" ]
                                        ++ (
                                          if nested then
                                            [
                                              "key"
                                              "id_hash"
                                            ]
                                          else
                                            [ ]
                                        )
                                      )
                                    )
                                    // {
                                      ${if nested then null else "key"} = merge.mkIf (!stamped) value.key;
                                      ${if nested then null else "id_hash"} = merge.mkIf (!stamped) value.id_hash;
                                      meta =
                                        if stamped && builtins.isAttrs value.meta then
                                          removeAttrs value.meta (
                                            prelude.optional (value.meta.loc or null == at) "loc"
                                            ++ prelude.optional (value.meta.aspect-chain or null == prelude.init at) "aspect-chain"
                                          )
                                        else
                                          value.meta;
                                      name = unless (x: x == ownName) "name";
                                      description = unless (
                                        x: x == "Aspect ${toString ownName}" || builtins.isString value.name && x == "Aspect ${value.name}"
                                      ) "description";
                                      ${if value ? includes then "includes" else null} = listed;
                                    };
                                };
                          in
                          takenBeside {
                            inherit cnf;
                            isOption = k: declaredKeys ? ${k};
                            functions = builtins.any (o: builtins.isFunction o.value) defs;
                          } defs d
                        ).value
                      else
                        keeping d.value;
                  }
                );
            }
          else
            { member = sub; }
        else
          let
            v = (builtins.head defs).value;
          in
          # Single-def guard record: dispatched here directly (never reaches the multi-def
          # branch above, whose `mkGuardCarrier` is what supports a guard record defined more
          # than once under one key; den-hoag-sezf Arm B).
          if isCarrierValue v then
            {
              value =
                v
                // {
                  name = prelude.last loc;
                  meta = (v.meta or { }) // {
                    inherit loc;
                    file = (builtins.head defs).file or "<unknown>";
                  };
                }
                // editedGuard loc v v;
            }
          else if builtins.isAttrs v && (v.__guard or false) == true then
            # Guard record (guard.nix) — guard PAYLOAD (pred/body) untouched; only tracing
            # name/meta attached (meta.loc gives an opaque-body guard a site-distinguished key;
            # not hashed by guardKey).
            let
              checked = GT.checkGuardIn guardVocab loc cnf "aspect `${prelude.concatStringsSep "." loc}`" v;
              file = (builtins.head defs).file or "<unknown>";
              meta =
                (v.meta or { })
                // {
                  inherit (guardVocab) classKeys declared;
                  inherit loc file;
                  inherit keyLaws;
                }
                # the tree's `providerPrefix`, where it has one: the content law mints `id_hash` under it
                // (
                  if cnf.providerPrefix == [ ] && !(v ? meta.origin) then { } else { origin = cnf.providerPrefix; }
                );
              body = checked.__served.value;
              # what its firing serves, in the form of this position
              served =
                if checked.__served == null then
                  null
                else
                  checked.__served
                  // {
                    placed =
                      if
                        checked.__served.flat or false
                        &&
                          builtins.removeAttrs (
                            builtins.intersectAttrs body declaredKeys // builtins.intersectAttrs body keyLaws
                          ) guardVocab.classKeys == { }
                      then
                        body
                      else
                        oneAt meta body;
                  };
            in
            {
              value =
                checked
                // {
                  name = prelude.last loc;
                  inherit meta;
                  __served = served;
                }
                // (if edited.asks v then editedGuard loc v (checked // { __served = served; }) else { });
            }
          else if isTypedAspect v then
            {
              value =
                # A namespace hands an aspect on at the place where it was declared, and judges what was put into it (lib/namespace.nix).
                if cnf.providerPrefix != [ ] && v.meta.loc or null == loc then
                  v
                else
                  (if sub.nests.declAt or false then visited else placedCopy) (
                    # what it is judged by; made here, since most positions take nothing by its value
                    guardVocab
                    // {
                      # What the type refuses at an undeclared key for what it is: a function that is no module, a refusal handed on as
                      # a value. Nothing applies a function that an edit wrote on a copy, so what a module function says there is
                      # not seen.
                      typeRefusal =
                        loc: value:
                        let
                          says = import ./type-refusals.nix { inherit prelude; };
                        in
                        if isFunctorModuleDef { inherit value; } then
                          says.functorModuleRefusal loc
                        else if isFunctorClosureDef { inherit value; } then
                          says.functorClosureRefusal loc
                        else if isClosureDef { inherit value; } then
                          says.bareClosureRefusal cnf loc
                        else if refusalOf value != null then
                          says.refusalRefusal refusalReachedText loc (refusalOf value)
                        else
                          null;
                      # a guard that an edit wrote below the copy, checked as the aspect type checks it there
                      guardRefusal =
                        vocab: loc: value:
                        (GT.checkGuardIn vocab loc cnf "aspect `${prelude.concatStringsSep "." loc}`" value).__refused
                          or null;
                    }
                  ) loc v;
            }
          else if builtins.isFunction v then
            { member = sub; }
          else if v ? _type && isSwitchedOff v && !(sub.nests.declAt or false) then
            {
              member = aspectSubmoduleAt keyLaws cnf (
                (if nesting == null then { } else nesting) // { off = builtins.length loc; }
              );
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
        if nesting == null || !nesting.deep || v == null then
          v
        else
          throw (
            let
              above = prelude.init loc;
            in
            # the condition of a guard, read as a nested aspect: a module function returned it
            if prelude.last loc == "__bodyTerm" && prelude.last above == "condition" then
              moduleAccount.guardReturned (prelude.init above)
            else
              orphanLeafText (keyVocab cnf null) nesting.anchor loc v
          );
    in
    mkUnion "aspect" keyLaws cnf {
      inherit alternatives dispatch;
      # A freeform position's nesting is distinguishing content (it decides `orphanLeaf`), so it
      # enters the construction; a declared position states none, and its construction is the cnf's.
      minted = if nesting == null then { } else { inherit nesting; };
      recarry = c: aspectTypeOver keyLaws cnf nesting c.alternatives;
      rebuild = laws: c: aspectTypeAt laws c nesting;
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
  aspectOrFn = keyLaws: cnf: merge.either (aspectType keyLaws cnf) (aspectSubmodule keyLaws cnf);
  # The same member at an include position, its submodule stamping the declared site.
  includeAspectOrFn =
    keyLaws: cnf:
    let
      sub = includeEntryCoerced (aspectSubmodule keyLaws cnf) stampUnnamed;
    in
    merge.either (aspectTypeOver keyLaws cnf null [ sub ]) (aspectSubmodule keyLaws cnf);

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
    keyLaws: cnf: nesting:
    gatedFreeformElemOver keyLaws cnf nesting [
      (aspectTypeAt keyLaws cnf nesting)
      (aspectTypeAt keyLaws (extendCnf cnf { closedKeys = false; }) nesting)
    ];
  gatedFreeformElemOver =
    keyLaws: cnf: nesting: alternatives:
    mkUnion "gatedFreeformKey" keyLaws cnf {
      inherit alternatives;
      minted = { inherit nesting; };
      recarry = c: gatedFreeformElemOver keyLaws cnf nesting c.alternatives;
      rebuild = laws: c: gatedFreeformElem laws c nesting;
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
    "cut"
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
      throw "gen-aspects: keySemantics key '${k}' must be an attrset with a 'category' field (got ${builtins.typeOf e}); expected { category = \"class\" | \"channel\" | \"facet\" | \"cut\"; … }"
    else if !(e ? category) then
      throw "gen-aspects: keySemantics key '${k}' is missing its 'category' field (expected class|channel|facet|cut)"
    else if !(builtins.elem e.category validCategories) then
      throw "gen-aspects: keySemantics key '${k}' has unknown category '${e.category}' (expected class|channel|facet|cut)"
    else if e.category == "cut" && (e ? option || e ? module) then
      throw "gen-aspects: keySemantics key '${k}' is a cut and declares its own '${
        if e ? option then "option" else "module"
      }'; a cut is always a list of references to aspects, so write `{ category = \"cut\"; }` alone"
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
    keyLaws: cnf:
    includesElemTypeOver keyLaws cnf [
      # Default OFF: the bare module is absorbed AS A MODULE. The aspect submodule reads an
      # attrset def as config (gen-merge `types.submodule`, as nixpkgs), which would make
      # `imports` a freeform key and drop the imported content, so the def is handed over as a
      # function module, which the submodule reads as a module. It is an unnamed declaration like
      # any other, so it is stamped at its declared site (`stampUnnamed`'s module arm). An authored
      # `id` beside its `imports` refuses here, before the wrap hides it, as at the other members.
      (includeEntryCoerced (aspectSubmodule keyLaws cnf) (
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
      (includeAspectOrFn keyLaws cnf)
      (includeEntryCoercedAt includeSite (aspectSubmodule keyLaws cnf) stampIncludeSite)
      (includeEntryCoerced (aspectSubmodule keyLaws cnf) (restampCopy keyLaws cnf))
    ];
  # AN EDITED GUARD IS REFUSED BY WHO USES THE ASPECT, whether it holds or not (lib/edited-copy.nix): it stands for one that
  # always holds and says nothing, and firing that one meets the refusal (`__refused`, lib/guard-term.nix `fireScopedAt`;
  # of several definitions `__judged`, as that of a plain one beside a guard). A copy that nobody uses is not asked. `checked`: the guard as it is where nothing edited it.
  edited = import ./edited-copy.nix;
  editedGuardWith =
    refuse: v: checked:
    let
      __edits = edited.edits v;
      standing = if __edits == [ ] then checked else checked // GT.nothing;
    in
    {
      inherit __edits;
    }
    // (
      if v ? fragments then
        {
          ${if v ? __judged || edited.mayEdit v then "__judged" else null} =
            if __edits != [ ] then refuse __edits else v.__judged or null;
          fragments = if __edits == [ ] then v.fragments else [ saysNothing ];
        }
      else
        {
          __refused = if __edits == [ ] then checked.__refused or null else refuse __edits;
          inherit (standing)
            condition
            body
            __nested
            __served
            ;
        }
    );
  # a fragment that is always there
  saysNothing = {
    kind = "unconditional";
    body = { };
    decl = { };
  };
  editText =
    loc:
    edited.text (prelude.concatStringsSep "." loc) (
      source: "Write what it adds as a definition beside it, `mkMerge [ ${source} { … } ]`."
    );
  editRefusal = loc: edits: if edits == [ ] then null else throw (editText loc edits);
  editedGuard = loc: editedGuardWith (editRefusal loc);
  # AN ASPECT PLACED BY ITS VALUE is the one it was, and nothing of it is merged again. What an edit wrote below it was
  # placed by nobody: a guard there is asked for its edits as one placed here is, and an undeclared key is judged as the
  # type judges it (`undeclaredRefusal`). Each key answers for itself, where it is read.
  placedCopy =
    vocab: loc: v:
    copied (
      if vocab.nesting != null && typedWith.isTop v then vocab // { nesting = null; } else vocab
    ) loc v
    // (
      if vocab.closedKeys && v ? includes then { includes = visitedIn vocab loc v.includes; } else { }
    );
  copied =
    vocab: loc: v:
    let
      below = typedWith.undeclared vocab.declared v;
    in
    if below == { } then
      v
    else
      v
      // builtins.mapAttrs (
        k: x:
        let
          isTyped = isTypedAspect x;
          isGuard = builtins.isAttrs x && (x.__guard or false) == true;
          # an aspect or a guard below answers for its own keys, and here for its name alone
          refusal =
            if
              (isTyped || isGuard) && !vocab.closedKeys
              || typedWith.isLeft v k x
              || x == null && isBelowListed vocab v
            then
              null
            else
              undeclaredRefusal true vocab loc { ${k} = if isTyped || isGuard then { } else x; };
          # the vocabulary of a position below this one
          under = {
            closedKeys = vocab.closedKeys && vocab.recursiveClosed && !(isBelowListed vocab v);
            nesting =
              if isTyped && typedWith.isTop x then
                null
              else
                {
                  anchor = if vocab.nesting == null then loc else vocab.nesting.anchor;
                  deep = isTyped || vocab.nesting != null;
                };
          };
        in
        if refusal != null && typedWith.isAsked v then
          throw (typedWith.ofCut v refusal)
        else if !(builtins.isAttrs x) then
          x
        else if isGuard then
          # one that was never placed is checked here
          assert
            x ? __checked || x ? fragments || vocab.guardRefusal (vocab // under) (loc ++ [ k ]) x == null;
          if edited.asks x then x // editedGuard (loc ++ [ k ]) x x else x
        else if isTyped then
          copied (vocab // under) (loc ++ [ k ]) x
        else
          x
      ) below;
  # One that stands in a list is judged by who visits it, which asks for its key first. Without a gate nobody asks an
  # element for an undeclared key (ADR-0025 item 1).
  visited =
    taken: loc: v:
    let
      vocab = taken // {
        inList = true;
      };
    in
    if !taken.closedKeys then
      v
    else
      v
      // {
        key =
          let
            refusal = undeclaredRefusal true vocab loc v;
          in
          if refusal == null then v.key else throw refusal;
        ${if v ? includes then "includes" else null} = visitedIn vocab loc v.includes;
      };
  visitedIn =
    vocab: loc: list:
    if builtins.isList list then
      map (
        e:
        if isTypedAspect e then
          visited vocab loc e
        # one that is no aspect yet has no key to ask, so who looks at it asks
        else if builtins.isAttrs e && !(e ? key) && undeclaredRefusal true vocab loc e != null then
          throw (undeclaredRefusal true vocab loc e)
        else
          e
      ) list
    else
      list;
  # the options of every aspect of this tree
  optionNames = keyLaws: cnf: builtins.attrNames ((aspectSubmodule keyLaws cnf).getSubOptions [ ]);
  # A guard record placed at an include position is an ANONYMOUS DECLARATION, keyed at its declaration
  # address, qualified for a labelled source. It is routed through the include member that
  # receives the seed's `declAt` (gen-merge `nests.declAt`), and the guard is checked and stamped from
  # the tree's own record. Without an address (a called fold) it keeps the merge loc, as `stampUnnamed`
  # leaves an unaddressed element unstamped.
  placedGuardMember =
    keyLaws: cnf:
    let
      inner = merge.submodule {
        options.guard = merge.mkOption { type = merge.types.raw; };
        options.site = merge.mkOption { type = merge.types.raw; };
      };
      vocab = keyVocab cnf (optionNames keyLaws cnf) // {
        nesting = null;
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
              config.guard =
                removeAttrs d.value [ "meta" ]
                // (if edited.asks d.value then { __edits = edited.edits d.value; } else { });
              # A labelled placement tags its address with a list head. Unlabelled anchors start with a
              # string or record. Keep the foreign merge position intact when no address was supplied.
              config.site =
                if !(d ? declAt) then
                  _prefix
                else if cnf.providerPrefix == [ ] then
                  unnamedSite d _prefix
                else
                  ownerOf _prefix
                  ++ [
                    "includes"
                    (declSegment [
                      cnf.providerPrefix
                      d.declAt
                    ])
                  ];
            };
        }
      );
      post =
        file: c:
        let
          at = prelude.concatStringsSep "." c.site;
          checked = GT.checkGuardIn vocab c.site cnf "aspect `${at}`" c.guard;
        in
        checked
        // (
          if c.guard ? __edits then
            editedGuardWith (edited.refusal at (
              _: "Write what it adds as an element of its own beside it, `[ (guard <condition> <body>) { … } ]`."
            )) { inherit (c.guard) __edits; } checked
          else
            { }
        )
        // {
          name = prelude.last c.site;
          meta = {
            loc = c.site;
            inherit file;
          };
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
  includesElemTypeOver =
    keyLaws: cnf: alternatives:
    let
      # once per type, never once per guard record: the member reads the cnf alone
      placed = placedGuardMember keyLaws cnf;
    in
    mkUnion "includesElem" keyLaws cnf {
      inherit alternatives;
      recarry = c: includesElemTypeOver keyLaws cnf c.alternatives;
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
        if (v.__includeElement or false) == true && builtins.length defs == 1 then
          { value = v; }
        else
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
          { value = v; }
        else if
          builtins.length defs == 1 && builtins.isAttrs v && (v.__guard or false) == true && !(v ? fragments)
        then
          { member = placed; }
        else if builtins.length defs == 1 && isTypedAspect v && isContentCopy v then
          { member = builtins.elemAt alternatives 3; }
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

  # keyCategory cnf key : "structural" | "class" | "channel" | "facet" | "cut" | null. The single classification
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

  kindOf =
    meta: k:
    if
      (meta.keyLaws.${k} or null) == "class"
      || !(meta ? keyLaws.${k}) && builtins.elem k (meta.classKeys or [ ])
    then
      "class"
    else if k == "includes" then
      "includes"
    # "typed", "raw" or "cut"
    else if meta ? keyLaws.${k} && meta.keyLaws.${k} != "module" then
      meta.keyLaws.${k}
    else if k == "name" || k == "description" then
      "str"
    else if k == "key" || k == "id_hash" then
      "written"
    else if meta ? keyLaws.${k} || builtins.elem k (meta.vocab.declared or meta.declared or [ ]) then
      "module"
    else
      "nested";
  # The body of a guard that is the one definition of its aspect, in the form its firing publishes. Its strings and the
  # fields the type writes pass the law that several definitions pass, each where it is read; a plain string is its own
  # merge. A body with both `key` and `id_hash` is an aspect written by its value and keeps its own.
  oneAt =
    let
      law = import ./content-law.nix {
        inherit
          prelude
          merge
          classContentType
          kindOf
          orEmpty
          mintAspectId
          ;
        leaf = merge.types.anything.merge;
      };
      # `run`: the path below the aspect
      below =
        run: meta: v:
        if builtins.isAttrs v && !(v ? __mint) && !(v ? _type) then
          builtins.mapAttrs (
            k: x:
            let
              kd = kindOf meta k;
            in
            if kd == "module" then
              {
                imports = [
                  {
                    _file = meta.file or "<unknown>";
                    config.${k} = x;
                  }
                ];
              }
            else if kd == "nested" then
              below (run ++ [ k ]) meta x
            else if kd == "str" && !(builtins.isString x) || kd == "written" && !(v ? key && v ? id_hash) then
              (law meta (meta.loc ++ run) [
                {
                  file = meta.file or "<unknown>";
                  value.${k} = x;
                }
              ]).${k}
            else
              x
          ) v
        else
          v;
    in
    below [ ];

  withLaws = make: cnf: make (keyLawsOf cnf) (withModules cnf { });
  # THE MODULES A GUARDED ASPECT MOUNTS, told once per construction (lib/module-account.nix): the type states them beside
  # its `cnf`, so that the facet, schema and aspect modules all count, and a guard record carries the account with the vocabulary it
  # was checked under.
  # `overrides` and the account join the construction in one step, so that it is copied once. With no module at all there is
  # nothing to tell, and nothing is loaded to say so.
  withModules =
    cnf: overrides:
    cnf
    // (
      overrides
      // {
        __modules =
          if
            (overrides.aspectModules or cnf.aspectModules) == [ ]
            && (overrides.schemaDefs or cnf.schemaDefs) == null
            && !(builtins.any (e: builtins.isAttrs e && e ? module) (builtins.attrValues cnf.keySemantics))
          then
            null
          else
            moduleAccount.of (extendCnf cnf overrides);
      }
    );
  moduleAccount = import ./module-account.nix {
    inherit
      prelude
      kindOf
      hasClassContent
      keyLawsOf
      aspectSubmoduleAt
      mintAspectId
      identityDepth
      ;
    structural = nativeStructuralKeys;
  };
  keyLawsOf =
    cnf:
    builtins.mapAttrs (
      _: e:
      if e.category == "class" then
        "class"
      else if e ? option then
        "typed"
      else if e.category == "channel" then
        "raw"
      else if e.category == "cut" then
        "cut"
      else
        "module"
    ) (prelude.filterAttrs (_: e: builtins.isAttrs e && e ? category) cnf.keySemantics);

  # THE UNDECLARED-KEY JUDGEMENT over raw data (den-hoag-ucgg7): what the aspect type's freeform slot
  # makes of an undeclared key (`gatedFreeformElem`, `orphanLeaf`), stated over a guard body, which the
  # type never merges. The vocabulary is plain data, so a checked guard carries the one it was checked
  # under to its firing (as `__checkedUnder`, P3). `declared` is the position's option names where an aspect
  # type checked the guard (extension options included), else null and `keyCategory` decides. `nesting`
  # is the position's (`aspectType`): non-null, the body's own keys already sit below an undeclared one.
  keyVocab =
    {
      __modules ? null,
      ...
    }@cnf:
    declared: {
      declared =
        if declared != null then declared else nativeStructuralKeys ++ builtins.attrNames cnf.keySemantics;
      nesting = null;
      # whether `declared` is a position's, so that it names the options of every aspect of this tree
      typed = declared != null;
      inherit (cnf) closedKeys recursiveClosed freeformKeys;
      classKeys = builtins.attrNames (
        prelude.filterAttrs (_: e: builtins.isAttrs e && (e.category or null) == "class") cnf.keySemantics
      );
      # the aspect type's own account of its modules (lib/module-account.nix)
      modules = __modules;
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
        if vocab.modules != null && vocab.modules.extensible then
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
  isProperty =
    c:
    builtins.elem c._type [
      "if"
      "merge"
      "override"
      "order"
    ];
  # the values that a definition comes to, each with its priority
  settled =
    at: priority: c:
    if !(builtins.isAttrs c && c ? _type && isProperty c) then
      [
        {
          inherit priority;
          value = c;
        }
      ]
    else if c._type == "merge" then
      builtins.concatMap (settled at priority) c.contents
    else if c._type == "if" then
      if !(builtins.isBool c.condition) then
        throw "gen-aspects: ${at}: the condition of a `mkIf` is a ${builtins.typeOf c.condition}, not a Boolean."
      else if c.condition then
        settled at priority c.content
      else
        [ ]
    else if c._type == "override" then
      settled at c.priority c.content
    else
      settled at priority c.content;
  # those that no other outranks
  valuesOf =
    at: c:
    if builtins.isAttrs c && c ? _type && isProperty c then
      (
        let
          all = settled at 100 c;
          best = builtins.foldl' (p: x: if p == null || x.priority < p then x.priority else p) null all;
        in
        map (x: x.value) (builtins.filter (x: x.priority == best) all)
      )
    else
      [ c ];
  # Whether a typed aspect was declared below a key that the gate lists, so that no gate held there.
  isBelowListed =
    vocab: v:
    v ? meta.loc
    && v.meta.loc != [ ]
    && builtins.any (k: builtins.elem k vocab.freeformKeys) (builtins.tail v.meta.loc);
  # The first refusal the freeform slot would throw for `v` placed at `anchor`, or null. `deep` judges
  # values (the orphan leaf, a recursive or listed descent); without it only the key NAMES are judged
  # (the closed-key gate), and no field value is forced. A guard record, a term, a refusal value, a
  # marker of this library or a functor below is not entered (the carrier route's `isPlainNode`). A property is: what
  # survives it is judged, as the type judges it after discharge; `vocab.asWritten` leaves it out. So is an aspect carried by its value: the type read what it
  # made and not what an edit put beside that, and `//` keeps the stamp. What it was typed with it says itself (lib/typed-with.nix). The walk
  # spends the lift's depth budget, so a cyclic body ends where `liftAt` refuses it. Per field it
  # allocates no thunk: the undeclared part is `removeAttrs`, and a value is typed by a primop.
  undeclaredRefusal =
    deep: vocab: anchor: v:
    # with declared keys alone there is nothing to judge
    if !(builtins.isAttrs v) || removeAttrs v vocab.declared == { } then
      null
    else
      let
        inherit (vocab) declared;
        # Below an undeclared key (a non-null `nesting`), a first-level scalar is already an orphan leaf,
        # named from the declared aspect above it, as `orphanLeaf` names it.
        shallow = vocab.nesting == null;
        orphanAnchor = if shallow then anchor else vocab.nesting.anchor;
        opaque =
          c:
          (c.__guard or false) == true
          || (
            (c ? _type || c ? __lifted || c ? writtenAtClassKey)
            && (
              if vocab.closedKeys && !vocab.recursiveClosed then
                (import ./closed-elements.nix { inherit prelude; }).isFiredElementMarker c
              else
                c ? _type
            )
          )
          || c ? __functor
          || T.isTerm c
          || T.isRefusal c
          || !vocab.typed && isTypedAspect c;
        first = builtins.foldl' (acc: r: if acc == null then r else acc) null;
        # A guard below an undeclared key is no node here, so nobody is told what an edit of it says, nor, where no aspect type placed it,
        # what its body does.
        guardAt =
          gated: run: c:
          let
            edits = edited.edits c;
            at = anchor ++ run;
          in
          if edits != [ ] then
            editRefusal at edits
          else if vocab ? guardRefusal && !(c ? __checked || c ? fragments) then
            vocab.guardRefusal (
              vocab
              // {
                closedKeys = gated;
                nesting = {
                  anchor = orphanAnchor;
                  deep = vocab.nesting != null || builtins.length run > 1;
                };
              }
            ) at c
          else
            null;
        # A typed aspect met again inside itself ends the descent, as it does in the walk over the tree.
        enter =
          gated: seen: depth: run: c:
          if !(isTypedAspect c) then
            go gated seen depth run c
          else if removeAttrs c declared == { } || builtins.elem c.id_hash seen then
            null
          else
            let
              r = go gated (seen ++ [ c.id_hash ]) depth run c;
            in
            if r != null && typedWith.isAsked c then typedWith.ofCut c r else null;
        go =
          gated: seen: depth: run: w:
          let
            plain = removeAttrs w declared;
            typed = plain != { } && isTypedAspect w;
            odd = typedWith.undeclared declared w;
            listed = gated && typed && isBelowListed vocab w;
            u =
              if typed then
                removeAttrs odd (
                  # nothing was written there, and where no gate held that was allowed
                  builtins.filter (k: listed && odd.${k} == null) (builtins.attrNames odd)
                )
              else
                odd;
            here = "aspect `${prelude.concatStringsSep "." (anchor ++ run)}`";
            # a slow path, entered only where some undeclared value is an attrset or the position is deep
            each =
              f:
              first (
                map (
                  k:
                  first (
                    map (
                      c:
                      if typed && (!(builtins.isAttrs c) || (c.__guard or false) == true) && typedWith.isLeft w k c then
                        null
                      else if builtins.isAttrs c && (c.__guard or false) == true then
                        guardAt (gated && vocab.recursiveClosed && !listed) (run ++ [ k ]) c
                      # a package in a list is opened by nobody, and the gate lets its key be
                      else if vocab ? inList && import ./is-derivation.nix c && !vocab.recursiveClosed then
                        null
                      else if
                        vocab ? typeRefusal
                        && (!gated || builtins.isAttrs c)
                        && vocab.typeRefusal (anchor ++ run ++ [ k ]) c != null
                      then
                        vocab.typeRefusal (anchor ++ run ++ [ k ]) c
                      else if builtins.isAttrs c && opaque c then
                        null
                      else
                        f k c
                    ) (if vocab ? asWritten then [ u.${k} ] else valuesOf "${here}, key `${k}`" u.${k})
                  )
                ) (builtins.attrNames u)
              );
            nest =
              g: k: c:
              if builtins.isAttrs c then enter g seen (depth + 1) (run ++ [ k ]) c else null;
          in
          if depth > GT.maxLiftDepth || u == { } then
            null
          else if gated && !vocab.recursiveClosed then
            let
              unlisted = removeAttrs u vocab.freeformKeys;
              bad = builtins.filter (k: !(typed && typedWith.isLeft w k unlisted.${k})) (
                builtins.attrNames unlisted
              );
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
            each (k: c: if builtins.isAttrs c then nest (!listed) k c else recursiveGateRefusal here k)
          else if
            run == [ ]
            && shallow
            && !(vocab ? typeRefusal)
            && !(builtins.any builtins.isAttrs (builtins.attrValues u))
          then
            null
          else
            each (
              k: c:
              if builtins.isAttrs c then
                nest false k c
              else if
                c == null || builtins.isFunction c || (run == [ ] && shallow) || typed && typedWith.isTop w
              then
                null
              else
                orphanLeafText vocab orphanAnchor (anchor ++ run ++ [ k ]) c
            );
      in
      if !(opaque v) then enter vocab.closedKeys [ ] 0 [ ] v else null;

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

  # The `includes` option's declared default, ONE binding: `graphFacts` reads it for a member of a
  # directly-supplied registry, which bypasses this type and so lacks the key the type always supplies.
  includesDefault = [ ];

  # Aspect entry submodule.
  # Structural options (name, includes, meta) give each aspect identity.
  # Each DECLARED aspect key gets its option built generically FROM cnf.keySemantics:
  #   class   → deferredModule option (lazy class content; inspectable before forcing)
  #   channel → raw passthrough (mkOption { type = raw; default = null; }); value rides verbatim
  #   facet   → the entry's own bare `option`, or a full `module` mounted via imports
  #   cut     → a list of references, the aspects not visited below this one (lib/instance.nix, THE CUTS);
  #             every enabled definition counts, so the lists join after the option priorities
  # A key that isn't declared and isn't structural falls through the freeform fallback → a nested
  # aspect (gets identity). No hardcoded class arm: a class is just a keySemantics category.
  # cnf.aspectModules still extends with pipeline-specific options AND carries gen-schema's
  # __defsModule seam (schema.nix injects config.schema.aspect.__defsModule into it), so it MUST
  # stay live in `imports` even though per-key channels no longer ride it: it rides the unkeyed
  # payload module beside the keyed core, so two declarations' lists concatenate.
  # `nesting` is the aspect's own position (`aspectType`, above): its freeform slot's elements are
  # anchored at this aspect's loc when it is declared, and inherit its anchor, `deep`, when it is not.
  aspectSubmodule = keyLaws: cnf: aspectSubmoduleAt keyLaws cnf null;
  aspectSubmoduleAt =
    keyLaws: cnf: nesting:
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
          # a cut's option is built in the channels' pass, so that a cnf without one pays for no pass of its own
          if e.category == "cut" then "channel" else e.category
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
        if ks.${name}.category == "cut" then
          builtins.seq (checkCategory name ks.${name}) (
            merge.mkOption {
              description = "Aspects that are not visited below this one";
              default = [ ];
              type = t.listOf t.raw;
            }
          )
        else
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
        ) null null).payload;
      listsEmpty = cnf.aspectModules == [ ] && cnf.metaModules == [ ];
      # Built once per cnf: it reads neither the aspect's path nor its name nor its definitions.
      fullIncludes = t.listOf (includesElemType keyLaws cnf);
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
        aspectsUnderWith (
          if cnf.closedKeys then gatedFreeformElem keyLaws cnf below else aspectTypeAt keyLaws cnf below
        );
    in
    submoduleSaying nesting (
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
            # Under the closed gate the key of an `includes` element is refused where its own keys are not all declared:
            # a reader that visits the element asks for its key first, and one that only counts the nodes of the tree
            # catches the refusal. Names alone are read, never a value.
            stampedKey =
              if cnf.closedKeys && treeLoc == null && _prefix != [ ] then
                builtins.seq locChecked (
                  let
                    declared = builtins.attrNames args.options;
                    undeclared = builtins.attrNames (removeAttrs config (declared ++ cnf.freeformKeys));
                  in
                  if undeclared == [ ] then
                    identity.rawKey config
                  # below the recursive gate a key may be there, and what stands under it decides
                  else if cnf.recursiveClosed then
                    (
                      let
                        refusal = undeclaredRefusal true (keyVocab cnf declared) _prefix config;
                      in
                      if refusal == null then identity.rawKey config else throw refusal
                    )
                  else
                    throw (
                      (import ./closed-elements.nix { inherit prelude; }).refusal { inherit declared; }
                        "aspect `${prelude.concatStringsSep "." (prelude.init (prelude.init _prefix))}`, include element `${prelude.last _prefix}`"
                        undeclared
                    )
                )
              else
                builtins.seq locChecked (identity.rawKey config);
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
            imports = facetModules ++ prelude.optional (cnf.schemaDefs != null) cnf.schemaDefs.module;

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
                type = textOptions.name;
              };

              description = merge.mkOption {
                description = "Aspect description";
                default = "Aspect ${name}";
                type = textOptions.description;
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
              ...
            }:
            {
              imports = cnf.aspectModules;
              freeformType = freeformOf _prefix;
              options.includes = merge.mkOption { type = fullIncludes; };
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
  aspectsRoot = keyLaws: cnf: aspectsRootWith (aspectType keyLaws cnf);

  # Top-level aspect container. Provides fixpoint: aspects can reference siblings.
  # Freeform is `aspectsRoot` (re-rooting) so nested identity is container-relative (A-IDENT 2b).
  aspectsType =
    keyLaws: cnf:
    merge.submodule (
      { config, ... }:
      {
        freeformType = aspectsRoot keyLaws cnf;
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
  aspectType = cnfDoor prelude "gen-aspects.aspectType" (withLaws aspectType);
  aspectSubmodule = cnfDoor prelude "gen-aspects.aspectSubmodule" (withLaws aspectSubmodule);
  aspectsType = cnfDoor prelude "gen-aspects.aspectsType" (withLaws aspectsType);
  aspectsRoot = cnfDoor prelude "gen-aspects.aspectsRoot" (withLaws aspectsRoot);
  aspectOrFn = cnfDoor prelude "gen-aspects.aspectOrFn" (withLaws aspectOrFn);
  mkIsModuleFn = cnfDoor prelude "gen-aspects.mkIsModuleFn" mkIsModuleFn;
  keyCategory = cnfDoor prelude "gen-aspects.keyCategory" keyCategory;
  # The schema has already checked the construction and extends only its own fields.
  schemaRoot =
    laws: cnf: overrides:
    aspectsRoot laws (withModules cnf overrides);
  inherit keyLawsOf;
  # Not entry points, and the reason is structural rather than per-name: `canTake` carries no
  # configuration at all, `aspectId` takes an origin path, `hasClassContent`'s is a class value, and
  # `structuralKeys` is a value.
  inherit
    canTake
    aspectId
    hasClassContent
    includesDefault
    namedSegment
    isTypedAspect
    GT
    classContentType
    kindOf
    oneAt
    mintAspectId
    ;
  inherit moduleAccount;
  inherit ownPlainOptions;
  plainOptions = cnf: ownPlainOptions ++ moduleAccount.plainOptions cnf;
  structuralKeys = nativeStructuralKeys;
  # For the ci-side cell on the refusal (`ci/tests/nested-include-identity.nix`), NOT re-exported from
  # `lib/default.nix`: no published route reaches `unnamedSite` without an address.
  inherit unnamedSite siteRefusal;
  # For the ci-side cells straddling the guard carrier's positions budget and asserting its refusal's
  # text, NOT re-exported from `lib/default.nix`: a consumer reads the refusal, never renders it.
  inherit identityDepth positionsDepthRefusal;
  # the construction key, for `mkAspectModule` (lib/schema.nix)
  inherit keyedConstruction constructionKey;
  # for the guard carrier's content law (lib/guard.nix)
  inherit orEmpty;
  constructionPayload = name: cnf: (cnfFunctor name cnf { } null null).payload;
}
