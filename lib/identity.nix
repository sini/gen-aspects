# Aspect identity: a declaration's key is its declared path, rendered by `path.nix`'s one injective
# rendering (identity design §1).
{
  prelude,
  hashIdentity,
  identityOf,
  isExact,
}:
let
  # The rendering of a record's OWN fields. It is the key only of a record with no declared path
  # (`meta.loc`: an include element, a hand-built record); a placed declaration keys by `meta.loc`.
  aspectPath = a: (a.meta.aspect-chain or [ ]) ++ [ (a.name or "<anon>") ];

  inherit (import ./path.nix) render parse;
  pathKey = render;

  # keyRef — an origin-qualified reference to a node that may live OUTSIDE the local fixpoint
  # (cross-source direct-use, gen-link federation, decision 6). Accepts a structured `{ origin; path }`
  # (origin/path each a list, or a "/"-joined string) OR a bare "origin/seg/seg" string. Marked
  # `__keyRef` so the includes element type recognizes it BEFORE aspectType's accept-all merge absorbs
  # it as a nested aspect. Carries `.key` (= pathKey path) so a reference's target key is inspectable
  # uniformly with an aspect's own `.key`. The string sugar splits through `path.nix`'s `parse`, so
  # `"f%2Fx"` names the one segment `f/x`.
  splitSlash = parse;

  # keyRef's refusal (ADR-0025 item 1). It names the TYPE and never interpolates the value, because
  # interpolating a non-string is itself the coercion abort the refusal replaces, and `typeOf` is
  # total. Both segment fields are checked, not just `path`'s presence: a `path = 3` or a
  # `path = [ { … } ]` otherwise aborts inside `pathKey`, and a bad `origin` is admitted here and
  # aborts downstream in gen-link. The checks are forced ahead of the result, so the refusal fires
  # where the reference is written.
  keyRefRefusal =
    got:
    "gen-aspects.keyRef: got ${got}, expected a reference: an origin-qualified string "
    + "(\"<origin>/<path>\") or { path; origin ? [ ]; }, each a \"/\"-joined string or a list of strings";
  keyRefSegments =
    field: v:
    if builtins.isString v then
      splitSlash v
    else if builtins.isList v && builtins.all builtins.isString v then
      v
    else
      throw (
        keyRefRefusal (
          "${field} = ${builtins.typeOf v}" + (if builtins.isList v then " holding a non-string" else "")
        )
      );
  keyRef =
    ref:
    let
      r =
        if builtins.isString ref then
          (
            let
              parts = splitSlash ref;
            in
            # "" or all separators leaves no origin segment, and `head []` is an uncatchable abort.
            if parts == [ ] then
              throw (keyRefRefusal "the string \"${ref}\", which has no non-empty segment")
            else
              {
                origin = [ (builtins.head parts) ];
                path = builtins.tail parts;
              }
          )
        else if builtins.isAttrs ref && ref ? path then
          ref
        else
          throw (
            keyRefRefusal (if builtins.isAttrs ref then "a set with no 'path' field" else builtins.typeOf ref)
          );
      originList = keyRefSegments "origin" (r.origin or [ ]);
      pathList = keyRefSegments "path" r.path;
    in
    builtins.seq originList (
      builtins.seq pathList {
        __keyRef = true;
        origin = originList;
        path = pathList;
        key = pathKey pathList;
      }
    );

  # A name the author wrote, not one the type defaulted: an unnamed include element's default `name`
  # (and its `description`, `Aspect <name>`) renders its declaration address, one JSON segment that
  # starts `[[` for a labelled guard, `["` for a string anchor, or `[{` where the address opens on a marker (an option default's `{"default":true}`,
  # an open child's root `{"open":…}`) (`types.nix` `declSegment`); nixpkgs' list position
  # `[definition N-entry M]` is the default anywhere else a list element is not handed one.
  isMeaningfulName =
    name:
    name != "<anon>"
    && name != "<function body>"
    && !(prelude.hasPrefix "[definition " name)
    && !(prelude.hasPrefix "[\"" name)
    && !(prelude.hasPrefix "[{" name)
    && !(prelude.hasPrefix "[[" name);

  # The carrier's declared path for a refusal, rendered without coercing a malformed `meta.loc`
  # (interpolating a non-string is itself an uncatchable abort).
  carrierAt =
    g:
    let
      loc = g.meta.loc or null;
    in
    if builtins.isList loc && loc != [ ] && builtins.all builtins.isString loc then
      "`${pathKey loc}`"
    else
      "an unplaced carrier";

  # Multi-def guard carrier identity (den-hoag-sezf Arm B, den-hoag-47cn). A carrier of record and
  # unconditional fragments is inert first-order structure, so the one mint takes it over its ordered
  # fragment list (ADR-0034: one minting authority). A record fragment enters as its own term identity,
  # and a plain fragment as its definition as written, a labelled component the mint encodes with its
  # type tags, so `{ outPath = "X"; }` and `"X"` are two fragments. A fragment the mint cannot take (a
  # lambda, a path, a derivation, a value past its bounds) is the mint's own named refusal, naming kind
  # `guard-carrier`.
  #
  # ADR-0034's sealed limb: a fragment's total tag is `coerced` (absent reads `false`). A coerced
  # fragment holding a module function's applied element (`ofFunctions`, den-hoag-cgobz) is sealed: it
  # has no identity, and the carrier holding one refuses by name when its identity is demanded, never a
  # site-local fallback. A typed fragment of plain definitions alone repeats what their `decl`s mint,
  # so it is skipped (den-hoag-3849t). A placed carrier's declaration key is its declared path
  # (`rawKeyOf`), so only a demand for the TERM's identity reaches this refusal.
  sealedCarrierRefusal =
    g:
    "gen-aspects: identity: the guard carrier at ${carrierAt g} holds a module function's applied "
    + "element, which is sealed: it has no identity, so the carrier has none (ADR-0034). Its declaration "
    + "keys by its declared path (`key`); to give the term an identity, write the module function's "
    + "content as data or as a guard term.";

  fragmentToken =
    g: f:
    if f.coerced or false then
      (if f.ofFunctions or true then throw (sealedCarrierRefusal g) else "skip")
    else if f.kind == "record" then
      { guard = termGuardId f; }
    else
      { body = f.decl or f.body; };

  carrierKey =
    g:
    let
      toks = builtins.filter (t: t != "skip") (map (fragmentToken g) g.fragments);
    in
    hashIdentity "guard-carrier" [ "fragments" ] (l: { fragments = toks; }.${l});

  # A guard record no constructor builds: `guard` always carries `condition`, and the aspect type's
  # carrier carries `fragments` (ADR-0025 item 1).
  bareGuardRefusal =
    "gen-aspects: identity: a guard record with neither `condition` nor `fragments` has no identity. "
    + "A guard record is built by `guard` (a term over `pred`) or by the aspect type's carrier.";

  # A first-order guard's identity is its mint over (condition, body), attached where it was checked
  # against its `cnf` (lib/guard-term.nix): defined for a checked guard only, and refused by name when
  # the mint cannot take it (ADR-0034, REFUSED). No source-position fallback.
  # Dispatched on gen-algebra's `identityOf` tag: an unchecked guard carries no `__mint`, so it is on
  # the unmigrated arm.
  termGuardId =
    g:
    let
      i = identityOf g;
    in
    if isExact i then
      i.minted
    else if i ? unmintable then
      throw i.unmintable
    else
      throw "gen-aspects: identity: a first-order guard has an identity once it is checked against its cnf (placed at an aspect position, or fired through a vocabulary); this one is unchecked.";

  # guardKey: a guard TERM's identity, one mint for every arm and no source-position fallback.
  # Reynolds "Elimination of Higher-Order Functions": the constructor tag (the condition term) is the
  # principled kind identity, replacing source position.
  guardKey =
    g:
    if g ? condition then
      termGuardId g
    else if g ? fragments then
      carrierKey g
    else
      throw bareGuardRefusal;
  # The declared path's shape (ADR-0025 item 1: malformed caller input refuses by name, catchably).
  # `meta` is freeform, so `meta.loc` takes any value, and a non-list or a non-string segment
  # otherwise aborts the evaluator inside `pathKey`/`init`, where `tryEval` cannot see it. The
  # refusal names the type and never interpolates the value, as `keyRefRefusal` does.
  declaredPathRefusal =
    got:
    "gen-aspects: identity: meta.loc is ${got}, expected the declared path: a non-empty list of strings. "
    + "meta.loc is stamped by the aspect type from the position the aspect is declared at; remove the definition.";
  declaredPath =
    a:
    let
      loc = a.meta.loc;
    in
    if !(builtins.isList loc) then
      throw (declaredPathRefusal "a ${builtins.typeOf loc}")
    else if loc == [ ] then
      throw (declaredPathRefusal "an empty list")
    else if !(builtins.all builtins.isString loc) then
      throw (declaredPathRefusal "a list holding a non-string")
    else
      loc;
  # A record is a DECLARATION when the type stamped its declared path (`meta.loc`, null when unstamped).
  isDeclared = a: builtins.isAttrs (a.meta or null) && (a.meta.loc or null) != null;
  # Renders a caller-set chain for the refusal below without coercing it: interpolating a
  # non-string is itself an uncatchable abort.
  renderChain =
    chain:
    if builtins.isList chain && builtins.all builtins.isString chain then
      "[ ${prelude.concatStringsSep " " chain} ]"
    else
      "a ${builtins.typeOf chain}";
  # A static declaration's key. Its chain is a rendering of the declared path (`init loc`), so a
  # chain that says otherwise is refused by name rather than honoured or ignored (identity design Q4).
  checkedPath =
    a:
    let
      loc = declaredPath a;
      chain = a.meta.aspect-chain or null;
    in
    if (a.__guard or false) == true then
      loc
    else if chain != null && chain != prelude.init loc then
      throw (
        "gen-aspects: identity: `${pathKey loc}` sets meta.aspect-chain = ${renderChain chain}, "
        + "which contradicts its declared path [ ${prelude.concatStringsSep " " loc} ]. meta.aspect-chain "
        + "is a rendering of the declared path and never an identity input; remove the definition."
      )
    else
      loc;
  rawKeyOf =
    a:
    if isDeclared a then
      pathKey (checkedPath a)
    else if (a.__guard or false) == true then
      guardKey a
    else
      pathKey (aspectPath a);
in
{
  inherit
    aspectPath
    pathKey
    ;
  parsePath = parse;
  inherit
    isMeaningfulName
    guardKey
    keyRef
    isDeclared
    checkedPath
    ;

  # A DECLARATION's key: origin + declared path (identity design §1), the origin entering at `aspectId`.
  # The declared path is `meta.loc`, which the type stamps on every placed declaration: a guard leaf
  # (placement, types.nix: the single record and the carrier alike) and a static aspect alike. Never
  # `name` or `meta.aspect-chain`, which are renderings a caller can set; a static's chain that contradicts
  # its declared path refuses by name (identity design Q4). A guard's `guardKey` is the TERM's identity and
  # never the declaration's: the class payload is outside the term's mint (ADR-0034 a0gc), so keying the
  # declaration by it gave two declarations with one condition and one non-class body one key, and one
  # instance. Only a record with no declared path (an unplaced guard, a hand-built record, the container
  # root) keys by its own fields.
  # A typed aspect's checked `key` option is forced first, so a declared path forced past the type
  # (an mkForce'd `meta.loc`) refuses at every reader, not only at the option.
  aspectKey = a: builtins.seq (a.key or null) (rawKeyOf a);
  rawKey = rawKeyOf;
}
