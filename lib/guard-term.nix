# First-order guards over the one term algebra (den-hoag-lwbb1 unit 2;
# specs/2026-10-02-gen-aspects-first-order-guards-spec.md). A guard is a condition term and a body
# term (design Section 3). This file is gen-aspects' INSTANCE of gen-algebra's core: its declared set,
# its module slots, its admitted formers, the check that runs where a guard meets its `cnf`, and the
# resolver whose read environment carries the framework's door (`cnf.ref`) and, inside one firing, the
# scope the door returns. It stores no closure and applies none: the door and its scope are runtime
# parameters (design G5 scope ruling).
{
  prelude,
  T,
  hashIdentity,
  identityOf,
  isExact,
  keyCategory,
  keyVocab,
  undeclaredRefusal,
  mkIsModuleFn,
  refusalShapeOf,
  refusalReachedText,
}:
let
  inherit (import ./cnf.nix) declaredOf;
  tm = T.term;
  # A refusal is recognised only by gen-algebra's own predicate, exact to `refuse` (den-hoag-s1ua7).
  inherit (T) isRefusal;
  unique =
    xs:
    builtins.attrNames (
      builtins.listToAttrs (
        map (x: {
          name = x;
          value = null;
        }) xs
      )
    );

  # THE IDENTIFIERS A `ref` CARRIES. A door registration identifier is `toJSON` of a one-key
  # `declared`/`nested` record (unifying spec §2.8); a NESTED-GUARD identifier is `toJSON` of a one-key
  # `guard` record, built by `lift` alone (below); anything else is an aspect, by its local key.
  # The prefix is compared by `substring`, never by a regex: a `.*` match over an id of 100000
  # characters overflows the C++ stack uncatchably on nix and Determinate, and the length bound below
  # has not run yet at this point.
  hasPrefix = ps: id: builtins.any (p: builtins.substring 0 (builtins.stringLength p) id == p) ps;
  isDoorId = hasPrefix [
    "{\"declared\":"
    "{\"nested\":"
  ];
  isGuardId = hasPrefix [
    "{\"guard\":"
    "{\"slot\":"
  ];
  isSlotId = hasPrefix [ "{\"slot\":" ];

  # A door id is DECODED only once it matches refId's output grammar, because `builtins.fromJSON`
  # aborts uncatchably on malformed input on all three evaluators. The grammar match itself overflows
  # the C++ stack on long input (a 64002-character string on nix and Determinate; 32002 passes on all
  # three), so the length is bounded first, a quarter of the measured ceiling. At refId's measured
  # growth this admits nesting depth 7 (den v1's measured maximum is 3). The grammar admits only what
  # `toJSON` emits where `fromJSON` decodes it back: no raw control character, a `\u` escape only for
  # U+0001..U+001F (no NUL, no surrogate), an integer of at most 18 digits with no leading zero (a
  # longer one decodes to a float). A string holding bytes that are not UTF-8 is the residue.
  maxIdLength = 8192;
  ctl = builtins.fromJSON "\"\\u0001-\\u001f\"";
  jstr = "\"([^\\\\\"${ctl}]|\\\\([\"\\\\/bfnrt]|u00(0[1-9a-fA-F]|1[0-9a-fA-F])))*\"";
  jseg = "(${jstr}|-?(0|[1-9][0-9]{0,17}))";
  jstrs = "(${jstr}(,${jstr})*)?";
  jreads = "(null|\\[${jstrs}])";
  rxDeclared = "[{]\"declared\":[{]\"reads\":${jreads},\"site\":${jstr}[}][}]";
  rxNested = "[{]\"nested\":[{]\"outer\":${jstr},\"position\":\\[(${jseg}(,${jseg})*)?],\"reads\":${jreads},\"sources\":[{](${jstr}:${jstr}(,${jstr}:${jstr})*)?[}][}][}]";
  decodeDoorId =
    id:
    if
      builtins.isString id
      && builtins.stringLength id <= maxIdLength
      && (builtins.match rxDeclared id != null || builtins.match rxNested id != null)
    then
      builtins.fromJSON id
    else
      null;
  shortId = id: if builtins.stringLength id > 120 then builtins.substring 0 120 id + "…" else id;

  # D as gen-aspects' instance reads it: the framework's set, widened by this library's own context
  # fields (unifying spec OQ5). One value, passed to both the check and the resolver (P3).
  declaredFor =
    cnf:
    let
      d = declaredOf cnf;
    in
    if d == null then
      null
    else
      d
      ++ [
        "class"
        "tags"
      ];

  vocabulary = builtins.filter (f: f != "ReadFrom") T.knownFormers;
  instanceFor = cnf: {
    inherit vocabulary;
    declared = declaredFor cnf;
    slots = {
      isKey = k: keyCategory cnf k == "class";
      admits =
        v: builtins.isAttrs v || builtins.isPath v || (builtins.isFunction v && mkIsModuleFn cnf v);
    };
  };

  # First-order data into its term, by the algebra's own images of Nix data, with the nested guards it
  # meets. A class key's value is left as written (the instance's module slot), so is a function (refused
  # by name by the check); a derivation is handed to `lit`, which refuses it by name.
  #
  # A GUARD NESTED IN A BODY STAYS A GUARD. It is checked as its own clause, under the same cnf, and the
  # body holds `ref <id>` in its place, where `<id>` names its position and its identity; the checked
  # inner record rides beside the body (`__nested`), and the outer's firing resolves the `ref` to it
  # unchanged, so it fires at ITS OWN firing, never at the outer's (as base served it). Its reads are
  # not the outer's, and its identity enters the outer's preimage through the id. Except at the ROOT: a
  # guard (or an `mkIf`) that is a guard's WHOLE body, or the root of a door's output, is not nested but
  # one link of a guard chain, which is one guard (`collapseChain`, `doorChain` below). Below the root the
  # rule above stands.
  #
  # EVERY DESCENT SPENDS FROM ONE DEPTH BUDGET, and exhaustion refuses by name: a cyclic body (a guard
  # whose body holds itself, a self-referential attrset) is unbounded depth by construction, and an
  # unbounded walk over one overflows the stack uncatchably. At 256, a 248-guard chain and a
  # 250-level body were measured to check, key and fire on nix, Determinate and Lix.
  maxLiftDepth = 256;
  # The aspect a nested guard sits in, without the trail of the guards above it (a refusal at depth 256
  # names the aspect and its own depth, never 256 repeated segments).
  rootAt = at: builtins.head (builtins.split ", the guard nested " at);
  showPos = pos: if pos == [ ] then "the body" else builtins.concatStringsSep "." (map toString pos);
  depthRefusal =
    at: pos:
    "gen-aspects.guard: ${at}: guard-depth: the guard body nests deeper than ${toString maxLiftDepth} levels at `${showPos pos}`; a body that deep is almost always CYCLIC (a guard whose body holds itself, or an attrset containing itself). Pass a finite, acyclic body.";
  none = { };
  # The vocabulary and anchor of a guard nested at `pos` in a body judged under `vocab` at `anchor`, as
  # the aspect type gives that position, read segment by segment (`aspectSubmoduleAt`'s freeform slot,
  # `gatedFreeformElem`). An undeclared key is a freeform element: its body sits below the declared
  # aspect, and a listed key opens an ungated subtree. `includes` and an index is a declared aspect
  # position under the gate carried so far. Any other declared key, or a list elsewhere, is no aspect
  # position, so the guard there gets no undeclared-key judgement (`vocab = null`), as a plain body's
  # value at that position gets none.
  nestedKeys =
    vocab: anchor: pos:
    let
      step =
        s: seg:
        if s.vocab == null then
          s
        else if s.inIncludes then
          s
          // {
            inIncludes = false;
            vocab = if builtins.isInt seg then s.vocab // { nesting = null; } else null;
          }
        else if seg == "includes" then
          s // { inIncludes = true; }
        else if builtins.isString seg && !(builtins.elem seg s.vocab.declared) then
          {
            inIncludes = false;
            at = s.at ++ [ seg ];
            vocab = s.vocab // {
              closedKeys = s.vocab.closedKeys && s.vocab.recursiveClosed;
              nesting = {
                anchor = if s.vocab.nesting == null then s.at else s.vocab.nesting.anchor;
                deep = s.vocab.nesting != null;
              };
            };
          }
        else
          s // { vocab = null; };
      # `at` tracks the position only while it is an aspect's, which is all `nesting.anchor` reads.
      walked = builtins.foldl' (s: seg: (step s seg) // { at = (s.at ++ [ (toString seg) ]); }) {
        inherit vocab;
        at = anchor;
        inIncludes = false;
      } pos;
    in
    {
      anchor = anchor ++ map toString pos;
      vocab = if walked.inIncludes then null else walked.vocab;
    };
  liftAt =
    cnf: vocab: anchor: at: depth: pos: v:
    if depth > maxLiftDepth then
      throw (depthRefusal at pos)
    else if builtins.isFunction v && mkIsModuleFn cnf v then
      # A MODULE FUNCTION AT AN ASPECT POSITION OF THE BODY (the whole body, an `includes` element) is a
      # declared module slot, as one at a class key is (design Section 5: "Module functions, the form
      # nixpkgs serves, are declared module slots: carried opaque in guard bodies and never applied by
      # the algebra"). The core admits a slot only as an attrset child at a slot key, so the body holds
      # `ref <id>` at its position and the function rides beside it, as a nested guard does: its
      # POSITION enters the identity, its payload does not (unifying §2.4).
      let
        id = builtins.toJSON { slot.at = pos; };
      in
      {
        term = tm.ref id;
        nested.${id} = v;
        authored = [ ];
        checked = [ ];
      }
    else if T.isTerm v || isRefusal v || builtins.isFunction v then
      {
        term = v;
        nested = none;
        authored = if T.isTerm v then [ v ] else [ ];
        checked = [ v ];
        bare = true;
      }
    # Another library's refusal value, which the plain plane refuses by the same recogniser
    # (den-hoag-3sk7j): the guard plane refuses it too, rather than serve it as data.
    else if refusalShapeOf v != null then
      throw "gen-aspects.guard: ${at}: ${refusalReachedText (refusalShapeOf v)}"
    else if builtins.isAttrs v && (v.__guard or false) == true then
      let
        k = nestedKeys vocab anchor pos;
        inner =
          checkGuardAt cnf k.vocab k.anchor
            "${rootAt at}, the guard nested ${toString (depth + 1)} deep at `${showPos pos}`"
            (depth + 1)
            v;
        id = builtins.toJSON {
          guard = {
            at = pos;
            id =
              let
                i = identityOf inner;
              in
              if isExact i then i.minted else null;
          };
        };
      in
      let
        term = tm.ref id;
      in
      {
        inherit term;
        nested.${id} = inner;
        authored = [ ];
        checked = [ term ];
      }
    else if builtins.isAttrs v && (v.type or null) == "derivation" then
      let
        term = tm.lit v;
      in
      {
        inherit term;
        nested = none;
        authored = [ ];
        checked = [ term ];
      }
    else if builtins.isAttrs v then
      let
        d = depth + 1;
        kids = builtins.mapAttrs (
          k: c:
          if keyCategory cnf k == "class" then
            {
              term = c;
              nested = none;
              authored = if T.isTerm c then [ c ] else [ ];
              checked = [ (if T.isTerm c || isRefusal c then c else tm.attrs { ${k} = c; }) ];
            }
          else if d <= maxLiftDepth && isScalar c then
            {
              term = tm.lit c;
              nested = none;
              authored = [ ];
              checked = [ ];
            }
          else
            let
              x = liftAt cnf vocab anchor at d (pos ++ [ k ]) c;
            in
            if (x.bare or false) && builtins.isFunction x.term then
              x // { checked = [ (tm.attrs { ${k} = x.term; }) ]; }
            else
              x
        ) v;
      in
      {
        term = tm.attrs (builtins.mapAttrs (_: x: x.term) kids);
        nested = builtins.foldl' (acc: x: acc // x.nested) none (builtins.attrValues kids);
        authored = builtins.concatMap (x: x.authored) (builtins.attrValues kids);
        checked = builtins.concatMap (x: x.checked) (builtins.attrValues kids);
      }
    else if builtins.isList v then
      let
        kids = builtins.genList (
          i: liftAt cnf vocab anchor at (depth + 1) (pos ++ [ i ]) (builtins.elemAt v i)
        ) (builtins.length v);
      in
      {
        term = tm.list (map (x: x.term) kids);
        nested = builtins.foldl' (acc: x: acc // x.nested) none kids;
        authored = builtins.concatMap (x: x.authored) kids;
        checked = builtins.concatMap (x: x.checked) kids;
      }
    else
      {
        term = tm.lit v;
        nested = none;
        authored = [ ];
        checked = [ ];
      };
  lift = cnf: v: (liftAt cnf (keyVocab cnf null) [ "<guard>" ] "guard" 0 [ ] v).term;
  # The datum the lift takes to a `lit` at its first test: no function, attrset or list.
  isScalar =
    c:
    let
      ty = builtins.typeOf c;
    in
    ty != "set" && ty != "list" && ty != "lambda";
  # The body the clause is checked over when the lift met nothing refusable: one term, built once.
  groundBody = tm.list [ ];

  nodes = t: [ t ] ++ builtins.concatMap nodes (T.children t);
  refsIn = t: builtins.filter (n: n.__bodyTerm == "Ref") (nodes t);
  # UC1: a door-registration `ref` is admitted only as the whole body. Both scans take the body's nodes,
  # `below` the root for the first.
  misplacedDoorRef = below: builtins.filter (n: n.__bodyTerm == "Ref" && isDoorId n.id) below;
  isDoorBody = body: body.__bodyTerm == "Ref" && isDoorId body.id;
  malformedDoorRef =
    ns: builtins.filter (n: n.__bodyTerm == "Ref" && isDoorId n.id && decodeDoorId n.id == null) ns;

  # gen-algebra's refusal witness is open (`{ left = { code; witness; }; }`, gen-algebra AGENTS.md), so a
  # `message` is read only where it is a string. `lit-payload-throws` carries `message = null`: `tryEval`
  # keeps only that the value failed, not its text, and `or` defaults a missing attribute only, so a
  # present null would be interpolated, an uncatchable coercion error. Its path is the failing value's
  # path inside its literal, not inside the term: gen-algebra refuses when it builds the `lit`.
  render =
    at: l:
    let
      w = l.witness or { };
      m = w.message or null;
    in
    "gen-aspects.guard: ${at}: ${l.code}: ${
      if builtins.isString m then
        m
      else if l.code == "lit-payload-throws" then
        "a value in this guard's term fails when it is read (at its literal path ${
          builtins.toJSON (w.path or [ ])
        }); Nix keeps only that it failed, not its message, so the value itself must be corrected"
      else
        builtins.toJSON (removeAttrs w [ "message" ])
    }"
    + (
      if l.code == "term-function" then
        ". A guard body is data: module content belongs under a class key. A context closure crosses the gen-rules door: declare the aspect through the framework's surface, or write the body as a guard term (`guard (pred.has <coordinate>) <body>`)."
      else
        ""
    );

  # A GUARD CHAIN IS ONE GUARD. A guard whose WHOLE body is a guard, or a module-system `mkIf`, is one
  # sequence of tests over one body, so its normal form is ONE flat n-ary conjunction of the chain's
  # tests, the outer test first, over the last body in the chain: `guard A (guard B b)` and
  # `guard A (mkIf true (guard B b))` check, key and fire as `guard (all [ A B ]) b`. Outer first is a
  # laziness law: `all` resolves through gen-algebra's `scan`, which stops at the first false or the
  # first refusal, so B is read only where A resolved true. The key is a NORMAL FORM for chains, not an
  # identity of meaning: the walk adds no structure and erases none (an authored `all [ (all [A B]) C ]`
  # keeps its own key), and it rewrites one redex, at the root, so a chain nested BELOW another guard's
  # root keeps the shape it was written in (key(N) = key(F) does not give key(guard C N) =
  # key(guard C F)). Each link spends one level of the one depth budget.
  #
  # A link is a guard record that is not a carrier (no `fragments`), or an `mkIf` (`_type` "if"):
  #   * an unchecked guard contributes its `condition`, and the walk continues into its `body`;
  #   * a checked (placed) guard that serves plain data contributes its tests (`__tests`), and the walk
  #     continues into the data it serves;
  #   * a checked guard whose body is a door node's (`ref` to a door registration) is folded as the
  #     unchecked one is, so the placed and the inline door node check alike;
  #   * any other checked guard (its body holds terms or nested guards) is refused by name
  #     (`nested-checked-body`): its checked body cannot be folded into another guard's condition;
  #   * an `mkIf` contributes nothing when its condition is `true`, `not always` when it is `false`, and
  #     is refused by name (`mkif-condition`) when it is not a Boolean. Its content is the next body.
  chainLink =
    b:
    builtins.isAttrs b
    && (((b.__guard or false) == true && !(b ? fragments)) || (b._type or null) == "if");
  collapseChain =
    at: depth: g:
    let
      # `low`: how much deeper the innermost body lies, for the links that are aspects given by value
      go =
        low: conds: d: b:
        if isBodyWrapper b then
          throw (bodyWrapperRefusal at "the guard's whole body" b)
        else if !(chainLink b) then
          {
            inherit conds d b low;
          }
        else if d + 1 > maxLiftDepth then
          throw (depthRefusal at [ ])
        else if (b.__checked or false) then
          (
            if (b.__served or null) != null then
              go (low + givenLower b + (b.__lower or 0)) (conds ++ (b.__tests or [ b.condition ])) (d + 1) b.__served.value
            else if T.isTerm b.body && isDoorBody b.body then
              go (low + givenLower b + (b.__lower or 0)) (conds ++ (b.__tests or [ b.condition ])) (d + 1) b.body
            else
              throw "gen-aspects.guard: ${at}: nested-checked-body: the whole body is a guard already checked elsewhere (a placed guard) whose body holds terms or nested guards, so it cannot be folded into this guard's condition. Write the inner guard inline (`guard <condition> <body>`), or include the placed guard by name (`includes = [ \"<name>\" ]`)."
          )
        else if (b._type or null) == "if" then
          (
            if !(builtins.isBool b.condition) then
              throw "gen-aspects.guard: ${at}: mkif-condition: the body's `mkIf` condition is a ${builtins.typeOf b.condition}, not a Boolean; a guard's whole body may be `mkIf <Boolean> <body>`, and a condition over the context is a guard (`guard <condition> <body>`)."
            else if b.condition then
              go low conds (d + 1) b.content
            else
              go low (conds ++ [ (tm.not tm.always) ]) (d + 1) b.content
          )
        else
          builtins.seq (prelude.checkRequired
            "gen-aspects.guard: ${at}, the guard nested ${toString (d + 1 - depth)} deep at `the body`"
            [
              "condition"
              "body"
            ]
            b
          ) (go (low + givenLower b) (conds ++ [ b.condition ]) (d + 1) b.body);
      r = go 0 [ ] depth g.body;
    in
    if r.d == depth then
      {
        guard = g;
        lower = 0;
        inherit depth;
        tests = [ g.condition ];
      }
    else
      {
        guard = g // {
          condition = if r.conds == [ ] then g.condition else tm.all ([ g.condition ] ++ r.conds);
          body = r.b;
        };
        depth = r.d;
        lower = r.low;
        tests = [ g.condition ] ++ r.conds;
      };

  # The declaration check, where a guard meets its `cnf`: the guard chain at its root (above), the clause
  # (gen-algebra `checkClause`), then the door reference's position and its identifier's domain. Returns
  # the checked record; identity is defined for it only.
  checkGuardAt =
    cnf: vocab: anchor: at: depth0: g0:
    if g0.__checked or false then
      g0
    else
      builtins.seq (prelude.checkRequired "gen-aspects.guard: ${at}" [ "condition" "body" ] g0) (
        let
          collapsed = collapseChain at depth0 g0;
          g = collapsed.guard;
          depth = collapsed.depth;
          lifted = liftAt cnf vocab anchor at depth [ ] g.body;
          body = lifted.term;
          r = T.checkClause (instanceFor cnf) {
            inherit (g) condition;
            body =
              if lifted.bare or false then
                g.body
              else if lifted.checked == [ ] then
                groundBody
              else
                tm.list lifted.checked;
          };
          # A door reference sits only in a term the author wrote: the lift's own references name a nested
          # guard or a module slot, never a door. So the scans read the authored terms, not the lifted body.
          authoredNodes = builtins.concatMap nodes lifted.authored;
          bad = misplacedDoorRef (if T.isTerm g.body then builtins.tail authoredNodes else authoredNodes);
          malformed = malformedDoorRef authoredNodes;
          # The terms' identities, read through gen-algebra's `identityOf` and selected by `isExact`;
          # never `__mint` raw (the contract on gen-algebra's `__mint` line).
          cm = identityOf g.condition;
          bm = identityOf body;
          innerUnmintable = builtins.filter (i: builtins.isAttrs i && !(isExact (identityOf i))) (
            builtins.attrValues lifted.nested
          );
          # The plain-data body's undeclared keys, judged as the aspect type's freeform slot judges a
          # static aspect's (den-hoag-ucgg7); a term body is judged where it fires.
          undeclared =
            if vocab == null || lifted.bare or false then null else undeclaredRefusal true vocab anchor g.body;
        in
        if isRefusal r then
          throw (render at r.left)
        else if malformed != [ ] then
          throw "gen-aspects.guard: ${at}: ref-id-domain: a door registration reference's identifier is outside refId's grammar (or longer than ${toString maxIdLength} characters), so it cannot be read back: ${shortId (builtins.head malformed).id}; build it with gen-algebra's `refId`."
        else if bad != [ ] then
          throw "gen-aspects.guard: ${at}: ref-position: a door registration reference is admitted only as the whole body of a door node; found below the root: ${shortId (builtins.head bad).id}"
        else if undeclared != null then
          throw undeclared
        else
          g
          // {
            __checked = true;
            __tests = collapsed.tests;
            __lower = collapsed.lower;
            # The D this guard was checked under; the resolver must read the same one (P3).
            __checkedUnder = declaredFor cnf;
            # The key vocabulary it was checked under, which its firing judges a fired body by.
            __keys = { inherit vocab anchor; };
            __nested = lifted.nested;
            # A body that is THE LIFT'S IMAGE OF PLAIN DATA (no term its author wrote, nothing nested but
            # module slots) resolves to the data it was lifted from at every context: `resolveFields` takes
            # each lift-made node back to its datum, and a slot's `ref` to its function as written (`envOf`).
            # So firing serves that data and never walks the term back. A nested guard resolves to its
            # CHECKED record, not its source, and an authored term, closed or not (`t.lit "x"`), is a term
            # record whose source is not its value: both resolve.
            __served =
              if lifted.authored == [ ] && builtins.all isSlotId (builtins.attrNames lifted.nested) then
                { value = g.body; }
              else
                null;
            inherit body;
            __mint =
              if isExact cm && isExact bm && innerUnmintable == [ ] then
                {
                  minted = hashIdentity "guard" [ "condition" "body" ] (
                    l:
                    {
                      condition = cm.minted;
                      body = bm.minted;
                    }
                    .${l}
                  );
                }
              else
                {
                  unmintable = "gen-aspects.guard: ${at}: the guard has no identity: ${
                    cm.unmintable or bm.unmintable or (identityOf (builtins.head innerUnmintable)).unmintable
                  }";
                };
          }
      );

  # `vocab` null: the cnf's own (`keyVocab cnf null`), for a guard checked outside an aspect type.
  checkGuardIn =
    vocab: anchor: cnf: at:
    checkGuardAt cnf (if vocab == null then keyVocab cnf null else vocab) anchor at 0;
  checkGuard = cnf: at: checkGuardAt cnf (keyVocab cnf null) [ "<guard>" ] at 0;

  # The coordinates a checked guard reads (ADR-0008 :150): its terms' heads, and a door reference's
  # declared reads, decoded from its identifier (unifying spec §2.7), `null` meaning D.
  refReads =
    cnf: context: id:
    let
      d = declaredOf cnf;
      all = if d == null then builtins.attrNames context else d;
      or' = rs: if rs == null then all else rs;
      r = decodeDoorId id;
    in
    if r == null then
      [ ]
    else if r ? declared then
      or' r.declared.reads
    else
      builtins.attrNames r.nested.sources ++ or' r.nested.reads;
  derivedReads =
    cnf: context: g:
    unique (
      T.readCtxHeads g.condition
      ++ T.readCtxHeads g.body
      ++ builtins.concatMap (n: refReads cnf context n.id) (refsIn g.body)
    );
  # ONE RULE: an inner part fired under an instance reads only coordinates that instance takes (its
  # instance id's formals, `takes`); `readsNotTaken` answers the coordinates `inner` reads outside them.
  readsNotTaken =
    cnf: context: takes: inner:
    builtins.filter (r: !(builtins.elem r takes)) (derivedReads cnf context inner);
  # The formals an instance of `g` takes at `context`: the coordinates it reads that the context supplies
  # (the instance mint's own rule, `lib/instance.nix` `readsOf`).
  instanceTakes =
    cnf: context: g:
    builtins.filter (k: context ? ${k}) (derivedReads cnf context g);
  readsNotTakenRefusal =
    at: what: lacks:
    "gen-aspects.guard: ${at}: returned-reads-not-taken: the function returned ${what} that reads `${builtins.concatStringsSep "`, `" lacks}`, which the function does not take, so its instance would not carry it and every value of it would share one answer. Take the coordinate in the function's pattern.";
  # A module-system wrapper a guard does not distribute over, as a guard's (or a door output's) WHOLE
  # body: `mkMerge`, `mkOverride` (`mkForce`, `mkDefault`), `mkOrder`. Refused by name: silently
  # dropping its definitions is the one wrong answer, and serving it is a carrier split of its own.
  isBodyWrapper =
    b:
    builtins.isAttrs b
    && builtins.elem (b._type or null) [
      "merge"
      "override"
      "order"
    ];
  bodyWrapperRefusal =
    at: where: b:
    "gen-aspects.guard: ${at}: whole-body-wrapper: ${where} is a module-system `${b._type}` wrapper (`mkMerge`, `mkOverride`/`mkForce`/`mkDefault`, `mkOrder`), which a guard does not distribute over, so its definitions would be lost. Write one guard per definition, or put the wrapper under a key of the body.";

  # Each position of `ps` in `v` replaced by what `fireAt` makes of it, in ONE pass: the positions are
  # grouped by their first segment, so a list is rebuilt once however many of its elements are patched
  # (one write per position rebuilds it once per position, quadratic in the fan-out). A position below
  # another is patched first, and the guard above it fires over the patched value. `fireAt` is handed
  # the position and answers `{ value; scope; }`, and so does `patchAt`: its scope is the union of every
  # firing's, each taken from the one firing whose value it patched in (never fired a second time to read
  # it). `at` is the number of steps from the output's root: a position is handed down whole and read at
  # `at`, since shortening it copies it once per level, quadratic in the depth.
  patchAt =
    fireAt: at: ps: v:
    let
      deeper = builtins.filter (p: builtins.length p > at) ps;
      here = builtins.filter (p: builtins.length p == at) ps;
      groups = builtins.groupBy (p: builtins.toJSON (builtins.elemAt p at)) deeper;
      seg = g: builtins.elemAt (builtins.head g) at;
      subs = builtins.mapAttrs (
        _: g:
        patchAt fireAt (at + 1) g (
          if builtins.isList v then builtins.elemAt v (seg g) else v.${seg g}
        )
      ) groups;
      patched =
        if deeper == [ ] then
          v
        else if builtins.isList v then
          builtins.genList (
            i:
            if !(subs ? ${toString i}) then
              builtins.elemAt v i
            # one of several definitions (`mkMerge`): the others stand
            else if (subs.${toString i}.gone or false) && at != 0 && builtins.elemAt (builtins.head ps) (at - 1) == "contents" then
              {
                _type = "merge";
                contents = [ ];
              }
            else
              subs.${toString i}.value
          ) (builtins.length v)
        else
          dropped (v
          // builtins.listToAttrs (
            map (k: {
              name = seg groups.${k};
              value = subs.${k}.value;
            }) (builtins.filter (k: !(subs.${k}.gone or false)) (builtins.attrNames groups))
          ));
      # a part that applies to nobody here is no key of the value; a list keeps its positions
      dropped =
        r: removeAttrs r (map (k: seg groups.${k}) (builtins.filter (k: subs.${k}.gone or false) (builtins.attrNames groups)));
      below = builtins.foldl' (acc: s: acc // s.scope) { } (builtins.attrValues subs);
      top =
        if here != [ ] then
          fireAt (deeper == [ ]) (builtins.head here) patched
        else
          {
            value = patched;
            scope = { };
          };
    in
    {
      inherit (top) value;
      scope = below // top.scope;
      # what a property stands over is gone with it
      gone = top.gone or false || v ? _type && deeper != [ ] && builtins.any (x: x.gone or false) (builtins.attrValues subs);
    };

  # The read environment of one firing. `sources` is `null` where the caller holds none (`applyGuard`),
  # and a door node then refuses by name: the door keys its output on them.
  envOf =
    cnf:
    {
      context,
      sources,
      scope,
      nested ? { },
    }:
    {
      inherit context;
      declared = declaredFor cnf;
      ref =
        id:
        if isGuardId id then
          (
            if nested ? ${id} then
              { right = nested.${id}; }
            else
              {
                left = {
                  code = "ref-unresolved";
                  witness.message = "no guard is nested in this body under ${shortId id}";
                };
              }
          )
        else if !(isDoorId id) then
          { right = id; }
        else if cnf.ref == null then
          {
            left = {
              code = "ref-unresolved";
              witness.message = "no door is supplied (`cnf.ref` is null) to resolve ${id}";
            };
          }
        else if sources == null then
          throw "gen-aspects.guard: a door node fires with the sources of its context (the door keys its output on them); fire it through `instanceOf` or `instancesFor`, which carry them."
        else
          cnf.ref {
            inherit id context sources;
            captured = scope.${id} or null;
          };
    };

  # Fire a checked guard at a context: `null` when its condition is FALSE, else its body's value. A door
  # node's value is the door's output, whose nested door nodes fire HERE, at the same context, under the
  # scope extended by the one the door returned (design G5): the lexically nested path. A nested node
  # whose condition is FALSE stays in the output as a node, and a later firing of it is the fallback.
  # `fireScopedTaking` answers `{ value; scope; }`: `scope` is the scope the firing was handed, extended by
  # every door firing inside it, the nested ones included (the closures of the nodes left in `value`,
  # keyed by nested identifier). Handed back to a later firing of such a node, it is that firing's
  # `captured`, and the fallback is not taken (den-hoag-ohvjc).
  #
  # A DOOR'S OUTPUT IS ITS NODE'S BODY, known only at firing, so a guard chain at the output's root is
  # walked HERE (`doorChain`), at the same firing: an `mkIf` link by its Boolean (`false` delivers `{ }`
  # and its content is never opened), a guard link checked (which normalizes its own chain, above) and
  # fired under the same context and the extended scope. The door node's condition already held, so an
  # empty result is `{ }`, never `null`, which the nested-node callback (`fireAt`) reads as "not fired".
  # The walk and every firing it re-enters spend from ONE depth budget (`depth`, the levels already
  # spent above this firing): a door whose output is its own door node is refused by name at the
  # budget, never walked until the stack overflows. A link the walk fires, and a nested node on the
  # output's root chain, is part of the node's own body, so it may read only the coordinates the function
  # takes, which is what its enclosing INSTANCE takes (`readsNotTaken` against the instance's formals):
  # the instance id is minted over those alone, so a coordinate outside them would give every value of
  # it one shared answer. A whole-body `mkMerge`/`mkOverride`/`mkOrder`
  # output is refused by name (`whole-body-wrapper`), as it is in a declared guard's body.
  # `takes`: the enclosing instance's formals, `null` where this firing is the instance's own (they are
  # then this guard's, `instanceTakes`); a carrier passes the union over its record fragments.
  # `apart`: the firing is an instance's, one value for everybody its id covers. A part inside that reads more than the
  # instance takes is then no part of the value: it stays unfired, and the relation mints it as an instance of its own.
  # A firing for one caller's own context (`applyGuard`) has no such sharing and fires the whole body.
  # `wide`: the instance takes more than this guard reads (lib/instance.nix), and every part inside may read all of it.
  # `ask`: what the reader has of a part that reads more still (lib/instance.nix `askAt`): `{ sources; context; }` to fire
  # it with beside the instance's own, `{ nobody = true; }` where it applies to nobody and is left out, null where there is
  # no one answer. It is asked when the part is, and a part is opened only by who reads it.
  # `element`: what a list in the body hands on of a part that is an element of it, at `pos` (lib/guard.nix `elementOf`).
  # `through pos part takes args answer`: of one fired here, from what it answered, where the firing is an instance's (`ask`).
  # One fired with what `ask` answered that lists something itself is handed on unfired: it is an instance of its own, so what it
  # lists is reached by the way of whoever it was fired for, and not by this body's.
  # `none pos value`: of one whose whole body is switched off.
  # `holds` in the answer: whether the body holds such parts at all, told without opening one.
  # `decided`: the caller has decided the condition TRUE.
  # `opened`: what this very guard opens to at the same arguments (`openedAt`), where the caller holds it.
  # `resultLower`: lays a value deeper (lib/place-lifted.nix), for one a function gave as its whole result.
  fireScopedTaking =
    { apart, decided ? false, wide ? false, ask ? null, element ? asFired, opened ? null, resultLower ? _: _: x: x }: cnf: at: takes:
    fireScopedAt { inherit apart wide ask element opened resultLower; } cnf at 0 decided takes;
  # What a door body opens to before anything is decided about the parts in it: the door's answer, and the guard at each
  # part's position, checked. It depends on what the guard reads and on nothing else about the reader, so readers that agree
  # there can share it (lib/instance.nix `openedFor`); what each makes of the parts is `fireScopedAt`'s. No part is opened.
  openedAt =
    cnf: at: args: g:
    let
      body = T.resolveTerm (envOf cnf (args // { nested = g.__nested or { }; })) g.body;
      res = body.right;
      keys = keysOf cnf g;
      # The position a scope key names, checked to hold a guard in `output`, or the reason it does not.
      decoded = map (id: {
        inherit id;
        r = decodeDoorId id;
      }) (builtins.attrNames res.scope);
      reach =
        p:
        builtins.foldl' (
          acc: s:
          if acc == null then
            null
          else if builtins.isInt s then
            (if builtins.isList acc && s >= 0 && s < builtins.length acc then builtins.elemAt acc s else null)
          else if builtins.isAttrs acc && acc ? ${s} then
            acc.${s}
          else
            null
        ) res.output p;
      located =
        { id, r }:
        let
          p = r.nested.position;
          v = reach p;
        in
        if r == null || !(r ? nested) then
          "a scope key that is not a nested registration identifier: ${shortId id}"
        else if v == null then
          "a scope position ${builtins.toJSON p} that `output` does not hold"
        else if !(builtins.isAttrs v && (v.__guard or false) == true) then
          "a scope position ${builtins.toJSON p} that holds a ${builtins.typeOf v}, not a guard"
        else
          null;
    in
    {
      inherit body;
      problems = builtins.filter (x: x != null) (map located decoded);
      positions = map (d: d.r.nested.position) decoded;
      # A nested guard in the output is checked at its position, as one in an authored body is.
      parts = builtins.listToAttrs (
        map (d: {
          name = builtins.toJSON d.r.nested.position;
          value = checkedPart cnf keys at d.r.nested.position (reach d.r.nested.position);
        }) decoded
      );
    };
  asFired = {
    through = _: _: _: _: r: r.value;
    none = _: v: v;
  };
  # whether a firing's whole body was switched off: it returned nothing
  isOff = r: r ? chained && r.chained.off or false;
  # How much deeper what the guard `g` gives lies where it is the whole result of another: an aspect given by value one import, as in a
  # list (lib/facts.nix `siteAt`); a function written in the result has no place of its own.
  givenLower =
    g:
    let
      m = g.meta or { };
    in
    if builtins.isList (m.loc or null) && !(builtins.elem "includes" (builtins.tail m.loc)) then
      m.importsLower or 0 + 1
    else
      m.importsLower or 0;
  # what a part takes and is handed, where somebody (`answer`) was asked for what it reads beside
  takesOf = takes: answer: if answer == null then takes else takes ++ builtins.attrNames answer.sources;
  argsOf =
    args: scope: answer:
    if answer == null then
      args // { inherit scope; }
    else
      {
        inherit scope;
        context = args.context // answer.context;
        sources = args.sources // answer.sources;
      };
  isElementAt =
    pos:
    let
      n = builtins.length pos;
    in
    n > 1 && builtins.isInt (builtins.elemAt pos (n - 1)) && builtins.elemAt pos (n - 2) != "contents";
  keysOf =
    cnf: g:
    g.__keys or {
      vocab = keyVocab cnf null;
      anchor = [ "<guard>" ];
    };
  checkedPart =
    cnf: keys: at: pos: x:
    let
      k = nestedKeys keys.vocab keys.anchor pos;
    in
    checkGuardAt cnf k.vocab k.anchor at 0 x;
  fireScopedAt =
    how: cnf: at: depth: decided: takes0: args: g:
    if g.__checkedUnder != declaredFor cnf then
      throw "gen-aspects.guard: ${at}: one-declared-set: this guard was checked under the declared set ${builtins.toJSON g.__checkedUnder} and is fired under ${builtins.toJSON (declaredFor cnf)}; a guard is checked and resolved under ONE set, the framework's (fire it through the vocabulary of the cnf that placed it)."
    else
      let
        keys = keysOf cnf g;
        judged =
          v:
          let
            k = keys;
            # A fired body's fields resolve where each is read (ADR-0010 §4(a)): only the key names are
            # judged here, so no field is forced.
            r = if k.vocab == null then null else undeclaredRefusal false k.vocab k.anchor v;
          in
          if r == null then v else throw r;
        takes = if takes0 != null then takes0 else instanceTakes cnf args.context g;
        env = envOf cnf (args // { nested = g.__nested or { }; });
        c = T.resolveTerm env g.condition;
        opened = if how.opened != null then how.opened else openedAt cnf at args g;
        b = opened.body;
        # `x`, `n` imports deeper; `own`: the body, for the links folded into this guard
        laid = n: x: how.resultLower n (keys.vocab.classKeys or [ ]) x;
        own = laid (g.__lower or 0);
        # for the guards in the body, which open to their own
        how' = if how.opened == null then how else how // { opened = null; };
      in
      if !decided && isRefusal c then
        throw (render at c.left)
      else if !decided && !c.right then
        {
          value = null;
          inherit (args) scope;
        }
      else if g.__served != null then
        {
          value = own g.__served.value;
          inherit (args) scope;
        }
      # A checked record is returned as it is, never checked again, so a `//` copy that writes a plain value
      # over a checked guard's `body` reaches here with no term to resolve (`?` reads nothing it tests).
      else if !(g.body ? __bodyTerm) then
        throw "gen-aspects.guard: ${at}: body-not-a-term: this guard was checked, but its body is not a guard term: it was written over after the check (a `//` copy of a placed guard), and a checked guard is never checked again. Build a new guard instead: `guard <condition> <body>`."
      else if isDoorBody g.body && isRefusal b then
        throw (render at b.left)
      else if isDoorBody g.body then
        let
          res = b.right;
          shape =
            msg:
            throw "gen-aspects.guard: ${at}: door-result-shape: the door (`cnf.ref`) answered ${shortId g.body.id} with ${msg}; a door answers `{ right = { output; scope; }; }`, its scope keyed by nested registration identifiers (gen-algebra `refId`) each naming the position of a guard in `output`.";
          isRec = builtins.isAttrs res && res ? output && res ? scope && builtins.isAttrs res.scope;
          inherit (opened) problems;
          scope = args.scope // res.scope;
          fireAt =
            untouched: pos: x:
            let
              # one that holds another part is met with that part patched in
              inner = if untouched then opened.parts.${builtins.toJSON pos} else checkedPart cnf keys at pos x;
              # A nested node on the output's ROOT CHAIN (below `mkIf` links only) is part of the node's
              # own body, so it reads only what the function takes.
              prefix =
                n: builtins.foldl' (v: s: v.${s}) res.output (builtins.genList (i: builtins.elemAt pos i) n);
              onRootChain =
                pos != [ ]
                && builtins.all (s: s == "content") pos
                && builtins.all (n: ((prefix n)._type or null) == "if") (
                  builtins.genList (n: n) (builtins.length pos)
                );
              lacks = if how.apart || onRootChain then readsNotTaken cnf args.context takes inner else [ ];
              answer = if lacks == [ ] || onRootChain || how.ask == null then null else how.ask inner;
              gone = answer != null && answer.nobody or false;
              r =
                if lacks != [ ] && onRootChain then
                  throw (readsNotTakenRefusal at "a function" lacks)
                else if depth + 1 > maxLiftDepth then
                  throw (depthRefusal at pos)
                else if answer != null then
                  # the parts inside it read the same reader's
                  fireScopedAt (how' // { wide = true; }) cnf at (depth + 1) false (takesOf takes answer) (argsOf args scope answer) inner
                else
                  fireScopedAt how' cnf at (depth + 1) false (if onRootChain || how.wide then takes else null) (
                    args // { inherit scope; }
                  ) inner;
              fires = !gone && (lacks == [ ] || onRootChain || answer != null);
            in
            {
              inherit gone;
              value =
                if gone then
                  x
                else if !fires then
                  inner
                else if r.value == null then
                  x
                else if isOff r && isElementAt pos then
                  how.element.none pos r.value
                else if how.ask != null && isElementAt pos then
                  let
                    v = how.element.through pos inner (takesOf takes answer) (argsOf args scope answer) r;
                  in
                  if answer != null && builtins.isAttrs v && v.includes or [ ] != [ ] then inner else v
                else if onRootChain then
                  laid (givenLower x) r.value
                else
                  r.value;
              scope = if !fires || r.value == null then { } else r.scope;
            };
        in
        if !isRec then
          shape "a `right` that is not { output; scope; } (got ${builtins.typeOf res}${
            if builtins.isAttrs res then " with fields " + builtins.toJSON (builtins.attrNames res) else ""
          })"
        else if problems != [ ] then
          shape (builtins.head problems)
        else
          let
            patched = patchAt fireAt 0 opened.positions res.output;
            doorChain =
              d: v:
              if isBodyWrapper v then
                throw (bodyWrapperRefusal at "the door's output" v)
              else if !(chainLink v) then
                {
                  value = judged v;
                  scope = { };
                }
              else if d > maxLiftDepth then
                throw (depthRefusal at [ ])
              else if (v._type or null) == "if" then
                (
                  if !(builtins.isBool v.condition) then
                    throw "gen-aspects.guard: ${at}: mkif-condition: the door output's `mkIf` condition is a ${builtins.typeOf v.condition}, not a Boolean; a door may return `mkIf <Boolean> <body>`, and a condition over the context is a guard (`guard <condition> <body>`)."
                  else if v.condition then
                    doorChain (d + 1) v.content
                  else
                    # nothing was returned: an element of a list is none then, and an aspect is an empty one
                    {
                      value = { };
                      scope = { };
                      off = true;
                    }
                )
              else
                let
                  inner = checkGuardAt cnf keys.vocab keys.anchor at (d + 1) v;
                  lacks = readsNotTaken cnf args.context takes inner;
                  r =
                    if lacks != [ ] then
                      throw (readsNotTakenRefusal at "a condition" lacks)
                    else
                      fireScopedAt how' cnf at (d + 1) false takes (args // { inherit scope; }) inner;
                in
                {
                  value = if r.value == null then { } else laid (givenLower v) r.value;
                  inherit (r) scope;
                  off = r.value == null || r.off or false;
                };
            chained = doorChain depth patched.value;
          in
          {
            value = own chained.value;
            scope = scope // patched.scope // chained.scope;
            holds = opened.positions != [ ];
            # for `isOff`
            inherit chained;
            # the body as the function returned it, its parts unfired: what looks for parts looks here, and opens none
            raw =
              let
                under = v: if builtins.isAttrs v && (v._type or null) == "if" && v.condition == true then under v.content else v;
              in
              under res.output;
          }
      else
        {
          # Each field resolved where it is READ (ADR-0010 §4(a) clause 3; gen-algebra `resolveFields`):
          # a member that refuses refuses at its own read, by name and field, and its siblings resolve.
          # The door body above stays whole: its output is a sealed product the scope is defined over.
          value = own (judged (
            T.resolveFields env (
              p: l: throw (render "${at}, field `${builtins.concatStringsSep "." (map toString p)}`" l)
            ) g.body
          ));
          inherit (args) scope;
        };
  # A checked guard's condition decided at a context: `true` or `false` where it resolves, `null` where
  # the evaluator refuses it for an absent coordinate (R, under the open world; under a declared set
  # that absence is FALSE). Any other refusal throws. `holds` reads `null` as not-TRUE: the instance
  # relation's minting pre-filter, which mints nothing there and decides nothing.
  decide =
    cnf: context: g:
    let
      c = T.resolveTerm (envOf cnf {
        inherit context;
        sources = null;
        scope = { };
      }) g.condition;
    in
    if isRefusal c then
      (if c.left.code == "absent-coordinate" then null else throw (render "condition" c.left))
    else
      c.right;
  holds =
    cnf: context: g:
    decide cnf context g == true;
in
{
  inherit
    instanceFor
    declaredFor
    lift
    checkGuard
    checkGuardIn
    derivedReads
    readsNotTaken
    instanceTakes
    fireScopedTaking
    openedAt
    isOff
    decide
    holds
    isDoorId
    isDoorBody
    render
    maxLiftDepth
    maxIdLength
    ;
}
