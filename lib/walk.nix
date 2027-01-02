# The aspect-tree WALK: the node-membership predicate and the descent, held ONCE.
#
# Membership is gen-aspects' own domain knowledge — a nested aspect or a guard leaf is a node,
# class content is not, and a leaf is never recursed into. Two readers need it: `flatten.nix`
# renders the walk as a path-keyed registry, and `facts.nix` reads the same walk for the node
# set and the node values. Held here so the predicate has ONE definition rather than one copy
# per reader (ADR-0013 forbids exactly that duplication).
#
# Detection is structural — no hardcoded key lists:
# - Nested aspects have `name` (from aspectSubmodule), class content and primitives don't
# - Guard leaves — guard records (__guard, guard.nix) — are included as leaf entries but never
#   recursed into
#
# Each entry carries its walk position as a SEGMENT LIST, not a joined string. Joining is a
# rendering, and a rendering belongs to the reader that wants it: `flatten` joins with "/",
# `facts` joins an origin-qualified id. Handing readers the joined string is what makes a
# consumer split it again to recover the position.
#
# ── A TYPED REVISIT IS AN EDGE (den-hoag-vt1wn) ──────────────────────────────────────────────────
# Each attribute `k` of a node, at `path`, is classified in this order, and the first case wins:
#   1. a guard leaf: a node entry, never descended;
#   2. not a nested aspect: skipped;
#   3. a CYCLE EDGE: a typed value (`isTypedAspect`) whose identity is that of a typed ANCESTOR ON ITS
#      OWN WALK PATH by `facts.nix` `isCanonical`'s comparison (`id_hash` and `key`), whose declared path
#      `meta.loc` (a list of strings) equals that ancestor's, and whose attribute-name set is the
#      ancestor's. The identity pair is compared FIRST, and `meta.loc` is read only against an
#      identity-matching ancestor, so a node with no such ancestor never has its `meta.loc` read (a
#      caller-written `meta.loc` on a merged node is refused by the type's own check when `id_hash` is
#      forced, as without case 3). An edge entry
#      `{ path; edge = { kind = "alias"; target = <ancestor path>; }; }`, never descended. At most one
#      ancestor passes every conjunct (two that did would be equal, and the lower would itself have
#      been an edge), so the target is unique;
#   4. otherwise a node entry `{ path; value; }`, descended, pushing `{ path; value; }` when it is
#      typed.
# The ancestor list holds the typed nodes of the current path only (O(depth), never a seen-set over
# the tree), so siblings, diamonds and acyclic aliases walk exactly as they would without case 3.
# The attribute-name conjunct keeps a shape-different copy below its own node (a `removeAttrs` copy)
# a node. The one finite answer case 3 moves is a same-identity, same-shape copy below its own
# ancestor (`parent.loop = config.aspects.parent // { loop = null; }`): an edge, where it was a node.
# The walk compares no values: only lists of strings and strings.
#
# Collects entries as a list (O(n) via concatMap); the reader does a single listToAttrs,
# avoiding the O(n²) cost of accumulating with foldl'+//.
# The predicates are dependency-free (builtins only). Case 3 needs the type's typed-value test, so
# `walkWith` takes it, and `lib/default.nix` builds the walk once and hands it to every reader.
#
# ★ F-NWF / F-DEEP, an ADR-0025 item 1 declared exception (defaulted, reversible; den-hoag-vt1wn).
# `collectEntries` recurses with no depth formal, so it aborts UNCATCHABLY
# (`stack overflow; max-call-depth exceeded`, which `tryEval` does not contain) on two input
# classes:
# - F-NWF: a non-well-founded tree whose revisit is not a typed identity revisit (case 3): a raw
#   named heap cycle, a named cycle injected with `mkForce`, and the unnamed injected cycle (Q7).
#   These are open limitations, not fixed. The typed alias cycle (`parent.loop =
#   config.aspects.parent`) closes by case 3. The others cannot: there is no cycle-safe pointer test
#   in pure Nix, so a value comparison that closed them would abort, or a test without one would
#   emit a false edge, on a same-shaped acyclic chain that answers (den-hoag-vt1wn spec v2 §2.2).
# - F-DEEP: a well-founded tree past a context-dependent ceiling (about 3000-3500 levels at top
#   level and default `max-call-depth`, lower under an already-deep caller). The ceiling is real,
#   but no constant sits at it — ADR-0032 forbids a bound that refuses input which has a value in
#   some context and still fails to pre-empt the abort in another.
# - RESIDUAL, out of contract (a forged stamp, never written by the type): a node that copies a typed
#   ancestor's `id_hash` and `key` (an identity forgery) and whose OWN `meta.loc` diverges or throws
#   when read. Case 3 reads that node's `meta.loc` because its identity matches, so a throwing element
#   is a catchable throw and a diverging one an uncatchable abort, where the walk without case 3
#   answered. Node-local forged data only: a node with no identity-matching typed ancestor, an untyped
#   value, and every other field are not read. Not a waiver for any other input.
# The price is recorded rather than closed, fast and loud: see
# `reports/den-hoag-diwuf-vt1wn-cyclic-spec-v0.md`, `reports/den-hoag-vt1wn-cycle-shapes-scout-v0.md`
# §1 and AGENTS.md, "Measured traps".
let
  # A guard leaf: a guard record (__guard, guard.nix), included as a leaf entry, never recursed into.
  isGuardLeaf = v: builtins.isAttrs v && (v.__guard or false) == true;
  isDrv = import ./is-derivation.nix;
  # A value carried whole: a derivation or an option type, which holds itself. It is no aspect, and what stands in it is
  # data. One whose `type` or `_type` does not open is not known to be either, and its keys are asked as any set's are.
  # Asked of a set with one of their keys alone.
  isWhole = v: (builtins.tryEval (isDrv v || (v._type or null) == "option-type")).value;
  # What the aspect type stamped is an aspect, whatever its keys are called, and is not asked for `type`.
  isNestedAspect =
    v:
    builtins.isAttrs v
    && v ? name
    && !(isGuardLeaf v)
    && (v ? id_hash && v ? key || !((v ? outPath || v ? _type) && isWhole v));

  walkWith =
    {
      # The type's typed-value test (`types.nix`): a value the aspect type stamped.
      isTypedAspect,
      # the options every aspect has whose declared type holds no set (`types.nix` `plainOptions`)
      plain,
    }:
    let
      # A typed value's declared path, or null: only a list of strings is a path.
      locOf =
        v:
        if
          builtins.isAttrs (v.meta or null)
          && v.meta ? loc
          && builtins.isList v.meta.loc
          && builtins.all builtins.isString v.meta.loc
        then
          v.meta.loc
        else
          null;

      # Case 3's target: the ancestor this typed value revisits, or null. Identity first; `meta.loc`
      # is read only when an ancestor's identity matches.
      revisitOf =
        ancestors: v:
        let
          idHits = builtins.filter (anc: v.id_hash == anc.value.id_hash && v.key == anc.value.key) ancestors;
          l = if idHits == [ ] then null else locOf v;
          locHits = if l == null then [ ] else builtins.filter (anc: locOf anc.value == l) idHits;
          matched = builtins.filter (anc: builtins.attrNames v == builtins.attrNames anc.value) locHits;
        in
        if matched == [ ] then null else builtins.elemAt matched (builtins.length matched - 1);

      # The keys of `aspect` the walk reads: `skip k` drops key `k` of a node BELOW the top level
      # before its value is read; the top level's keys are aspect names, never content keys.
      # An option of an aspect whose declared type holds no set (`plain`) is no position of an aspect, so the walk never
      # opens it. In a set that the type did not stamp, such a name is a key like any other.
      keysOf =
        plain: skip: prefix: aspect:
        if prefix == [ ] then
          builtins.attrNames aspect
        else
          builtins.filter (k: !(skip k)) (
            builtins.attrNames (if isTypedAspect aspect then removeAttrs aspect plain else aspect)
          );

      # `mayFail aspect k`: a key that may fail to open. Such a key is an edge whose end is unknown, no node and no
      # absence: who reads its target gets the key's own error. Any other key that does not open refuses the walk.
      collectEntries =
        plain: mayFail: skip: prefix: ancestors: aspect:
        builtins.concatMap (
          k:
          let
            v = aspect.${k};
            path = prefix ++ [ k ];
            node = {
              inherit path;
              value = v;
            };
          in
          if mayFail != null && prefix != [ ] && mayFail aspect k && !(opens v) then
            [ (unknownAt path v) ]
          else if isGuardLeaf v then
            # No guard leaf is entered, and listing one judges nothing: a fault stops only what asks for it. A
            # carrier with a plain definition is handed out marked, so that firing the value the walk hands out
            # (`guard.nix` `applyGuardIn`) judges those definitions (lib/types.nix `judgePlain`). The value in the
            # tree is unmarked, and a direct read of a good key of it is served.
            (
              if v ? __judged then
                [
                  (
                    node
                    // {
                      value = v // {
                        __judgeOnFire = true;
                      };
                    }
                  )
                ]
              else
                [ node ]
            )
          else if !(isNestedAspect v) then
            [ ]
          else
            let
              typed = isTypedAspect v;
              target = if typed then revisitOf ancestors v else null;
            in
            if target != null then
              [
                {
                  inherit path;
                  edge = {
                    kind = "alias";
                    target = target.path;
                  };
                }
              ]
            else
              [ node ]
              ++ collectEntries plain mayFail skip path (
                if typed then
                  ancestors
                  ++ [
                    {
                      inherit path;
                      value = v;
                    }
                  ]
                else
                  ancestors
              ) v
        ) (keysOf plain skip prefix aspect);
      opens = v: (builtins.tryEval (isGuardLeaf v)).success;
      unknownAt = path: v: {
        inherit path;
        edge = {
          kind = "unknown";
          target = builtins.seq (isGuardLeaf v) path;
        };
      };

      # What the graph itself stands on is asked as ever: an identity, and a guard that a module function returned.
      isPremise = k: k == "key" || k == "id_hash" || k == "__bodyTerm";
      descends = ancestors: v: isNestedAspect v && !(isTypedAspect v && revisitOf ancestors v != null);
      pushed =
        ancestors: path: v:
        if isTypedAspect v then
          ancestors
          ++ [
            {
              inherit path;
              value = v;
            }
          ]
        else
          ancestors;

      # `[ v ]`, `v` the value at the first of `keys`, or below it, that does not open, in the walk's own order; else null.
      # It never goes past that one: beside a leaf that the type refuses may stand a value without an end (a derivation's
      # `out`, an option's type), which the walk has never entered.
      # `enters v`: whether a nested value is entered at all.
      firstFault =
        enters: plain: mayFail: skip: prefix: ancestors: aspect:
        builtins.foldl' (
          found: k:
          let
            v = aspect.${k};
            path = prefix ++ [ k ];
          in
          if found != null then
            found
          else if !(isPremise k) && !(opens v) then
            if mayFail aspect k then null else [ v ]
          else if descends ancestors v && enters v then
            builtins.seq (if isTypedAspect v then builtins.seq v.id_hash v.key else null) (
              firstFault enters plain mayFail skip path (pushed ancestors path v) v (keysOf plain skip path v)
            )
          else
            null
        ) null;

      # The walk of a tree that does not open whole: a key of a top-level aspect is unknown where it, or a key below it,
      # does not open. The aspect and its other keys are walked as ever.
      collectKnown =
        plain: mayFail: skip: aspects:
        builtins.concatMap (
          name:
          let
            aspect = aspects.${name};
            ancestors = pushed [ ] [ name ] aspect;
          in
          if !(descends [ ] aspect) then
            collectEntries plain null skip [ ] [ ] { ${name} = aspect; }
          else
            [
              {
                path = [ name ];
                value = aspect;
              }
            ]
            ++ builtins.concatMap (
              k:
              let
                v = aspect.${k};
                path = [
                  name
                  k
                ];
                alone = collectEntries plain null skip [ name ] ancestors { ${k} = v; };
                below = collectEntries plain mayFail skip path (pushed ancestors path v) v;
                fault = firstFault (_: true) plain mayFail skip path (pushed ancestors path v) v (
                  keysOf plain skip path v
                );
              in
              if !(isPremise k) && !(opens v) then
                [ (unknownAt path v) ]
              else if !(descends ancestors v) then
                alone
              else if (builtins.tryEval (builtins.seq below null)).success then
                [
                  {
                    inherit path;
                    value = v;
                  }
                ]
                ++ below
              # An identity below it that refuses is no key that failed: it refuses the graph.
              else if
                builtins.seq (if isTypedAspect v then builtins.seq v.id_hash v.key else null) fault == null
              then
                below
              else
                # The key itself opened: a nested aspect stands there, whatever declares it.
                [ (unknownAt path (builtins.head fault) // { within = true; }) ]
            ) (keysOf plain skip [ name ] aspect)
        ) (builtins.attrNames aspects);
    in
    {
      # `walk aspects` → [ { path = [ seg … ]; value = <the aspect value>; }
      #                  | { path = [ seg … ]; edge = { kind = "alias"; target = [ seg … ]; }; }
      #                  | { path = [ seg … ]; edge = { kind = "unknown"; target = <the key's own error>; }; } … ],
      # parent before children. An edge entry is a position, never a node.
      walk = collectEntries plain null (_: false) [ ] [ ];
      # `walkSkipping unopened plain whole mayFail skip aspects`: the same walk, never reading a key `skip` names inside an
      # aspect. `graphCore` skips `includes`, a list and so never a nested aspect, and every declared
      # key (class, channel, facet). A declared key's value is content and never a nested aspect, so
      # skipping it has two effects. First, an unreached aspect's
      # class, channel or facet definitions are not forced (README, "evaluated only when the consuming
      # NixOS evaluation imports it"). Second, a channel or facet value that carries a `name`
      # attribute is never read as a nested aspect. `walk` (and so `flatten`) takes no cnf and skips
      # nothing, so it still reads such a value as a node (den-hoag-f4yqv).
      #
      # The tree is walked as it is. Only where that is refused is it walked again, and a key that does not open is an
      # edge of kind `unknown`. With `whole`, the keys `mayFail` names alone are let be, and any other refuses.
      #
      # An aspect that does not open itself (a module of it throws, so its keys are not known) is a node by its name alone:
      # `unopened name error` is its value, and an edge of kind `unknown` at its own place (`itself`) gives the same error.
      # What ends the evaluation is no error that is seen here.
      walkSkipping =
        unopened: plain: whole: mayFail: skip: written:
        let
          walked = collectEntries plain null skip [ ] [ ] written;
          names = builtins.partition (k: opens written.${k}) (builtins.attrNames written);
          aspects = removeAttrs written names.wrong;
          closed = builtins.concatMap (k: [
            {
              path = [ k ];
              value = unopened k (builtins.seq (isGuardLeaf written.${k}) null);
            }
            (unknownAt [ k ] written.${k} // { itself = true; })
          ]) names.wrong;
        in
        if (builtins.tryEval (builtins.seq walked null)).success then
          walked
        else if whole then
          closed ++ collectEntries plain mayFail skip [ ] [ ] aspects
        else
          closed ++ collectKnown plain mayFail skip aspects;
      # `walkWhole skip aspects`: the same walk, which a key that does not open refuses.
      walkWhole = skip: collectEntries plain null skip [ ] [ ];
      # `faultIn plain mayFail skip own elem`: the first key that does not open of one value that stands at no place of the tree, an include element;
      # its keys that `own` names are not asked. A hand can put there what the type never saw, so a derivation, which holds
      # itself, is not entered.
      faultIn =
        plain: mayFail: skip: own: elem:
        firstFault (v: !(builtins.tryEval (v.type or null == "derivation")).value) plain mayFail skip
          [ "elem" ]
          (pushed [ ] [ "elem" ] elem)
          elem
          (builtins.filter (k: !(own k)) (keysOf plain skip [ "elem" ] elem));
    };
in
{
  inherit isGuardLeaf isNestedAspect walkWith;
}
