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
#   3. a CYCLE EDGE: a typed value (`isTypedAspect`) whose declared path `meta.loc` (a list of strings)
#      equals that of a typed ANCESTOR ON ITS OWN WALK PATH, whose identity is that ancestor's by
#      `facts.nix` `isCanonical`'s comparison (`id_hash` and `key`; `id_hash` is forced first, so a
#      caller-written `meta.loc` refuses at the type's own check), and whose attribute-name set is the
#      ancestor's. An edge entry `{ path; edge = { kind = "alias"; target = <ancestor path>; }; }`,
#      never descended. At most one ancestor passes every conjunct (two that did would be equal, and the
#      lower would itself have been an edge), so the target is unique;
#   4. otherwise a node entry `{ path; value; }`, descended, pushing `{ path; loc; value; }` when it
#      is typed.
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
# The price is recorded rather than closed, fast and loud: see
# `reports/den-hoag-diwuf-vt1wn-cyclic-spec-v0.md`, `reports/den-hoag-vt1wn-cycle-shapes-scout-v0.md`
# §1 and AGENTS.md, "Measured traps".
let
  # A guard leaf: a guard record (__guard, guard.nix), included as a leaf entry, never recursed into.
  isGuardLeaf = v: builtins.isAttrs v && (v.__guard or false);
  isNestedAspect = v: builtins.isAttrs v && v ? name && !(isGuardLeaf v);

  walkWith =
    {
      # The type's typed-value test (`types.nix`): a value the aspect type stamped.
      isTypedAspect,
    }:
    let
      # A typed value's declared path, or null: only a list of strings is a path.
      locOf =
        v:
        if
          isTypedAspect v
          && builtins.isAttrs (v.meta or null)
          && v.meta ? loc
          && builtins.isList v.meta.loc
          && builtins.all builtins.isString v.meta.loc
        then
          v.meta.loc
        else
          null;

      # Case 3's target: the ancestor this value revisits, or null.
      revisitOf =
        ancestors: v: l:
        let
          hits = if l == null then [ ] else builtins.filter (anc: anc.loc == l) ancestors;
          same =
            anc:
            v.id_hash == anc.value.id_hash
            && v.key == anc.value.key
            && builtins.attrNames v == builtins.attrNames anc.value;
          matched = builtins.filter same hits;
        in
        if hits == [ ] then
          null
        else
          builtins.seq v.id_hash (
            if matched == [ ] then null else builtins.elemAt matched (builtins.length matched - 1)
          );

      collectEntries =
        prefix: ancestors: aspect:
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
          if isGuardLeaf v then
            [ node ]
          else if !(isNestedAspect v) then
            [ ]
          else
            let
              l = locOf v;
              target = revisitOf ancestors v l;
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
              ++ collectEntries path (
                if l == null then
                  ancestors
                else
                  ancestors
                  ++ [
                    {
                      inherit path;
                      loc = l;
                      value = v;
                    }
                  ]
              ) v
        ) (builtins.attrNames aspect);
    in
    {
      # `walk aspects` → [ { path = [ seg … ]; value = <the aspect value>; }
      #                  | { path = [ seg … ]; edge = { kind = "alias"; target = [ seg … ]; }; } … ],
      # parent before children. An edge entry is a position, never a node.
      walk = collectEntries [ ] [ ];
    };
in
{
  inherit isGuardLeaf isNestedAspect walkWith;
}
