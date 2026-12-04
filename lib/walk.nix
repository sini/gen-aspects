# The aspect-tree WALK: the node-membership predicate and the descent, held ONCE.
#
# Membership is gen-aspects' own domain knowledge — a nested aspect or a guard leaf is a node,
# class content is not, and a leaf is never recursed into. Three readers need it: `flatten.nix`
# renders the walk as a path-keyed registry, `facts.nix` reads the same walk for the node set, the
# node values and the tree edges, and `children.nix` reads a node's children through the same
# classification. Held here so the predicate has ONE definition rather than one copy per reader
# (ADR-0013 forbids exactly that duplication).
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
# ── A SECOND REACH IS AN EDGE, NEVER A SECOND NODE (identity design §2, Q3 and Q5; ADR-0012) ──────
# Each attribute `k` of a node, at `path`, is classified in this order, and the first case wins:
#   1. a guard leaf: a node entry, never descended;
#   2. an ALIAS: a typed aspect (`isTypedAspect`) whose declared path `meta.loc` is not `path`. It
#      resolves to its identity, as `facts.nix` `isCanonical` does: the walked container must hold a
#      node AT `meta.loc` carrying the same `id_hash` and `key` (the stamp is forced first, so a forged
#      `meta.loc` refuses at the type's own check). Then it is an edge entry
#      `{ path; edge = { kind = "alias"; target = meta.loc; }; }`, never descended; otherwise it
#      refuses by name (`aliasRefusal`), never dropped and never a dangling edge. A sub-tree or a
#      hand-built container whose typed nodes sit off their declared paths therefore refuses.
#   3. a BACK EDGE: a nested aspect with an authored named operand `a` (the value as written: the
#      `meta.authored` the type stamps at a tree position, or the value itself where it is raw) whose
#      §2 key `namedSegment a` an ancestor ON THIS PATH shares, and the rung decides that ancestor's
#      operand the same as `a`. An edge entry `{ path; edge = { kind = "back"; target = <ancestor
#      path>; }; }`, never descended. The ancestor list holds the named entries of the current path
#      only (O(depth), never a seen-set over the tree), so siblings and diamonds are untouched;
#   4. otherwise a node entry `{ path; value; }`, descended, pushing `{ path; s; op; }` when it has a
#      §2 key.
# THE RUNG is the one `facts.nix` classes include sightings by (identity design §2): two exact
# constructor outputs by gen-algebra's `conservativeEq` behind the exact-name-set guard (rung 1),
# any other pair by Nix `==` (rung 2), a comparison that throws counting as distinct. It lives here so
# both readers apply one definition; `facts.nix` takes it from the walk it is handed.
#
# Collects entries as a list (O(n) via concatMap); the reader does a single listToAttrs,
# avoiding the O(n²) cost of accumulating with foldl'+//.
# The predicates and the renderer are dependency-free (builtins only). The walk needs the type's
# §2 segment writer and typed-value test and gen-algebra's rung, so `walkWith` takes them, and
# `lib/default.nix` builds it once and hands the result to every reader.
#
# ★ THE NARROWED EXCEPTION, ADR-0025 item 1 (identity design Q7 "a"; Q7 b and c rejected; carrier
# den-hoag-vt1wn, which stays open on it). `collectEntries` still recurses with no depth formal, so
# it aborts UNCATCHABLY (`stack overflow; max-call-depth exceeded`, which `tryEval` does not contain)
# on two residues:
# - Q7: an UNNAMED raw self-referential value injected at a tree position (`mkForce u`,
#   `u = { self = u; }`). The type re-stamps it fresh at every level, so it has no §2 key (no `name`
#   position) and a §1 key (`meta.loc`) that never repeats: no predicate the identity design admits
#   identifies the revisit. Peak RSS of the abort, measured on the module route: 1.56 GB (nix
#   2.36.0), 4.31 GB (Determinate 3.24.3), 1.43 GB (Lix 2.96.0).
# - F-DEEP: a well-founded tree past a context-dependent ceiling (about 3000-3500 levels at top
#   level and default `max-call-depth`, lower under an already-deep caller). The ceiling is real,
#   but no constant sits at it — ADR-0032 forbids a bound that refuses input which has a value in
#   some context and still fails to pre-empt the abort in another. A closure over the §1 key does
#   not terminate on the Q7 shape (its key is fresh per hop), so it would trade the loud abort for an
#   unbounded memory hang; F-DEEP stays here.
# The aliased typed value and the NAMED self-referential value (direct or injected) are closed by
# cases 2 and 3 above and answer finitely.
# H3, a declared hazard of case 3 (identity design §4 rows 1 and 4): the rung's raw `==` may itself
# abort uncatchably on two DISTINCT named values on one path that share a §2 key and whose content
# holds a cycle (a factory whose named output nests another, each carrying an unnamed cyclic
# sub-value). Such a tree answered before case 3 compared anything; pure Nix has no identity test but
# `==`'s pointer shortcut, so no admitted predicate avoids the comparison.
let
  # A guard leaf: a guard record (__guard, guard.nix), included as a leaf entry, never recursed into.
  isGuardLeaf = v: builtins.isAttrs v && (v.__guard or false);
  isNestedAspect = v: builtins.isAttrs v && v ? name && !(isGuardLeaf v);

  inherit (import ./path.nix) render;
  # The refusal renderer, named so the CI asserts its text while catchability is asserted on the
  # real path (a thrown message is not recoverable through `tryEval`).
  aliasRefusal =
    path: loc:
    let
      declared =
        if builtins.isList loc && builtins.all builtins.isString loc then
          "at `${render loc}'"
        else
          "at no path";
    in
    "gen-aspects: the aspect reached at `${render path}' is a typed aspect declared ${declared}, and the container this walk reads holds no node there carrying its identity. A typed value at a second position is an edge to the node it was declared as, so that node must be in the walked tree: walk the container the aspect was declared in (a whole `aspects` root, never a sub-tree or a hand-built set), or declare the aspect at this position.";

  walkWith =
    {
      # The type's §2 segment writer (`types.nix`): `<name>@<line>:<column>:<file>`, or null.
      namedSegment,
      # The type's typed-value test (`types.nix`): a value the aspect type stamped.
      isTypedAspect,
      algebra,
      hashIdentity,
    }:
    let
      exactNames = builtins.attrNames (
        algebra.mkIntensional hashIdentity {
          revision = 0;
          members.x = _: null;
        } "x" null
      );
      isExactCtor =
        v: builtins.isAttrs v && algebra.hasDeclaredSubject v && builtins.attrNames v == exactNames;
      # The rung over two operands `{ val; exact; }`. Rung 2 is sound under failure: a comparison
      # that throws is NOT the same. `tryEval` catches no `abort` and no stack overflow (identity
      # design §4 row 4, H3 above).
      same =
        a: b:
        if a.exact && b.exact then
          algebra.conservativeEq a.val b.val
        else
          let
            eq = builtins.tryEval (a.val == b.val);
          in
          eq.success && eq.value;

      # The authored operand at a position: the stamp on a typed value (null where the type stamped
      # none: a position merged from several definitions is a declaration, not a value), or the value
      # itself where it is raw (a raw tree handed to a door is its own authored value).
      operandOf =
        v:
        if isTypedAspect v then
          (if builtins.isAttrs (v.meta or null) && v.meta ? authored then v.meta.authored else null)
        else
          v;

      # The node at a declared path of the walked container, or null where none is: every segment
      # must be a nested aspect, as the walk itself descends.
      nodeAtLoc =
        container: loc:
        if !(builtins.isList loc && builtins.all builtins.isString loc && loc != [ ]) then
          null
        else
          builtins.foldl' (
            n: seg: if n == null || !(n ? ${seg}) || !(isNestedAspect n.${seg}) then null else n.${seg}
          ) container loc;

      # Case 2: the alias's target, checked by identity, or a named refusal. The stamp is forced
      # first, so a forged `meta.loc` refuses at the type's own check (`locChecked`).
      aliasTarget =
        container: path: v:
        let
          loc = v.meta.loc;
          held = builtins.seq v.id_hash (nodeAtLoc container loc);
        in
        if
          held != null
          && isTypedAspect held
          && (held.meta.loc or null) == loc
          && held.id_hash == v.id_hash
          && held.key == v.key
        then
          loc
        else
          throw (aliasRefusal path loc);

      isAlias =
        path: v: isTypedAspect v && builtins.isAttrs (v.meta or null) && v.meta ? loc && v.meta.loc != path;

      # One nested aspect's classification at `path` under its path's named ancestors:
      # `{ edge = { kind; target; }; }`, or `{ push = [ ] | [ <ancestor record> ]; }` for a node.
      # `container` is the walked root.
      classify =
        container: ancestors: path: v:
        if isAlias path v then
          let
            target = aliasTarget container path v;
          in
          # Decided here, not when a reader reads the target: an alias that does not resolve refuses
          # wherever the walk is read, so no reader answers without it.
          builtins.seq target {
            edge = {
              kind = "alias";
              inherit target;
            };
          }
        else
          let
            a = operandOf v;
            # The §2 key, tested on the `name` position first, so a value with none forces no name.
            s =
              if builtins.isAttrs a && builtins.unsafeGetAttrPos "name" a != null then namedSegment a else null;
            op = {
              val = a;
              exact = isExactCtor a;
            };
            hits = builtins.filter (anc: anc.s == s && same anc.op op) ancestors;
          in
          if s != null && hits != [ ] then
            {
              edge = {
                kind = "back";
                target = (builtins.head hits).path;
              };
            }
          else
            {
              push = if s == null then [ ] else [ { inherit path s op; } ];
            };

      collectEntries =
        container: prefix: ancestors: aspect:
        builtins.concatMap (
          k:
          let
            v = aspect.${k};
            path = prefix ++ [ k ];
          in
          if isGuardLeaf v then
            [
              {
                inherit path;
                value = v;
              }
            ]
          else if !(isNestedAspect v) then
            [ ]
          else
            let
              c = classify container ancestors path v;
            in
            if c ? edge then
              [
                {
                  inherit path;
                  inherit (c) edge;
                }
              ]
            else
              [
                {
                  inherit path;
                  value = v;
                }
              ]
              ++ collectEntries container path (ancestors ++ c.push) v
        ) (builtins.attrNames aspect);
    in
    {
      inherit isExactCtor same classify;
      # `walk aspects` → [ { path = [ seg … ]; value = <the aspect value>; }
      #                  | { path = [ seg … ]; edge = { kind = "alias" | "back"; target = [ seg … ]; }; } … ],
      # parent before children. An edge entry is a position, never a node.
      walk = aspects: collectEntries aspects [ ] [ ] aspects;
    };
in
{
  inherit
    isGuardLeaf
    isNestedAspect
    aliasRefusal
    walkWith
    ;
}
