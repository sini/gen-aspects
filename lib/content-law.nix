# The guard carrier's content law, read by the firing (lib/guard.nix) and by the judgement of a carrier's plain
# definitions (lib/types.nix `judgePlain`): one law, so the two cannot disagree on which definition wins.
{
  prelude,
  merge,
  classContentType,
  orEmpty,
}:
let
  # A guard carrier's content law over its survivors: the position's DECLARED law (ADR-0039, T4 the
  # reference; Artemis 01MAGVJFBS), read from first-order facts the carrier holds (`meta.classKeys`,
  # `meta.declared`; lib/types.nix `mkGuardCarrier`). Over plain-attrset survivors, per key:
  # - a class key folds by the class's declared type (`classContentType`), so its survivors stay
  #   separate module definitions, each with its own `_file`, as T4's do;
  # - `includes` folds by `listOf raw`, which concatenates; elements are carried as written;
  # - any other declared key (a channel, a facet, `meta`, ...) folds by `anything`, unchanged: its
  #   payload is not an aspect position, whatever key names it holds;
  # - an undeclared key is a nested aspect position (the freeform slot) and folds by this same law.
  # Survivors that are not all plain attrsets (a scalar or list body, a construction carrying
  # `__mint`, a mix) take `anything` whole.
  # Order matches T4 at DEPTH-0 class keys only. Known gaps, unmoved from main: class keys at a
  # nested position, `includes` across fragments, typed channel/facet lists and `mkBefore`/`mkAfter`
  # on a typed fragment's `includes` reach their fold in an order T4 does not use.
  includesType = merge.types.listOf merge.types.raw;
  # `leaf` merges survivors that are not all plain attrsets.
  contentLawWith =
    leaf: classKeys: declared:
    let
      law =
        loc: defs:
        if
          builtins.all (d: builtins.isAttrs d.value) defs
          && !((builtins.head defs).value ? __mint && builtins.all (d: d.value ? __mint) defs)
        then
          builtins.listToAttrs (
            map (
              k:
              let
                at = loc ++ [ k ];
                ds = builtins.concatMap (
                  d: if d.value ? ${k} then [ (d // { value = d.value.${k}; }) ] else [ ]
                ) defs;
              in
              {
                name = k;
                value =
                  if builtins.elem k classKeys then
                    merge.mergeDefs at classContentType (prelude.reverseList ds)
                  else if k == "includes" then
                    merge.mergeDefs at includesType ds
                  else if builtins.elem k declared then
                    merge.mergeDefs at merge.types.anything ds
                  else
                    merge.mergeDefs at self (orEmpty k ds);
              }
            ) (prelude.unique (builtins.concatMap (d: builtins.attrNames d.value) defs))
          )
        else
          leaf loc defs;
      # A nested aspect position reads each winner as module config, as T4's submodule does. gen-merge's
      # override strip keeps a winner's `content` undischarged (as nixpkgs' `dischargeProperties`
      # does), so a winner can still be an `mkIf`, an `mkMerge` or an inner `mkOverride`. Each is pushed
      # down onto the winner's keys (gen-merge `pushDownProperties`, restated from the published
      # `mkIf` and `mkOverride`), and each key's own fold then decides its condition and its rank. Below
      # such a property, a marker with no keys to take it (`mkBefore`, `mkDefinition`, ...) and a value
      # that is not an attribute set are refused by name, as the same definitions with no guard are.
      pushDown =
        loc: v:
        let
          at = prelude.concatStringsSep "." loc;
          under =
            w:
            if !(builtins.isAttrs w) then
              throw "gen-aspects.guard: guard carrier at `${at}`: mkIf, mkMerge or mkOverride wraps a value of type `${builtins.typeOf w}` at this nested aspect position. A property there is pushed onto the position's keys, so it wraps an attribute set, and the same definitions with no guard are refused too. Write the value without the property, or define the keys it wraps."
            else if !(w ? _type) then
              [ w ]
            else if w._type == "merge" then
              builtins.concatMap under w.contents
            else if w._type == "if" then
              map (builtins.mapAttrs (_: merge.mkIf w.condition)) (under w.content)
            else if w._type == "override" then
              map (builtins.mapAttrs (_: merge.mkOverride w.priority)) (under w.content)
            else
              throw "gen-aspects.guard: guard carrier at `${at}`: a `${w._type}` marker sits under mkIf, mkMerge or mkOverride at this nested aspect position. The property is pushed onto the position's keys, as a submodule reads it, and a `${w._type}` marker has no keys to take it, so the same definitions with no guard are refused too. Write the marker at the key it applies to (`${at}.<key>`), or remove the property around it.";
        in
        if
          builtins.isAttrs v && v ? _type && (v._type == "if" || v._type == "merge" || v._type == "override")
        then
          under v
        else
          [ v ];
      self = merge.types.defineType {
        name = "aspectGuardContent";
        mergeDefs =
          loc: defs:
          let
            ds = builtins.concatMap (
              d:
              if builtins.isAttrs d.value && d.value ? _type then
                map (v: d // { value = v; }) (pushDown loc d.value)
              else
                [ d ]
            ) defs;
          in
          if ds == [ ] then { } else law loc ds;
      };
    in
    law;
  contentLaw = contentLawWith merge.types.anything.merge;
  # A carrier's plain definitions merged by the same law with no guard among them, to be judged, never served
  # (lib/types.nix `judgePlain`): values that are no attribute set merge as the aspect type merges them there
  # (`mergeDefaultOption`), so two it accepts are not refused here.
  plainLaw = contentLawWith (
    loc: defs:
    if builtins.any (d: builtins.isAttrs d.value) defs then
      merge.types.anything.merge loc defs
    else
      merge.mergeDefaultOption loc defs
  );
in
{
  inherit contentLaw plainLaw;
}
