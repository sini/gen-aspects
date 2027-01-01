# The guard carrier's content law, read by the firing (lib/guard.nix) and by the judgement of a carrier's plain
# definitions (lib/types.nix `judgePlain`): one law, so the two cannot disagree on which definition wins.
{
  prelude,
  merge,
  classContentType,
  kindOf,
  orEmpty,
  mintAspectId,
  # merges survivors that are not all plain attrsets: `anything` where they are served
  leaf,
}:
let
  classFunctions = import ./class-functions.nix { inherit prelude merge; };
  # Property discharge precedes the consumer's read of a definition's file.
  asDefinition =
    file: v:
    if (v._type or null) == "if" then
      merge.mkIf v.condition (asDefinition file v.content)
    else if (v._type or null) == "merge" then
      merge.mkMerge (map (asDefinition file) v.contents)
    else if (v._type or null) == "definition" then
      v
    else
      merge.mkDefinition {
        inherit file;
        value = v;
      };
  includesType = merge.types.listOf merge.types.raw;
  contentLaw =
    meta:
    let
      # Nested freeform positions reverse module order at each level. `flip` is "own" at the aspect itself, whose list is the
      # one that is delivered; a list below a nested key is opened by nobody.
      lawAt =
        flip: loc: defs:
        if
          builtins.length defs == 1
          && (
            let
              v = (builtins.head defs).value;
            in
            builtins.isAttrs v && (v ? id_hash && v ? key || (v.__guard or false) == true) && v ? meta.loc
          )
        then
          (builtins.head defs).value
        else if
          builtins.all (d: builtins.isAttrs d.value) defs
          && !((builtins.head defs).value ? __mint && builtins.all (d: d.value ? __mint) defs)
        then
          builtins.listToAttrs (
            map (
              k:
              let
                at = loc ++ [ k ];
                kd = kindOf meta k;
                ds = builtins.concatMap (
                  d: if d.value ? ${k} then [ (d // { value = d.value.${k}; }) ] else [ ]
                ) defs;
              in
              {
                name = k;
                value =
                  if
                    (kd == "written" || k == "meta")
                    && builtins.length ds == 1
                    && builtins.any (d: d.value ? ${k} && d.value ? key && d.value ? id_hash) defs
                  then
                    (builtins.head ds).value
                  else if kd == "class" then
                    merge.mergeDefs at classContentType ds
                  else if kd == "includes" then
                    (if flip == "own" then classFunctions.listOf defs else merge.mergeDefs) at includesType (
                      if flip != false then prelude.reverseList ds else ds
                    )
                  else if kd == "cut" then
                    merge.mergeDefs at includesType ds
                  else if kd == "typed" then
                    merge.mkMerge (map (d: asDefinition d.file d.value) ds)
                  else if kd == "raw" then
                    merge.mergeDefs at merge.types.raw ds
                  else if kd == "str" then
                    merge.mergeDefs at merge.types.str ds
                  else if kd == "written" then
                    let
                      stamped =
                        if k == "key" then
                          (import ./path.nix).render loc
                        else
                          mintAspectId (meta.origin or [ ]) { meta.loc = loc; };
                      isStamped = d: d.value == stamped;
                    in
                    # a definition under a property is judged after discharge, with the stamped value
                    # standing as the option's default stands on an unguarded aspect
                    if builtins.all isStamped ds then
                      stamped
                    else
                      merge.mergeDefs at
                        (merge.types.defineType {
                          name = "aspectWritten";
                          mergeDefs =
                            _: winners:
                            if builtins.all isStamped winners then
                              stamped
                            else
                              throw "gen-aspects: the option `${merge.showOption at}' is written by the aspect type; remove the definition.";
                        })
                        (
                          ds
                          ++ [
                            {
                              file = "<gen-aspects>";
                              value = merge.mkOptionDefault stamped;
                            }
                          ]
                        )
                  else if kd == "module" then
                    {
                      imports = map (d: {
                        _file = d.file;
                        config.${k} = d.value;
                      }) (prelude.reverseList ds);
                    }
                  else
                    merge.mergeDefs at (if flip != false then selfF else selfT) (orEmpty k (prelude.reverseList ds));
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
      selfT = nested true;
      selfF = nested false;
      nested =
        flip:
        merge.types.defineType {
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
            if ds == [ ] then { } else lawAt flip loc ds;
        };
    in
    lawAt "own";
in
contentLaw
