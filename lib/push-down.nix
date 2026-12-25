# A value of attrsets under properties, read as the attrset the module system reads: each property handed down
# to the keys. A submodule's own evaluation does this to its definitions; whatever reads an aspect definition
# WITHOUT evaluating it (a guard carrier's fragments and their content law) must do the same, or it meets the
# property record and takes `_type` and `contents` for the aspect's keys.
{ prelude, merge }:
let
  isProperty =
    v:
    builtins.isAttrs v
    && builtins.elem (v._type or null) [
      "if"
      "override"
      "order"
      "merge"
    ];
  isGuard = v: builtins.isAttrs v && !(v ? _type) && v ? __guard && v.__guard == true;
  returnedTag = "gen-aspects:returned";
  isReturned = v: builtins.isAttrs v && (v._type or null) == returnedTag;
  # the modules a module function stands for: `{ depth; id; via; disables; file; body; }`
  returnedModules = modules: {
    _type = returnedTag;
    inherit modules;
  };
  plain = body: {
    depth = 0;
    id = null;
    via = [ ];
    disables = [ ];
    file = null;
    returned = [ ];
    inherit body;
  };
  # several attrsets as one, each key holding every definition, in order
  united =
    bs:
    if builtins.length bs == 1 then
      builtins.head bs
    else
      builtins.zipAttrsWith (
        _: vs: if builtins.length vs == 1 then builtins.head vs else merge.mkMerge vs
      ) bs;
  # Whether a guard, or what a module function returned, stands somewhere under the properties of a value.
  holdsWhole =
    v:
    isGuard v
    || isReturned v
    || isProperty v && (if isMerge v then builtins.any holdsWhole v.contents else holdsWhole v.content);
  # The modules a definition stands for, no property at the top of any: the definition itself, then what the
  # module functions in it imported.
  # `pushed`: `v` stands under a priority or an order, or is what one of them left at a nested key. The module system reads
  # it as a module there, and hands a condition down to the keys without asking it. A condition over a guard, or over a
  # module function's result, is asked anywhere: neither has keys to hand it to.
  # `below`: `v` stands under a property left at a nested key. An order or a definition there has no keys to take the
  # property, and a value that is no attribute set has none either: refused by name, as without a guard.
  modulesIn =
    {
      pushed,
      nested,
      below ? false,
    }@how:
    loc: file: v:
    let
      inner = modulesIn (
        how
        // {
          pushed = pushed || v._type or null == "override" || v._type or null == "order";
          below = nested && isProperty v;
        }
      ) loc file;
      position = prelude.concatStringsSep "." loc;
      # A priority over a condition or a merge is read as a module: what is left under it must be definitions. Said in
      # the words the module system says it in where no guard stands above.
      definitions =
        body:
        if builtins.isAttrs body then
          body
        else
          throw "gen-merge: module `${
            if file == null then "<unknown-file>" else toString file
          }' defines the option group `${merge.showOption loc}' as a value of type `${builtins.typeOf body}', not an attribute set of definitions; a property there (mkIf, mkMerge, mkOverride) wraps an attribute set, and a plain value defines only a declared option";
    in
    if below && !(builtins.isAttrs v) then
      throw "gen-aspects.guard: guard carrier at `${position}`: mkIf, mkMerge or mkOverride wraps a value of type `${builtins.typeOf v}` at this nested aspect position. A property there is pushed onto the position's keys, so it wraps an attribute set, and the same definitions with no guard are refused too. Write the value without the property, or define the keys it wraps."
    else if
      below
      && v ? _type
      && !(isReturned v)
      && !(builtins.elem v._type [
        "if"
        "merge"
        "override"
      ])
      && !(holdsWhole v)
    then
      throw "gen-aspects.guard: guard carrier at `${position}`: a `${v._type}` marker sits under mkIf, mkMerge or mkOverride at this nested aspect position. The property is pushed onto the position's keys, as a submodule reads it, and a `${v._type}` marker has no keys to take it, so the same definitions with no guard are refused too. Write the marker at the key it applies to (`${position}.<key>`), or remove the property around it."
    else if isReturned v then
      builtins.concatMap (
        m:
        let
          ns = inner m.body;
        in
        [
          (
            m
            // {
              body = (builtins.head ns).body;
              returned = [ m.body ];
            }
          )
        ]
        ++ map (n: n // { depth = m.depth + n.depth; }) (builtins.tail ns)
      ) v.modules
    else if !(isProperty v) then
      [ (plain v) ]
    else if v._type == "merge" then
      (
        let
          ms = builtins.concatMap inner v.contents;
          here = builtins.filter (m: m.depth == 0) ms;
        in
        # a guard is one definition whole: its record is never joined with a sibling's keys
        if builtins.any (m: isGuard m.body) here then
          ms
        else
          [
            (
              plain (united (map (m: definitions m.body) here))
              // {
                returned = builtins.concatMap (m: m.returned) here;
                disables = builtins.concatMap (m: m.disables) here;
              }
            )
          ]
          ++ builtins.filter (m: m.depth != 0) ms
      )
    # nothing is read under a condition that is asked and fails: neither the content's keys nor a function in it
    else if v._type == "if" && !(pushed && !(holdsWhole v.content)) && !v.condition then
      [ (plain { }) ]
    else
      map (
        m:
        m
        // {
          # a condition that holds leaves a guard as it is
          body =
            if v._type == "if" && isGuard m.body then
              m.body
            else if isGuard m.body then
              throw "gen-aspects: aspect `${merge.showOption loc}`: a guard, or a function of the context, stands under ${
                if v._type == "order" then
                  "an order (`mkBefore`, `mkAfter`, `mkOrder`)"
                else
                  "a priority (`mkForce`, `mkDefault`, `mkOverride`)"
              } inside another property. The property would be handed down to the guard's own keys and a definition beside it lost. Write it as the outermost property of a definition of its own, or inside the guard's body."
            else
              prelude.mapAttrs (_: y: v // { content = y; }) (definitions m.body);
        }
      ) (inner v.content);
  # THE DEFINITIONS OF ONE ASPECT POSITION, AS THE MODULE SYSTEM READS THEM: every definition its modules, shallow
  # ones first (so an import stands after every definition of the position, at every level; `depth` is a definition's own,
  # an aspect module's for one, and a module function's result is imported at depth 1), a module two
  # definitions import under one key once, a disabled one not at all.
  standing = standingAs {
    pushed = false;
    nested = false;
  };
  # the same at a nested key: gen-merge's spine has resolved its conditions and merges and taken the priority off
  standingNested = standingAs {
    pushed = true;
    nested = true;
  };
  # the same for what stands under a priority or an order already taken off
  standingUnder = standingAs {
    pushed = true;
    nested = false;
  };
  standingAs =
    how: loc: defs:
    let
      all = builtins.concatMap (
        d:
        map (m: {
          inherit m;
          def = d // {
            value = m.body;
            file = if m.file != null then m.file else d.file;
            inherit (m) returned;
            # told to whoever keeps this one definition; what stands in it starts anew
            depth = 0;
            stood = m.depth;
          };
        }) (map (m: m // { depth = m.depth + d.depth or 0; }) (modulesIn how loc (d.file or null) d.value))
      ) defs;
      disabled = builtins.concatMap (x: x.m.disables) all;
      enabled =
        if disabled == [ ] then
          all
        else
          builtins.filter (x: !(builtins.any (k: builtins.elem k disabled) x.m.via)) all;
      sorted =
        if builtins.all (x: x.m.depth == 0) enabled then
          enabled
        else
          builtins.sort (a: b: a.m.depth < b.m.depth) enabled;
      # a key read twice stands where it is read first
    in
    map (x: x.def) (
      if builtins.all (x: x.m.id == null) sorted then
        sorted
      else
        builtins.genericClosure {
          startSet = prelude.imap0 (
            i: x:
            x
            // {
              key = if x.m.id == null then "definition ${toString i}" else x.m.id;
            }
          ) sorted;
          operator = _: [ ];
        }
    );
  isMerge = v: builtins.isAttrs v && (v._type or null) == "merge";
in
{
  inherit returnedModules isReturned;
  # A FINISHED GUARD TAKEN BY VALUE is one definition of the aspect that takes it, as its value is in nixpkgs. Its fragments
  # are spliced into that aspect's guard, which keeps per definition how they stood (`meta.layout`): of a definition that is
  # one fragment its depth, else the `depth` of the definition, how many fragments it brought and how those stood. That is
  # the finished guard's own record, shared, so a chain of such guards copies nothing.
  # One that is only another aspect (`meta.importsLower`, lib/types.nix `passedAgain`) was taken over once more there: a block of
  # its own each time.
  layoutOf =
    depth: v:
    let
      again =
        n: e:
        if n == 0 then
          e
        else
          again (n - 1) {
            inherit (e) size;
            layout = [ (e // { depth = 0; }) ];
            depths = null;
          };
    in
    again (v.meta.importsLower or 0) {
      size = if v ? fragments then builtins.length v.fragments else 1;
      layout = v.meta.layout or null;
      depths = v.meta.depths or null;
    }
    // {
      inherit depth;
    };
  # Whether a value is a guard an aspect's merge has finished: several definitions (`fragments`), or one, which the aspect
  # type gave the keys it declares (lib/types.nix `dispatch`).
  isFinishedGuard =
    v:
    builtins.isAttrs v && (v.__guard or false) == true && (v ? fragments || (v.meta or { }) ? declared);
  # The definitions of the guard `g`, `at i depth` those of its fragment `i`, which stood at `depth`; what a finished
  # guard brought is one `block`.
  laidOut =
    g: at:
    let
      each =
        from: size: depths:
        builtins.concatLists (
          builtins.genList (i: at (from + i) (if depths == null then 0 else builtins.elemAt depths i)) size
        );
      laid =
        from: layout:
        (builtins.foldl'
          (
            acc: e:
            if builtins.isInt e then
              {
                from = acc.from + 1;
                out = acc.out ++ at acc.from e;
              }
            else
              {
                from = acc.from + e.size;
                out = acc.out ++ [
                  {
                    inherit (e) depth;
                    block = if e.layout == null then each acc.from e.size e.depths else laid acc.from e.layout;
                  }
                ];
              }
          )
          {
            inherit from;
            out = [ ];
          }
          layout
        ).out;
    in
    if g.meta ? layout then
      laid 0 g.meta.layout
    else
      each 0 (builtins.length g.fragments) (g.meta.depths or null);
  # Such definitions, each block replaced by what `finished` makes of its own, at its depth and place.
  unblocked =
    finished:
    let
      go = builtins.concatMap (
        d: if d ? block then map (e: e // { inherit (d) depth; }) (finished (go d.block)) else [ d ]
      );
    in
    defs: if builtins.any (d: d ? block) defs then go defs else defs;
  inherit standing standingNested standingUnder;
  # several values of one key as one that keeps their order
  joined =
    vs:
    let
      all = builtins.concatMap (v: if isMerge v then v.contents else [ v ]) vs;
    in
    if builtins.length all == 1 then builtins.head all else merge.mkMerge all;
}
