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
  # The modules a definition stands for, no property at the top of any: the definition itself, then what the
  # module functions in it imported.
  modulesIn =
    loc: file: v:
    let
      inner = modulesIn loc file;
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
    if isReturned v then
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
    # nothing is read under a condition that fails: neither the content's keys nor a function in it
    else if v._type == "if" && !v.condition then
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
in
{
  inherit returnedModules isReturned;
  # THE DEFINITIONS OF ONE ASPECT POSITION, AS THE MODULE SYSTEM READS THEM: every definition its modules, shallow
  # ones first (so an import stands after every definition of the position, at every level), a module two
  # definitions import under one key once, a disabled one not at all.
  standing =
    loc: defs:
    let
      all = builtins.concatMap (
        d:
        map (m: {
          inherit m;
          def = d // {
            value = m.body;
            file = if m.file != null then m.file else d.file;
            inherit (m) returned;
          };
        }) (modulesIn loc (d.file or null) d.value)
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
}
