# A FUNCTION WRITTEN AT A CLASS KEY IS NO PART OF THE INCLUDE LIST. The door (gen-rules) lowers it into `includes`, marked with the
# class key it was written at (`writtenAtClassKey`), so that it is applied as an included part is. What definitions say of
# their lists ranks the lists alone: such an element neither loses with the list it was put in, nor makes a list of a
# definition that wrote none (`writtenAlone`, which the door says of it). It ranks at its class key: it yields to a
# definition that forces that key. `__lifted` marks one that its instance has answered in place, with the key; no
# reader of an entry sees it.
{
  prelude,
  merge,
}:
let
  # the class key that an element was written at, or null
  classOf = e: if builtins.isAttrs e then e.writtenAtClassKey or e.__lifted or null else null;
  isLifted = e: classOf e != null;
  # An element as readers of an entry see it, without the mark that its instance gave it.
  unmarked =
    e:
    if builtins.isAttrs e && e ? __lifted then
      removeAttrs e [
        "__lifted"
        "writtenAlone"
      ]
    else
      e;
  strongerOf = acc: p: if acc == null || p != null && p < acc then p else acc;
  least = builtins.foldl' strongerOf null;
  typeOf = v: if builtins.isAttrs v then v._type or null else null;
  # The priority at which a value defines its key, null where it does not.
  priorityOf =
    v:
    if !(builtins.isAttrs v && v ? _type) then
      100
    else if v._type == "if" then
      if v.condition then priorityOf v.content else null
    else if v._type == "merge" then
      least (map priorityOf v.contents)
    else if v._type == "override" then
      v.priority
    else
      100;
  isForced = p: p != null && p < 100;
  # The lifted elements of a value of `includes`, under its conditions.
  liftedIn =
    v:
    if builtins.isList v then
      builtins.filter isLifted v
    else if builtins.isAttrs v && v ? _type then
      liftedUnder v._type v
    else
      [ ];
  liftedUnder =
    t: v:
    if t == "merge" then
      builtins.concatMap liftedIn v.contents
    else if t == "if" then
      if v.condition then liftedIn v.content else [ ]
    else if t == "override" || t == "order" then
      liftedIn v.content
    else
      [ ];
  # The priority at which a definition writes a list, null where it writes none.
  rankOf =
    v:
    if builtins.isList v then
      if v != [ ] && builtins.all (e: isLifted e && e.writtenAlone or false) v then null else 100
    else if !(builtins.isAttrs v && v ? _type) then
      100
    else if v._type == "if" then
      if v.condition then rankOf v.content else null
    else if v._type == "merge" then
      if !(v ? __lift) then
        least (map rankOf v.contents)
      else if v.__authored then
        rankOf (builtins.head v.contents)
      else
        null
    else if v._type == "override" then
      if rankOf v.content == null then null else v.priority
    else
      100;
  # A value of `includes` without the elements that `drops` names; what is dropped leaves an empty element, so that the
  # others keep their places.
  without =
    drops: v:
    let
      t = typeOf v;
    in
    if builtins.isList v then
      map (e: if drops e then { } else e) v
    else if t == "merge" then
      v // { contents = map (without drops) v.contents; }
    else if t == "if" || t == "override" || t == "order" then
      v // { content = without drops v.content; }
    else
      v;
  # The definitions of one `includes`: lifted elements stand where the strongest list does, and those whose class key is
  # forced (`forced`) are gone.
  ranked =
    forced: ds:
    let
      ranks = map (d: rankOf d.value) ds;
      first = least ranks;
      at = xs: if first == null then xs else merge.mkOverride first xs;
      drops = e: isLifted e && forced (classOf e);
    in
    prelude.imap0 (
      i: d:
      let
        lifted = liftedIn d.value;
      in
      if lifted == [ ] then
        d
      else if builtins.elemAt ranks i != first then
        d // { value = at (without drops lifted); }
      else if typeOf d.value == "merge" && d.value ? __lift then
        d
        // {
          value = merge.mkMerge [
            (builtins.head d.value.contents)
            (at (without drops lifted))
          ];
        }
      else if builtins.any drops lifted then
        d // { value = without drops d.value; }
      else
        d
    ) ds;
in
rec {
  inherit
    classOf
    isForced
    liftedIn
    unmarked
    strongerOf
    ;
  # The priority at which a definition that fired to `value` defines the key `k`, null where it does not.
  rankIn =
    k:
    { value, ... }:
    if !(builtins.isAttrs value && value ? ${k}) then
      null
    else if k == "includes" then
      rankOf value.${k}
    else
      priorityOf value.${k};
  # Whether what a definition fired to (`r.value`) holds such an element in its list. Asked of every definition that
  # competes, so each step takes what it reads from its argument and makes nothing.
  holdsLifted =
    { r, ... }:
    (
      { value, ... }:
      value ? includes
      &&
        (
          { includes, ... }:
          if builtins.isList includes then builtins.any isLifted includes else liftedIn includes != [ ]
        )
          value
    )
      r;
  # The merged list with its marks. `defs`: the whole definitions, for what they say of the class keys.
  marked =
    defs: at: type: ds:
    merge.mergeDefs at type (
      ranked (
        k: isForced (least (map (d: if d.value ? ${k} then priorityOf d.value.${k} else null) defs))
      ) ds
    );
  # What a definition says of its list alone, for a fold that other definitions join (lib/module-fold.nix): null where it
  # says nothing of one.
  listAlone =
    let
      authored =
        v:
        if builtins.isList v then
          builtins.filter (e: !(isLifted e)) v
        else if typeOf v == "merge" && v ? __lift then
          if v.__authored then authored (builtins.head v.contents) else merge.mkMerge [ ]
        else if typeOf v == "merge" then
          # beside what was written, a list of such functions alone is the door's
          v
          // {
            contents = map (
              c:
              if builtins.isList c && c != [ ] && builtins.all isLifted c then merge.mkMerge [ ] else authored c
            ) v.contents;
          }
        else if typeOf v == "if" || typeOf v == "override" || typeOf v == "order" then
          v // { content = authored v.content; }
        else
          v;
    in
    v: if rankOf v == null then null else authored v;
  # A definition of a plain aspect whose list keeps such a function whatever another definition's list outranks: the form that
  # the loader writes where it is told that the type keeps it (gen-rules `retainsLifts`, gen-merge `liftedMerge`).
  keeping =
    v:
    if builtins.isAttrs v && v ? _type then
      if v._type == "merge" then
        v // { contents = map keeping v.contents; }
      else if v._type == "if" || v._type == "override" || v._type == "order" then
        v // { content = keeping v.content; }
      else
        v
    else if builtins.isAttrs v && v ? includes then
      v
      // {
        includes =
          let
            functions = liftedIn v.includes;
            list = listAlone v.includes;
          in
          if functions == [ ] || v.includes ? __lift then
            v.includes
          else
            merge.liftedMerge (list != null) (if list == null then [ ] else list) functions;
      }
    else
      v;
  # The list as it is served. Where nothing is lifted it is the plain merge.
  listOf =
    defs: at: type: ds:
    # a list is read where it is: this is asked of every list
    if
      builtins.all (
        { value, ... }:
        if builtins.isList value then !(builtins.any isLifted value) else liftedIn value == [ ]
      ) ds
    then
      merge.mergeDefs at type ds
    else
      map unmarked (marked defs at type ds);
}
