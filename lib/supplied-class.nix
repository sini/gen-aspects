# WHAT AN EDITED COPY LOSES AT A CLASS KEY. The door (gen-rules) moves a function written at a class key into the include
# list, marked `writtenAtClassKey`. So an aspect changed with `//` can part the two: a class written anew leaves the old
# function standing in the list, and a list written anew leaves it out. Neither is what the copy says.
#
# `suppliedClass registered given key value`: null where class `key` of `given`, a copy of `registered`, is whole, else what
# the edit did. `value` is that class as the caller asked for it. A class that the edit kept carries the file labels the type
# gave the registered one. Of the registered aspect nothing is read unless the two already look parted, so what the edit
# replaced stays unread; and a copy without such a function builds nothing here.
let
  # Lists are bound by formals, which builds nothing for a copy that holds no such function.
  standsIn =
    key:
    {
      includes ? [ ],
      ...
    }:
    includes != [ ]
    && builtins.any (
      e: builtins.isAttrs e && e ? writtenAtClassKey && e.writtenAtClassKey == key
    ) includes;
  # A property wrapper is not entered: what it holds may not be delivered.
  entered = v: builtins.isAttrs v && !(v ? _type);
  # the definition that the door leaves where a function stood
  hollow = v: entered v && (v == { } || hollowIn v);
  hollowIn =
    {
      imports ? null,
      ...
    }:
    builtins.isList imports && builtins.any hollow imports;
  labelsOf =
    v:
    if !(entered v) then
      [ ]
    else
      (if v ? _file then [ v._file ] else [ ])
      ++ (if builtins.isList (v.imports or null) then builtins.concatMap labelsOf v.imports else [ ]);
  kept =
    was: value:
    let
      labels = labelsOf was;
    in
    if value == null then
      was == null
    else
      was != null && (labels == [ ] || builtins.any (l: builtins.elem l labels) (labelsOf value));
  # Whether the element `e` of a copy's list is as the type made `was`, which was written at its site: the same keys, each
  # class kept, and the same list of the same elements. `classes`: the keys that hold a class.
  whole =
    classes: was: e:
    builtins.attrNames was == builtins.attrNames e
    && builtins.all (k: !(e ? ${k}) || kept was.${k} e.${k}) classes
    && (
      let
        a = was.includes or [ ];
        b = e.includes or [ ];
      in
      builtins.length a == builtins.length b
      && builtins.all (
        i:
        let
          x = builtins.elemAt a i;
          y = builtins.elemAt b i;
        in
        placeOf x == placeOf y
        && (!(builtins.isAttrs x && x ? meta.sighting || x ? key) || whole classes x y)
      ) (builtins.genList (i: i) (builtins.length a))
    );
  # what tells two elements of a list apart without a comparison of what they hold
  placeOf =
    e: if builtins.isAttrs e then e.meta.sighting.site or (e.key or (e.__mint or null)) else e;
in
{
  inherit whole;
  suppliedClass =
    registered: given: key: value:
    if standsIn key given then
      if kept (registered.${key} or null) value then
        null
      else
        "replaces class '${key}', and the function written there still stands in its includes list"
    else if hollow value && standsIn key registered && kept (registered.${key} or null) value then
      "replaces its includes list, where the function written at class '${key}' stands"
    else
      null;
}
