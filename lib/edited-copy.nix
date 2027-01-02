# The fields that an edit put on `v`, an aspect with a guard that is carried by its value, `config.aspects.a // { … }`: a
# list of names, `[ ]` for a copy as it was. Such a record holds its definitions in `fragments`, and a field put on it is none of them.
# Names alone: no field is read but `name`.
v:
let
  own = {
    fragments = null;
    name = null;
    meta = null;
    __guard = null;
    __judged = null;
    __judgeOnFire = null;
    __edited = null;
  };
  ofMeta = {
    loc = null;
    file = null;
    files = null;
    classKeys = null;
    keyLaws = null;
    vocab = null;
    moduleFunctions = null;
    returned = null;
    origin = null;
  };
  put = set: known: builtins.attrNames (removeAttrs set (builtins.attrNames known));
  loc = v.meta.loc or [ ];
in
put v own
++ (if loc == [ ] || put v.meta ofMeta != [ ] then [ "meta" ] else [ ])
++ (
  if loc != [ ] && v ? name && v.name != builtins.elemAt loc (builtins.length loc - 1) then
    [ "name" ]
  else
    [ ]
)
