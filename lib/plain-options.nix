# THE OPTIONS OF AN ASPECT THAT HOLD NO ASPECT, by their declared type: a string, a number, a boolean or a path, or such
# a type under `nullOr`. The graph is found without opening one (lib/walk.nix). The type is known by its name and by
# refusing both a set and a guard, so a type of another author that borrows a name and holds sets is no such type. Of a
# type this does not know nothing is supposed: its option is opened as an undeclared key is.
let
  names = {
    string = null;
    str = null;
    separatedString = null;
    int = null;
    float = null;
    bool = null;
    path = null;
  };
  isPlain =
    type:
    if (type.name or null) == "nullOr" then
      type ? nestedTypes.elemType && isPlain type.nestedTypes.elemType
    else
      type ? name
      && names ? ${type.name}
      && type ? check
      && !(type.check { name = "aspect"; })
      && !(type.check { __guard = true; });
in
{
  # The names in `options` (each with every declaration of it) that are plain in all of them. One whose type does not open
  # is not known to be.
  plainIn =
    options:
    builtins.filter (
      k:
      let
        r = builtins.tryEval (builtins.all (o: o ? type && isPlain o.type) options.${k});
      in
      r.success && r.value
    ) (builtins.attrNames options);
}
