# THE OPTIONS OF AN ASPECT THAT HOLD NO ASPECT, by their declared type: a text, a number, a boolean, a path, an
# enumeration, a package or a list, and what `nullOr` and `either` make of such types. (An aspect in a list stands at no
# key.) The graph is found without opening one (lib/walk.nix). The type is known by its name and by refusing both a set
# and a guard, so a type of another author that borrows a name and holds sets is no such type. Of a type this does not
# know nothing is supposed: its option is opened as an undeclared key is.
let
  names = {
    string = null;
    str = null;
    nonEmptyStr = null;
    singleLineStr = null;
    strMatching = null;
    separatedString = null;
    enum = null;
    int = null;
    float = null;
    number = null;
    bool = null;
    path = null;
    package = null;
    listOf = null;
  };
  isPlain =
    type:
    let
      # The constructor's name. A type may be named otherwise, as an enumeration is by its author, and then its functor
      # says it.
      name = if names ? ${type.name or ""} then type.name else type.functor.name or "";
    in
    type ? check
    && !(type.check { name = "aspect"; })
    && !(type.check { __guard = true; })
    && (
      names ? ${name}
      || name == "nullOr" && type ? nestedTypes.elemType && isPlain type.nestedTypes.elemType
      ||
        name == "either"
        && type ? nestedTypes.left
        && type ? nestedTypes.right
        && isPlain type.nestedTypes.left
        && isPlain type.nestedTypes.right
    );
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
