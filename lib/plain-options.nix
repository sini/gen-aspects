# THE OPTIONS OF AN ASPECT THAT HOLD NO ASPECT, by their declared type: a string, a number, a boolean, a path or an
# `enum` of such values, a list, and `nullOr`, `either`, `uniq` or `coercedTo` over such types. The graph is found without
# opening one (lib/walk.nix). A type is known by the constructor it was made with, `functor.name`, which a refinement of it
# keeps (`types.port` is an `int`). Its `check` is never asked: an author's may be written for strings alone, and end the
# evaluation at a set. So a type that keeps the constructor of a text and takes a set is taken for a text. Of a type this
# does not know nothing is supposed: its option is opened as an undeclared key is.
let
  scalars = {
    str = null;
    nonEmptyStr = null;
    singleLineStr = null;
    strMatching = null;
    separatedString = null;
    int = null;
    float = null;
    bool = null;
    boolByOr = null;
    null = null;
    path = null;
  };
  isScalar = v: !(builtins.isAttrs v || builtins.isList v || builtins.isFunction v);
  # Total over any record: what is missing in one is not known to be plain, and a missing attribute can't be caught.
  isPlain =
    type:
    let
      made = type.functor.name or null;
      held = type.functor.payload.elemType or null;
      values = type.functor.payload.values or null;
    in
    builtins.isString made
    && (
      scalars ? ${made}
      # a list is no aspect, whatever it holds
      || made == "listOf"
      || made == "enum" && builtins.isList values && builtins.all isScalar values
      || (made == "nullOr" || made == "unique") && isPlain held
      || made == "either" && builtins.isList held && builtins.all isPlain held
      || made == "coercedTo" && isPlain (type.nestedTypes.finalType or null)
    );
  # An `apply` may make an aspect of a text.
  isPlainDeclaration = o: o ? type && !(o ? apply) && isPlain o.type;
in
{
  # The names in `options` (each with every declaration of it) that are plain in all of them. One whose type does not open
  # is not known to be.
  plainIn =
    options:
    builtins.filter (
      k:
      let
        r = builtins.tryEval (builtins.all isPlainDeclaration options.${k});
      in
      r.success && r.value
    ) (builtins.attrNames options);
}
