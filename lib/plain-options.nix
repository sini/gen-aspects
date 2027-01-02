# THE OPTIONS OF AN ASPECT WHOSE DECLARED TYPE CAN'T CONTAIN AN ASPECT: a text, a number, a boolean, a path, a package, an
# `enum` of scalars, and what `listOf`, `nullOr`, `either`, `uniq` and `coercedTo` make of such types. The graph is found
# without opening one (lib/walk.nix). A type is known by the constructor it was made with, `functor.name`, which a
# refinement of it keeps (`types.port` is an `int`). Its `check` is never asked: an author's may be written for strings
# alone, and end the evaluation at a set. So a type that bears the constructor of a text is a text, whatever it takes. Of
# a type this does not know nothing is supposed: its option is opened as an undeclared key is.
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
    package = null;
  };
  # A name that says no. The constructor is not read for one, which gen-merge has to build first. A name never says yes: a
  # type may borrow one.
  open = {
    raw = null;
    anything = null;
    attrs = null;
    attrsOf = null;
    lazyAttrsOf = null;
    submodule = null;
    deferredModule = null;
    aspect = null;
  };
  isScalar = v: !(builtins.isAttrs v || builtins.isList v || builtins.isFunction v);
  # Total over any record: what is missing in one is not known to be plain, and a missing attribute can't be caught.
  isPlain =
    type:
    let
      name = type.name or null;
      made = type.functor.name or null;
      held = type.functor.payload.elemType or null;
      values = type.functor.payload.values or null;
    in
    !(builtins.isString name && open ? ${name})
    && builtins.isString made
    && (
      scalars ? ${made}
      || made == "enum" && builtins.isList values && builtins.all isScalar values
      || (made == "listOf" || made == "nullOr" || made == "unique") && isPlain held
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
