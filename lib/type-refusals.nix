# Texts of the aspect type's refusals. Each reads what it is handed alone, and the file is loaded where one is refused.
{ prelude }:
{
  functorClosureRefusal =
    loc:
    "gen-aspects: aspect `${prelude.concatStringsSep "." loc}`: an attrset whose `__functor` yields a context "
    + "closure reached an aspect position. A submodule reads an attrset definition as config, so nothing would be "
    + "delivered, and gen-rules' lowering does not lower a functor at an aspect position. Write it as a lambda "
    + "closure (`{ thimble, ... }: { ... }`), or have the framework lower its own form first.";
  functorModuleRefusal =
    loc:
    "gen-aspects: aspect `${prelude.concatStringsSep "." loc}`: a functor-form module function (an attrset with "
    + "`__functor`, as `setFunctionArgs` builds) reached an aspect position. A submodule reads an attrset "
    + "definition as config, never as a module, so its `__functor` key would be kept as an aspect attribute and "
    + "nothing would be delivered. Write it as a lambda: `{ config, ... }: { ... }`.";
  offRepeatRefusal =
    loc:
    "gen-aspects: aspect `${prelude.concatStringsSep "." loc}`: an aspect module writes the nested key "
    + "`${prelude.last loc}' again inside an aspect of that name that nobody else wrote into, so the tree has no end. "
    + "Give the module a condition that is false there.";
  refusalRefusal =
    refusalReachedText: loc: r:
    "gen-aspects: aspect `${prelude.concatStringsSep "." loc}`: " + refusalReachedText r;
  # Design Section 3: a context closure handed to gen-aspects is refused by name, naming the gen-rules
  # door and the remedy (ADR-0025). gen-aspects holds terms only. The last sentences state when a
  # closure inside an aspect-position module function's result is lowered: only where the framework
  # mounts gen-rules' registration table in the aspect submodule (S1 arm (a), den-hoag-lwbb1). The
  # text names the mount by gen-aspects' own vocabulary, never by a gen-rules parameter.
  bareClosureRefusal =
    cnf: loc:
    let
      key = if builtins.length loc >= 2 then prelude.last loc else null;
      undeclaredKeyHint =
        if
          key != null
          && !(cnf.keySemantics ? ${key})
          && key != "includes"
          && builtins.substring 0 1 key != "["
        then
          " If `${key}` is an undeclared class key holding a module function, declare `${key}` in the aspect schema (`cnf.keySemantics.${key}.category = \"class\"`)."
        else
          "";
    in
    "gen-aspects: aspect `${prelude.concatStringsSep "." loc}`: a context closure reached a gen-aspects-typed "
    + "position. gen-aspects holds first-order guards only; a closure crosses the gen-rules door. Declare the "
    + "aspect through the framework's surface, so that gen-rules' lowering turns the closure into a door node, "
    + "or write it as a guard term (`guard (pred.has <coordinate>) <body>`). If the closure sits in the result "
    + "of a module function written at an aspect position (`{ config, ... }: { includes = [ ({ thimble, ... }: …) ]; }`), "
    + "the lowering reaches it only where the framework mounts gen-rules' registration table inside the aspect "
    + "submodule (`cnf.aspectModules`); "
    + "without that mount the closure arrives here unlowered. A closure that reads none of the module function's "
    + "arguments can also be written beside the function instead of inside it."
    + undeclaredKeyHint;
}
