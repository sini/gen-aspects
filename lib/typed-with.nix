# WHAT ITS TYPE SAYS OF A TYPED ASPECT, as distinct from what an edit wrote on it (`config.aspects.a // { … }`, `removeAttrs`).
# The type's fold writes it once for each aspect at `meta.__typed`, where `//` keeps it:
#   names  the options the aspect was typed with, those of a module of its own included; not those that every aspect has
#   left   each undeclared key that its definitions wrote, and whether what stands there is data (true) or an aspect or a guard (false)
#   top    whether the aspect stands at a declared position, so that a number at an undeclared key is silent (ADR-0025 item 1)
# It holds names and no value of an aspect: an aspect includes others by value, and what is exported would grow with each step.
let
  every = (import ./cnf.nix).nativeStructuralKeys;
in
rec {
  # `nesting`: the position's, null where it is declared (lib/types.nix `aspectType`)
  of = nesting: config: undeclared: {
    top = nesting == null;
    names = builtins.attrNames (removeAttrs config (every ++ builtins.attrNames undeclared));
    left = builtins.mapAttrs (_: x: !(builtins.isAttrs x)) undeclared;
  };
  # `r`: the evaluated aspect. `freeformConfig` is the engine's account of the keys that no option owns.
  stamp =
    nesting: r:
    r.config
    // {
      # a fold over some of its options has no `meta`
      ${if r.config ? meta then "meta" else null} = r.config.meta // {
        __typed = of nesting r.config r.freeformConfig;
      };
    };
  # A submodule type whose fold writes it. Everything else of the type is the submodule's own.
  fold =
    nesting: sub:
    let
      # once for each type: in the call it is a thunk for each aspect
      inherit (sub) nests;
    in
    sub
    // {
      mergeDefs = sub.mergeDefs // {
        threaded =
          ev: loc: defs:
          if builtins.all (d: sub.admits d.value) defs then
            stamp nesting (
              ev.child {
                inherit (ev) position;
                inherit nests loc defs;
              }
            )
          else
            sub.mergeDefs.threaded ev loc defs;
      };
    };

  says = v: v ? meta.__typed;
  # `meta` was taken away, or written anew: the type gives every aspect a place.
  isCut = v: !(v ? meta.loc);
  # Whether an edit of it can be told. One that has a place and no account was made by a gen-aspects that writes none.
  isAsked = v: says v || isCut v;
  # its refusal: what it declared itself went with `meta`
  ofCut =
    v: text:
    if isCut v then
      text
      + " Its `meta` was taken away, for example with `removeAttrs`, and with it what this aspect declares itself. Keep `meta`, or declare the key for every aspect."
    else
      text;
  # What no option owns, here (`declared`) or where the aspect was typed.
  undeclared =
    declared: v:
    let
      odd = removeAttrs v declared;
    in
    if odd == { } || !(says v) then odd else removeAttrs odd v.meta.__typed.names;
  # Whether the key is an option that the aspect was typed with.
  owns = v: k: says v && builtins.elem k v.meta.__typed.names;
  # Whether the type left `x` at the undeclared key `k`. An aspect there says where it stands; one below an element of a list has
  # no place of its own, and says that a type made it.
  isLeft =
    v: k: x:
    if builtins.isAttrs x then
      if x ? meta.loc then
        v ? meta.loc && x.meta.loc == v.meta.loc ++ [ k ]
      else
        x ? id_hash && says x && v ? meta.__typed.left.${k}
    else
      v.meta.__typed.left.${k} or false;
  isTop = v: v.meta.__typed.top or (v ? meta.loc && builtins.length v.meta.loc == 1);
}
