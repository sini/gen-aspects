# THE CLOSED-KEY GATE AT AN ELEMENT OF AN `includes` LIST (`cnf.closedKeys`). Nothing reads a key of an element that
# nobody declared: it holds no class content and no include, so without this the element is delivered as nothing. Keys
# are judged by name alone, and the value under one is never read. Imported where the gate is on, so that a tree
# without it pays nothing.
{ prelude }:
let
  isWrappedElem = import ./is-wrapped-element.nix;
  typedWith = import ./typed-with.nix;
  inherit
    (import ./class-functions.nix {
      inherit prelude;
      merge = null;
    })
    classOf
    ;
in
rec {
  isFiredElementMarker =
    e: (e ? _type && isWrappedElem e) || ((e ? writtenAtClassKey || e ? __lifted) && classOf e != null);

  # `ks`: the undeclared keys; `at`: the element's holder and its place there.
  refusal =
    { declared, ... }:
    at: ks:
    let
      quoted = names: builtins.concatStringsSep ", " (map (k: "'${k}'") names);
    in
    "gen-aspects: ${at}: undeclared aspect key${
      if builtins.length ks == 1 then "" else "s"
    } ${quoted ks} (closed-key gate on). Declared keys: ${
      quoted (
        builtins.sort builtins.lessThan (
          builtins.filter (k: k != "key" && k != "id_hash" && !(prelude.hasPrefix "_" k)) declared
        )
      )
    }. Correct the spelling, declare the key in keySemantics, or list it in freeformKeys.";

  # `entry`, a fired body, with each element of its `includes` judged where it is read: the aspect type never merged it.
  # `value`: the guard or carrier it was fired from, which carries the vocabulary of its position. A typed element was
  # judged by the type (lib/types.nix `stampedKey`); a reference, a guard and a declared framework element hold no
  # aspect keys.
  gateFired =
    GT: cnf: value: entry:
    let
      records = builtins.filter (f: f.kind == "record") (value.fragments or [ ]);
      fired = if records == [ ] then value else (builtins.head records).guard;
      loc = value.meta.loc or [ "<guard>" ];
      holder = "aspect `${prelude.concatStringsSep "." loc}`";
      # a guard of a tree that the aspect type never read is checked here, as its firing checks it
      inherit ((if fired ? __keys then fired else GT.checkGuardIn null loc cnf holder fired).__keys)
        vocab
        ;
      known = vocab.declared ++ vocab.freeformKeys;
      element =
        pos: i: e:
        if
          !(builtins.isAttrs e)
          || (e.__includeElement or false) == true
          || (e.__keyRef or false) == true
          || e ? id
          || e ? key && !(typed e)
          || isFiredElementMarker e
        then
          e
        # an aspect carried by its value, which an edit may have changed since the type judged it
        else if typed e || vocab.recursiveClosed then
          (
            let
              r = GT.undeclaredRefusal true vocab loc e;
            in
            if r != null then throw r else inside (pos ++ [ i ]) e
          )
        # The names first: the judgement is asked only where one is left over.
        else if
          typedWith.undeclared known e != { }
          && GT.undeclaredRefusal false vocab [ ] (typedWith.undeclared known e) != null
        then
          throw (
            refusal vocab "${holder}, include position ${
              prelude.concatStringsSep "." (map toString (pos ++ [ i ]))
            }" (builtins.attrNames (typedWith.undeclared known e))
          )
        else if e ? includes then
          inside (pos ++ [ i ]) e
        else
          e;
      typed = e: e ? id_hash && e ? key && (e.__guard or false) != true;
      inside =
        pos: e:
        if e ? includes then
          e
          // {
            includes =
              if builtins.isList e.includes then prelude.imap0 (element pos) e.includes else e.includes;
          }
        else
          e;
    in
    if vocab == null || !vocab.closedKeys then entry else inside [ ] entry;
}
