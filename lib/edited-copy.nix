# WHAT STANDS ON A GUARD THAT IS NONE OF ITS FIELDS: an edit of one, `config.aspects.a // { … }` or `guard c b // { … }`. A
# guard record holds its definitions in `condition` and `body`, or in `fragments` where several are one aspect, and it has
# no field of an aspect: whatever an edit puts beside them is delivered to nobody, a right class as well as a misspelt one.
# Asked wherever a guard is placed (lib/types.nix, lib/facts.nix) or taken into another (lib/guard-term.nix).
let
  # what this library puts on a guard record, whichever it is, and gen-rules on one that stands for a function at a class key
  own = [
    "__guard"
    "__edits"
    "__judged"
    "__judgeOnFire"
    "__openDomain"
    "__part"
    "__refused"
    "meta"
    "name"
    "writtenAlone"
    "writtenAtClassKey"
  ];
  ofCarrier = own ++ [
    "fragments"
  ];
  # one guard, with what its check puts on it (lib/guard-term.nix `checkGuardAt`)
  ofOneGuard = own ++ [
    "condition"
    "body"
    "__checked"
    "__checkedUnder"
    "__keys"
    "__mint"
    "__nested"
    "__own"
    "__served"
    "__tests"
  ];
  ofMeta = [
    "loc"
    "file"
    "files"
    "classKeys"
    "declared"
    "keyLaws"
    "vocab"
    "moduleFunctions"
    "origin"
  ];
  foreign = v: removeAttrs v (if v ? fragments then ofCarrier else ofOneGuard);
  # a guard that the aspect type handed out: it has a place, and its name is that of the place
  placed = v: v ? fragments || v ? __checked;
  named = v: v ? meta.loc && v.meta.loc != [ ];
  renamed =
    v:
    v ? name
    && (
      if named v then
        v.name != builtins.elemAt v.meta.loc (builtins.length v.meta.loc - 1)
      else
        !(placed v)
    );
  # The fields that say something; an empty list or set does not, and one that throws does. An added field is read to its head, and so are a `name`
  # and a `meta` that the guard was handed out with.
  lost =
    v:
    # a `condition` or a `body` written over a checked one (lib/guard-term.nix `editsOf`)
    (if v ? __over then [ "condition or body" ] else [ ])
    ++ builtins.filter (
      k:
      let
        r = builtins.tryEval (v.${k} == { } || v.${k} == [ ]);
      in
      !(r.success && r.value)
    ) (builtins.attrNames (removeAttrs (foreign v) [ "__over" ]))
    ++ (if v ? meta && removeAttrs v.meta ofMeta != { } then [ "meta" ] else [ ])
    ++ (if renamed v then [ "name" ] else [ ]);
  text =
    at: beside: edits:
    let
      v = builtins.head edits;
    in
    "gen-aspects: aspect `${at}`: it is an edited guard, and its ${
      builtins.concatStringsSep ", " (map (k: "`${k}`") (lost v))
    } would be lost. ${
      beside (if named v then "config.aspects.${builtins.concatStringsSep "." v.meta.loc}" else "<guard>")
    }";
in
{
  inherit lost text;
  # Whether there is something to ask, by the names alone: a guard as `guard` makes it has nothing beside it.
  asks = v: placed v || v ? name || v ? meta || foreign v != { };
  # Whether an edit may stand on it, by names alone: who reads the names of a carrier opens no value of an edit.
  mayEdit =
    v:
    v.__edits or [ ] != [ ]
    || v ? __over
    || removeAttrs (foreign v) [ "__over" ] != { }
    || v ? meta && removeAttrs v.meta ofMeta != { }
    || renamed v;
  # The copies that were edited, this one and those it was made of (`__edits`, which its place keeps of it).
  edits = v: (if lost v == [ ] then [ ] else [ v ]) ++ v.__edits or [ ];
  # Null, or the refusal. `at`: the aspect it stands at; `beside`: how what it adds is written there instead.
  refusal =
    at: beside: edits:
    if edits == [ ] then null else throw (text at beside edits);
}
