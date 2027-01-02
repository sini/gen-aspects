# EDITED COPIES OF AN ASPECT WITH A GUARD, carried by its value: `config.aspects.a // { … }`. Such a record holds its definitions in
# `fragments`, or in `condition` and `body` where it is one guard, and a field put on it is none of them. Asked where a copy is
# placed (lib/types.nix), where a module function returns one (lib/returned-guards.nix), and where one inside a copied parent is
# handed out (lib/walk.nix).
let
  # what this library puts on such a record, whichever it is
  ofCarrier = [
    "fragments"
    "name"
    "meta"
    "__guard"
    "__judged"
    "__judgeOnFire"
    "__edited"
  ];
  # one guard, with what its check puts on it (lib/guard-term.nix `checkGuardAt`)
  ofOneGuard = [
    "condition"
    "body"
    "name"
    "meta"
    "__guard"
    "__checked"
    "__checkedUnder"
    "__keys"
    "__mint"
    "__nested"
    "__served"
    "__tests"
    "__returned"
    "__apart"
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
    "returned"
    "origin"
  ];
  put = v: removeAttrs v (if v ? fragments then ofCarrier else ofOneGuard);
  sameMeta = v: v ? meta.loc && v.meta.loc != [ ] && removeAttrs v.meta ofMeta == { };
  sameName = v: !(v ? name) || v.name == builtins.elemAt v.meta.loc (builtins.length v.meta.loc - 1);
  # Whether the carrier `v` is a copy as it was. Asked of every nested one that may have a returned guard, so it is written for few
  # thunks: formals bind without one. The names are listed for an edited one alone.
  unedited =
    {
      meta ? { },
      ...
    }@v:
    removeAttrs v ofCarrier == { } && placed v meta;
  placed =
    v:
    {
      loc ? [ ],
      ...
    }@meta:
    loc != [ ]
    && removeAttrs meta ofMeta == { }
    && (!(v ? name) || v.name == builtins.elemAt loc (builtins.length loc - 1));
  # The fields that an edit put on `v`, `[ ]` for a copy as it was. Names alone: no field is read but `name`.
  fields =
    v:
    builtins.attrNames (put v)
    ++ (if sameMeta v then [ ] else [ "meta" ])
    ++ (if v ? meta.loc && v.meta.loc != [ ] && !(sameName v) then [ "name" ] else [ ]);
  # those that say something: an empty list or set does not
  lost = v: builtins.filter (k: k == "meta" || v.${k} != { } && v.${k} != [ ]) (fields v);
in
{
  inherit fields lost unedited;
  # THE ONE CONDITION, of which carriers an edit is refused under a second name: those of whose guards a module function
  # returned one
  lostIn =
    v: if builtins.any (f: f ? returnedAs || f ? guard.__returned) v.fragments then lost v else [ ];
  editedText =
    at: v: names:
    "gen-aspects: aspect `${at}`: it is an edited copy of an aspect with a guard, and its ${
      builtins.concatStringsSep ", " (map (k: "`${k}`") names)
    } would be lost. Write what it adds as a definition beside the copy, `mkMerge [ config.aspects.${
      builtins.concatStringsSep "." (v.meta.loc or [ "role" ])
    } { … } ]`.";
}
