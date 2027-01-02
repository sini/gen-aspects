# A `mkMerge` AT A CLASS MEANS ITS PARTS. nixpkgs takes none for a module. Where every part is settings alone the merge is
# one module's `config`, and the host makes one module of it. Any other part is a module of its own, so the parts are
# imported. No condition is opened for it: each goes with the parts that it stands over.
{ merge }:
let
  merges = v: v ? _type && (v._type == "merge" || v._type == "if" && merges v.content);
  settingsAlone =
    v:
    if !(v ? _type) then
      builtins.isAttrs v && !(v ? __functor || v ? _file || v ? config || besideConfig v)
    else if v._type == "merge" then
      builtins.all settingsAlone v.contents
    else
      v._type == "if" && settingsAlone v.content;
  partsOf =
    v:
    if !(v ? _type) then
      [ v ]
    else if v._type == "merge" then
      builtins.concatMap partsOf v.contents
    else if v._type == "if" then
      map (under v.condition) (partsOf v.content)
    else
      [ v ];
  # The module `m` under the condition `c`. What a module says beside its config cannot stand under one, as in nixpkgs,
  # so over that alone it is decided, and a module that is switched off is not searched for its imports. Beside an
  # explicit `config`, `meta` is one more definition of it and goes under the condition with it, and a key that is no
  # module key stays where it is, for the module system to refuse.
  under =
    c: m:
    if builtins.isFunction m || m ? __functor then
      {
        __functionArgs =
          m.__functionArgs or (builtins.functionArgs (if builtins.isFunction m then m else m.__functor m));
        __functor = _: a: under c (m a);
      }
    else if m ? _type then
      merge.mkIf c m
    else if builtins.isAttrs m && !(besideConfig m) then
      if m ? config then
        removeAttrs m [
          "config"
          "meta"
        ]
        // {
          config = merge.mkIf c (
            if m ? meta then
              merge.mkMerge [
                m.config
                { inherit (m) meta; }
              ]
            else
              m.config
          );
        }
      else if m ? _file then
        {
          inherit (m) _file;
          config = merge.mkIf c (removeAttrs m [ "_file" ]);
        }
      else
        merge.mkIf c m
    else if c == true then
      m
    else if c == false then
      { }
    else
      throw "‘mkIf’ called with a non-Boolean condition";
  # The keys that are structure wherever they stand. `meta` is none: beside settings it is a setting.
  besideConfig =
    m:
    m ? imports
    || m ? options
    || m ? key
    || m ? _class
    || m ? disabledModules
    || m ? freeformType
    || m ? require;
  # A part that is null beside one that is not is refused, as the class option refuses it.
  importsOf =
    v:
    let
      parts = partsOf v;
    in
    if !(builtins.elem null parts) then
      parts
    else if builtins.all (p: p == null) parts then
      [ ]
    else
      throw "gen-aspects: a `mkMerge` of one class is defined both null and not null";
in
{
  asModule =
    v:
    if !(merges v) then
      v
    else if settingsAlone v then
      { config = v; }
    else
      { imports = importsOf v; };
  # classModuleAt file value : the module that a deliverer hands on for the class value of an applied entry, which the
  # mint leaves as it is written where nothing ranks. `file` names the place of its parts.
  classModuleAt =
    file: value:
    if !(merges value) then
      value
    else if settingsAlone value then
      {
        _file = file;
        config = value;
      }
    else
      {
        _file = file;
        imports = importsOf value;
      };
}
