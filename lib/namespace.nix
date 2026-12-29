# One constructor for a namespace: declares it, imports others into it, and joins what is published. `warn` is injected so that a test can hand in a recorder.
{
  merge,
  aspectsRoot,
  extendCnf,
  isGuardLeaf,
  structuralKeys,
  warn,
}:
cnf: schemaDefsOf: opts:
{ config, options, ... }:
let
  # `opts` comes through the door in schema.nix, which refuses an unknown argument by name
  inherit (opts) name;
  from = opts.from or [ ];
  fields =
    let
      f = opts.fields or { };
      taken = b.filter (k: f ? ${k}) [
        "_module"
        "aspects"
      ];
    in
    if taken == [ ] then
      f
    else
      throw "gen-aspects: namespace `${name}': ${json taken} in `fields' is a name the constructor uses itself; the field needs another name.";
  b = builtins;
  t = merge.types;
  json = b.toJSON;
  opt =
    type:
    merge.mkOption {
      inherit type;
      default = { };
    };
  # Keep the write path and the diagnostic spelling together.
  sharedAt = [
    "namespace"
    name
  ];
  putAt =
    l: v:
    b.foldl' (acc: i: { ${b.elemAt l (b.length l - 1 - i)} = acc; }) v (b.genList (i: i) (b.length l));
  getAt = l: v: b.foldl' (x: k: x.${k}) v l;
  put = v: { ${name} = v; };
  get = v: v.${name};
  dots = b.concatStringsSep ".";
  sharedName = dots sharedAt;
  registry = aspectsRoot (
    extendCnf cnf {
      providerPrefix = [ name ];
      schemaDefs = schemaDefsOf config;
    }
  );

  shared = {
    classes = opt (t.lazyAttrsOf t.raw);
    schema = opt (merge.submodule { freeformType = t.lazyAttrsOf t.deferredModule; });
  }
  // fields;
  own = b.attrNames shared ++ [ "_module" ];
  writable = b.filter (f: !(shared.${f}.readOnly or false)) (b.attrNames shared);
  parts = getAt sharedAt config;

  # Evidence travels with each finished aspect, nested ones too, at `meta._module.args`, a name the module engine owns in every `meta`. It is a set of NAMES, never the
  # aspect itself: true = data (a class, an option), false = an aspect, null = nobody can say. `//` keeps it, so a name put in afterwards is missing there.
  # A re-export passes it on. It must not hold values: an aspect includes others by value, and the exported size would double with every step.
  evidenceOf = a: a.meta._module.args."gen-aspects finished" or null;
  aspect = v: b.isAttrs v && v ? id_hash && v ? includes && !(isGuardLeaf v);
  open = x: (b.isAttrs x || b.isFunction x) && !(isGuardLeaf x) && !(aspect x);
  plain = structuralKeys ++ b.attrNames cnf.keySemantics;
  declared =
    b.attrNames
      (merge.evalModuleTree { } [
        {
          options.p = opt registry;
          config.p.probe = { };
        }
      ]).config.p.probe;
  over =
    v: f:
    let
      odd = removeAttrs v plain;
    in
    if odd == { } then v else v // b.mapAttrs f odd;

  # The definitions of one key, without `mkIf`, `mkForce` and the like. A definition that is itself a finished aspect without evidence was copied from elsewhere:
  # the type passes it on as it is, and nobody finished what was added to it. One written in a module has no `id_hash`.
  finals =
    x:
    if !(b.isAttrs x && x ? _type) then
      [ x ]
    else if x ? contents then
      b.concatMap finals x.contents
    else if x ? content && x.condition or true then
      finals x.content
    else
      [ ];
  below = k: ds: b.concatMap (d: if b.isAttrs d && d ? ${k} then finals d.${k} else [ ]) ds;
  copied = b.any (d: aspect d && evidenceOf d == null);

  # A function delays the warning even when the evidence itself is compared.
  settle =
    tell: path: ds: a:
    if !(aspect a) then
      a
    else
      let
        e = evidenceOf a;
      in
      if e == null then finish tell path ds a else check tell e path a;
  finish =
    tell: path: ds: a:
    let
      foreign =
        copied ds
        ||
          b.replaceStrings [ "/" ] [ "." ] (dots (a.meta.loc or [ ]))
          != b.replaceStrings [ "/" ] [ "." ] path; # finished at another place, so copied: seen also where `ds` can't look, inside a function
      names = b.mapAttrs (
        k: x:
        if cnf.keySemantics ? ${k} then
          true
        else if open x then
          (if foreign && !(b.elem k declared) then null else true)
        else if aspect x || isGuardLeaf x then
          false
        else if x == null || b.elem k declared then
          true
        else
          null
      ) (removeAttrs a structuralKeys);
    in
    over a (
      k: x:
      if aspect x then
        settle tell "${path}/${k}" (below k ds) x
      else if foreign && names.${k} == null then
        b.seq (tell "${path}/${k}") x
      else
        x
    )
    // {
      meta = a.meta // {
        _module.args."gen-aspects finished" = names;
      };
    };
  check =
    tell: e: path: a:
    over a (
      k: x:
      let
        p = "${path}/${k}";
      in
      if aspect x then
        settle tell p [ x ] x
      else if !(open x) || e.${k} or false == true || b.elem k declared then
        x
      # null: the flake that finished the aspect could not say either
      else if e ? ${k} && e.${k} == null then
        b.seq (tell p) x
      else
        throw "gen-aspects: namespace `${name}': `${p}' was put into this aspect after its flake had finished it, for example with `//'. Gen can't tell whether it is an option or an aspect. If it is an aspect, write it in a module, as a set and not as a function: `${name}.${
          b.replaceStrings [ "/" ] [ "." ] p
        } = { … };'. If it is an option, declare it: `schema.aspect.options.${k} = mkOption { … };'."
    );

  # A warning must not open values. what stands beside an entry may refer back to it, and that ends in a recursion nobody can catch. So the one for imports, said ONCE per
  # namespace, names the imported aspects and not the entry; the one for a copy made by hand names the entry. Said when such an entry is read, and only then.
  # Where it is written comes from the attribute's position, which opens nothing either.
  written =
    verb: ps:
    let
      known = b.filter (p: p != null) ps;
      p = b.head known;
    in
    if known == [ ] then "" else " (${verb} at ${p.file}:${toString p.line})";
  imported = b.attrNames (b.foldl' (acc: v: acc // removeAttrs v own) { } from);
  said = warn "gen-aspects: namespace `${name}'${written "imported" [ (b.unsafeGetAttrPos "from" opts) ]} imports aspects from a flake that publishes in an older way: ${b.concatStringsSep ", " (b.genList (i: "`${b.elemAt imported i}'") (if b.length imported > 8 then 8 else b.length imported))}${if b.length imported > 8 then ", … (${toString (b.length imported)} in all)" else ""}. At least one of them has an entry that this namespace does not declare. It may be an option of that flake, or an aspect that nobody finished, and such an aspect is NOT part of the namespace. If it is an option, declare it: `schema.aspect.options.<entry> = mkOption { … };'. If it is an aspect, write it in a module, as a set and not as a function: `${name}.<aspect>.<entry> = { … };'. Or update the flake." null;
  copy =
    k: p:
    warn "gen-aspects: namespace `${name}': `${p}' belongs to an aspect that was copied by hand from outside a namespace${written "copied" (map (b.unsafeGetAttrPos k) (b.filter (d: d ? ${k}) taken))}. It may be an option, or an aspect that nobody finished, and such an aspect is NOT part of the namespace. If it is an option, declare it: `schema.aspect.options.${b.elemAt (b.match "(.*/)?([^/]*)" p) 1} = mkOption { … };'. If it is an aspect, write it in a module, as a set and not as a function: `${name}.${b.replaceStrings [ "/" ] [ "." ] p} = { … };'." null;
  taken = b.filter b.isAttrs (get options).definitions;
  settled = b.mapAttrs (
    k: a: settle (if b.any (v: v ? ${k}) from then (_: said) else copy k) k (below k taken) a
  );

  join =
    aspects:
    let
      hit = b.filter (f: aspects ? ${f}) own;
    in
    if hit == [ ] then
      settled aspects
      // b.mapAttrs (
        f: o:
        # A read-only field is not written from `from', so its value is checked here.
        if o.readOnly or false && b.any (v: v ? ${f} && aspect v.${f}) from then
          badField [ f ]
        else
          parts.${f}
      ) shared
    else
      throw "gen-aspects: namespace `${name}': ${json hit} is written as an aspect. `classes', `schema' and a framework's own fields hold what a namespace shares, and `_module' belongs to the module engine. A class or a kind is written at `${sharedName}'; another flake's namespace is named in `from'; an aspect needs another name.";

  badField =
    fields:
    throw "gen-aspects: namespace `${name}': ${json fields} in a set in `from' is an aspect, so it is not a published namespace. Publish `config.${name}' whole: `namespaces.${name} = config.${name};'.";

  # Only _module has no shared option at which to check its value.
  take =
    v:
    let
      missing = b.filter (f: !(v ? ${f})) writable;
      bad = b.filter (f: v ? ${f} && aspect v.${f}) [ "_module" ];
    in
    if missing != [ ] then
      throw "gen-aspects: namespace `${name}': a set in `from' has no ${json missing}, so it is not a published namespace. Publish `config.${name}' whole: `namespaces.${name} = config.${name};'. A plain set of aspects is written as `${name} = …;'."
    else if bad != [ ] then
      badField bad
    else
      v;

  entries =
    v:
    b.mapAttrs (
      k: x:
      if aspect x || isGuardLeaf x then
        x
      else
        throw "gen-aspects: namespace `${name}': `${k}' in a set in `from' is not a finished aspect. Publish `config.<namespace>'. An aspect you add is written in a module: `${name}.${k} = { … };'. A field of the publisher's framework is declared in `fields'."
    ) (removeAttrs v own);
in
{
  options = put (
    merge.mkOption {
      type = registry;
      default = { };
      apply =
        v:
        let
          odd = b.filter (d: !(b.isAttrs d)) (get options).definitions;
        in
        if odd == [ ] then
          join v
        else
          throw "gen-aspects: namespace `${name}' is a set of aspects by name, and a definition of it is a ${b.typeOf (b.head odd)}. Write `${name}.<aspect> = { … };'.";
    }
  );
  imports = [
    {
      options = putAt sharedAt (
        opt (
          merge.submodule {
            options = shared // {
              aspects = merge.mkOption {
                type = t.raw;
                readOnly = true;
                default =
                  let
                    # The whole registry view must reject a raw registry masquerading as a publication.
                    bad = b.filter (f: b.any (v: v ? ${f} && aspect v.${f}) from) (b.attrNames shared);
                  in
                  if bad == [ ] then removeAttrs (get config) own else badField bad;
              };
            };
          }
        )
      );
    }
  ];
  config = merge.mkMerge (
    b.concatMap (v: [
      (put (entries (take v)))
      (putAt sharedAt (
        b.listToAttrs (
          map (f: {
            name = f;
            value =
              let
                x = (take v).${f};
              in
              if aspect x then badField [ f ] else x;
          }) (b.filter (f: take v ? ${f}) writable)
        )
      ))
    ]) from
  );
}
