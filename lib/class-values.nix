# WHAT A CLASS VALUE HOLDS once a priority on the whole class has ended: how an applied entry's values are settled and
# labelled (`labelEntry`), and what a deliverer reads of them (`classContentsOf`).
{
  prelude,
  merge,
  identity,
  types,
}:
let
  classFunctions = import ./class-functions.nix { inherit prelude merge; };
  # A PRIORITY ON A WHOLE CLASS RANKS WHAT ONE ASPECT SAYS OF THE CLASS, and ends there. The values below are settled here;
  # instances of one aspect meet only at a receiver, so there its deliverer ranks them (`classContentsOf`).
  #
  # Whether a value says a priority or an order for the class. It opens no condition: a class in which nothing ranks is
  # for the terminal as it is written, and its conditions may ask what the host itself came to.
  ranks =
    v:
    v ? _type
    && (
      v._type == "override"
      || v._type == "order"
      || v._type == "if" && ranks v.content
      || v._type == "merge" && builtins.any ranks v.contents
    );
  # A merge means its parts (lib/class-parts.nix).
  parts = import ./class-parts.nix { inherit merge; };
  asModule = v: if v ? _type then parts.asModule v else v;
  # The pieces of a merge ranked through the class option type. A piece ranks by its outermost priority, and what stands
  # below that one is settled first, so that no priority of a piece goes on to the host.
  foldClass =
    at: file: value:
    merge.mergeDefs at types.classContentType [
      {
        inherit file;
        value = pieces at file value;
      }
    ];
  pieces =
    at: file: v:
    if !(v ? _type) then
      v
    else if v._type == "if" then
      v // { content = pieces at file v.content; }
    else if v._type == "merge" then
      v // { contents = map (pieces at file) v.contents; }
    else if v._type == "override" || v._type == "order" then
      let
        content = asModule (withoutRank at file v.content);
      in
      # a piece whose content is switched off defines the class still, with nothing in it
      v // { content = if content == null && v.content != null then { } else content; }
    else
      v;

  # classContentsOf inList classes entry : what a deliverer reads of an applied entry, for each of `classes` that it
  # has. True or false as `hasClassContent`, and for a class value that says a priority this record:
  #   module   the value without it, null where it defines none;
  #   priority the one it says, null where it defines none;
  #   madeBy   `id: formals:` whether that instance is the same definition applied to other formals, null where the
  #            entry does not say.
  # `inList`: `entry` stands in a list of the instance's entry, and can be named content, which `labelEntry` leaves as
  # it is written. `instancesFor` leaves the priority of an applied class on its value, as a host would read it, with
  # the record beside it.
  classContentsOf =
    inList: classes: entry:
    builtins.mapAttrs (if inList || entry ? name || entry ? key then asWritten else asLabelled) (
      builtins.intersectAttrs classes entry
    );
  asLabelled =
    _: v:
    if v ? __classPriority then
      v.__classPriority
    else
      v != null && !(builtins.isAttrs v && builtins.attrNames v == [ "imports" ] && v.imports == [ ]);
  asWritten =
    k: v:
    if v ? __classPriority then
      v.__classPriority
    else if v ? _type && ranks v then
      {
        module = asModule (withoutRank [ k ] "<unknown-file>" v);
        priority = classFunctions.rankIn k { value.${k} = v; };
        madeBy = null;
      }
    else
      v != null && !(builtins.isAttrs v && builtins.attrNames v == [ "imports" ] && v.imports == [ ]);
  # A condition stays unread over a plain body, which is the host's to read. Over anything else it is decided here: a
  # module's `imports` or `config`, a function and null cannot stand under one.
  withoutRank =
    at: file: v:
    if !(v ? _type) then
      v
    else if v._type == "if" && ranks v.content then
      let
        content = withoutRank at file v.content;
      in
      if
        content ? _type
        ||
          builtins.isAttrs content
          && !(content ? imports || content ? config || content ? options || content ? __functor)
      then
        v // { inherit content; }
      else if v.condition == true then
        content
      else if v.condition == false then
        null
      else
        throw "‘mkIf’ called with a non-Boolean condition"
    else if v._type == "override" || v._type == "order" then
      withoutRank at file v.content
    else if v._type == "merge" && builtins.any ranks v.contents then
      foldClass at file v
    else
      v;

  # labelEntry cnf published aspect value entry : the fired body `entry` of `value`, minted as `aspect`, with each class
  # value settled and labelled in place. `published`: the instance relation's, which keeps what a class priority says.
  # Covered: the entry's own class keys and, recursively, those of its key-less unnamed plain inline
  # `includes` elements. Named content, guards, references, terms and keyed elements are as authored.
  labelEntry =
    cnf: published:
    let
      # named content is identified by its value (its sightings join by structure), so it is left
      # as authored: a label would split one class into one per labelled site
      plain =
        e:
        builtins.isAttrs e
        && !(e ? key)
        && !(e ? name)
        && !(e ? _type)
        && (e.__guard or false) != true
        && !(e ? __bodyTerm)
        && (e.__keyRef or false) != true;
      # A condition on the class definition is discharged where the class option would discharge it. `__said`: a value
      # that says a priority or an order, for `ended`.
      settled =
        v:
        if !(v ? _type) then
          v
        else if v._type == "if" then
          if v.condition == true then
            settled v.content
          else if v.condition == false then
            null
          else
            throw "‘mkIf’ called with a non-Boolean condition"
        else if (v._type == "override" || v._type == "order") && !(v ? _file) then
          { __said = v; }
        else
          v;
      # The module with its label. What a module function returns is inside the module: a priority there is for the
      # terminal, and `{ _file; config; }` is nixpkgs' own `loadModule` reading of it.
      label =
        F: v:
        if builtins.isAttrs v then
          if v ? _file then
            v
          else if v ? __functor then
            v // { __functor = self: a: label F (v.__functor self a); }
          else if v ? _type then
            if v._type == "override" then
              {
                _file = F;
                config = v;
              }
            else
              v
          else
            v // { _file = F; }
        else if builtins.isFunction v then
          {
            __functionArgs = builtins.functionArgs v;
            __functor = _: a: label F (v a);
          }
        else
          v;
      labelAt =
        loc: file: k:
        "${file}, via option ${builtins.concatStringsSep "." (loc ++ [ k ])}";
      # What is left of a class value once its priority has ended.
      moduleOf =
        loc: file: k: value:
        let
          v = settled value;
        in
        if v ? __said then
          moduleOf loc file k v.__said.content
        else if v ? _type && v._type == "merge" && builtins.any ranks v.contents then
          foldClass (loc ++ [ k ]) file v
        else
          label (labelAt loc file k) (asModule v);
      ended =
        loc: file: k: aspect: e: said:
        let
          module =
            if said._type == "merge" then
              foldClass (loc ++ [ k ]) file said
            else
              moduleOf loc file k said.content;
        in
        if !published then
          module
        else
          {
            __functionArgs = { };
            __functor = _: _: {
              _file = labelAt loc file k;
              config = said;
            };
            __classPriority = {
              inherit module;
              priority = classFunctions.rankIn k { value = e; };
              madeBy = if aspect == null then null else id: formals: instanceId aspect formals == id;
            };
          };
      go =
        aspect: loc: file: e:
        let
          cls = builtins.filter (k: cnf.keySemantics.${k}.category or null == "class") (builtins.attrNames e);
          inc = e.includes;
        in
        if cls == [ ] && !(e ? includes) then
          e
        else
          e
          // prelude.genAttrs cls (
            k:
            let
              v = if e.${k} ? _type && e.${k}._type != "merge" then settled e.${k} else e.${k};
            in
            if v ? _type then
              if v._type == "merge" && builtins.any ranks v.contents && !(v ? _file) then
                ended loc file k aspect e v
              else
                v
            else if builtins.isAttrs v && !(v ? _file || v ? __functor || v ? __said) then
              v // { _file = "${file}, via option ${builtins.concatStringsSep "." (loc ++ [ k ])}"; }
            else if v ? __said then
              ended loc file k aspect e v.__said
            else
              label "${file}, via option ${builtins.concatStringsSep "." (loc ++ [ k ])}" v
          )
          // (
            if e ? includes && builtins.isList inc then
              {
                includes = prelude.imap0 (
                  i: x:
                  if plain x then
                    go null (
                      loc
                      ++ [
                        "includes"
                        (toString i)
                      ]
                    ) file x
                  else
                    x
                ) inc;
              }
            else
              { }
          );
    in
    aspect: value: entry:
    if plain entry then
      go aspect (value.meta.loc or [ "<instance>" ]) (value.meta.file or "<unknown-file>") entry
    else
      entry;

  # The identity of an instance: the aspect, or the place in a holder, and the sources of what it was applied to.
  instanceId =
    aspect: formals:
    identity.hashIdentity "aspect-instance" [ "aspect" "formals" ] (
      l: { inherit aspect formals; }.${l}
    );
  # `optionValue k v`: what the class option makes of `v` as its one definition, so a property on the whole class ends
  # here; null where nothing is defined. For a value that never passed the option, as an edited copy's.
  optionValue =
    k: v:
    if classFunctions.rankIn k { value.${k} = v; } == null then
      null
    else
      foldClass [ k ] "<unknown-file>" v;
in
{
  inherit
    classContentsOf
    optionValue
    instanceId
    labelEntry
    ;
  inherit (parts) classModuleAt;
}
