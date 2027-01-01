# WHAT A CLASS VALUE HOLDS: whether it is content (`hasClassContent`), what is left of it once a priority on the whole
# class has ended, and how an applied entry's are settled and labelled (`labelEntry`).
{
  prelude,
  merge,
  hashIdentity,
  keyCategory,
  classContentType,
}:
let
  classFunctions = import ./class-functions.nix { inherit prelude merge; };
  # hasClassContent v : does this class VALUE carry a definition. The has-content fact `classOptions`
  # below makes representable, NAMED here so a consumer composes with it instead of re-deriving it
  # privately — ADR-0012 clause 2: every derived view has a name and a defining query at its source,
  # or it is not a view. The companion of `keyCategory`, and deliberately the same thin shape: a key
  # is a class WITH content when `keyCategory cnf k == "class" && hasClassContent entry.${k}`, two
  # composable primitives rather than one composite that also takes the cnf and the entry.
  #
  # BOTH CLAUSES ARE LOAD-BEARING, and the second is not incidental to the first.
  #   `v != null` is this library's own representation of absence (`classOptions`, below).
  #   The attrset arm is the FABRICATED EMPTY deferredModule — a module carrying nothing, the state
  #   ADR-0028's Rider hazard turns on. This library never PRODUCES it (that is the whole point of
  #   the `null` default), but the predicate is exported, so it answers for values it did not build:
  #   a registry handed in directly, or another representation of emptiness arriving from a
  #   framework. A consumer that realizes on the mere DECLARATION is the defect, whichever way the
  #   emptiness was spelled, so the exported predicate excludes both spellings rather than only the
  #   one this library happens to emit. The test is on the WHOLE key set, not on `imports` alone, so
  #   a module carrying a definition beside an empty `imports` still counts as content.
  #
  # DOMAIN: class VALUES only. An undeclared key never reaches here — it falls through to the
  # freeform fallback and becomes a nested aspect (it has a `name`), a different node kind entirely.
  #
  # WHAT IT DOES NOT ANSWER: whether the merged module carries non-vacuous FIELDS. A class declared
  # with an empty def (`aspects.x.classKey = { }`) reads `true`, identically to real content, because
  # the deferredModule merge wraps any non-null def into a one-entry `imports` list regardless of
  # that def's own contents. Telling those two apart would mean forcing the deferred body, which is
  # exactly the invariant `test-inspection-does-not-force-class-body` holds. The question this
  # predicate answers is "was this class key given a defining module", and that is the question a
  # delivery projection needs.
  #
  # LAZINESS: forces the value's own outermost tag, its top-level key set, and (on the fabricated
  # shape alone) one list's spine. Never the deferred body.
  hasClassContent =
    v: v != null && !(builtins.isAttrs v && builtins.attrNames v == [ "imports" ] && v.imports == [ ]);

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
  # nixpkgs takes no property for a module, so a merge that stood under one is the module's `config`.
  asModule = v: if v ? _type && v._type == "merge" then { config = v; } else v;
  foldClass =
    at: file: value:
    merge.mergeDefs at classContentType [ { inherit file value; } ];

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
        module = withoutRank k v;
        priority = classFunctions.rankIn k { value.${k} = v; };
        madeBy = null;
      }
    else
      v != null && !(builtins.isAttrs v && builtins.attrNames v == [ "imports" ] && v.imports == [ ]);
  withoutRank =
    k: v:
    if !(v ? _type) then
      v
    else if v._type == "if" then
      v // { content = withoutRank k v.content; }
    else if v._type == "override" || v._type == "order" then
      asModule (withoutRank k v.content)
    else if v._type == "merge" && builtins.any ranks v.contents then
      foldClass [ k ] "<unknown-file>" v
    else
      v;

  # labelEntry cnf published aspect value entry : the fired body `entry` of `value`, minted as `aspect`, with each class
  # value settled and labelled in place. `published`: the instance relation's, which keeps what a class priority says.
  # Covered: the entry's own class keys and, recursively, those of its key-less unnamed plain inline
  # `includes` elements. Named content, guards, references, terms and keyed elements are as authored.
  labelEntry =
    cnf: published:
    let
      category = keyCategory cnf;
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
          cls = builtins.filter (k: category k == "class") (builtins.attrNames e);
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
    hashIdentity "aspect-instance" [ "aspect" "formals" ] (l: { inherit aspect formals; }.${l});
in
{
  inherit
    hasClassContent
    classContentsOf
    instanceId
    labelEntry
    ;
}
