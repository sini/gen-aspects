# WHAT THE MODULES OF AN ASPECT MAY WRITE, told once per construction. The type states it with the vocabulary of a position, so
# a guard record carries it (lib/types.nix `keyVocab`), and the firing folds with them where one may write anything
# (lib/module-fold.nix). Apart from the fold: a process in which no module can write loads this alone.
{
  prelude,
  kindOf,
  hasClassContent,
  keyLawsOf,
  aspectSubmoduleAt,
  mintAspectId,
  # the names of the options every aspect has
  structural,
  # how deep a value may nest before it is taken to hold itself
  identityDepth,
}:
let
  typeOf = v: if builtins.isAttrs v then v._type or null else null;

  # ── what the modules can write, read from their keys ──
  isFunctionModule = m: builtins.isFunction m || builtins.isAttrs m && m ? __functor;
  guardReturned =
    loc:
    "gen-aspects: aspect `${prelude.concatStringsSep "." loc}`: a module function of this aspect returns a guard. A function of the module arguments is a definition that always holds, so it can't be one that a guard decides. Write the guard as a definition of its own, `guard <condition> { … }`, or write a context function, `{ host, ... }: { … }`.";
  # The module function `f` as it is mounted for an aspect: `visible` is what it reads of its aspect, `returned` what becomes
  # of each set of definitions it returns. The loader hands a function on as an import of its own (gen-rules), so what it
  # imports in place is taken alike.
  applied =
    {
      visible,
      returned,
      loc,
    }:
    let
      # A guard says whether a definition is there, and one of the module arguments always is.
      definition =
        v:
        if builtins.isAttrs v && (v.__guard or false) == true then
          throw (guardReturned loc)
        else if typeOf v == "merge" then
          v // { contents = map definition v.contents; }
        else if typeOf v == "if" || typeOf v == "override" || typeOf v == "order" then
          v // { content = definition v.content; }
        else
          v;
      result =
        m:
        if isFunctionModule m then
          reading m
        else if !(builtins.isAttrs m) then
          m
        else if m ? config || m ? options || m ? imports then
          m
          // {
            ${if m ? config then "config" else null} = returned (definition m.config);
            ${if m ? imports then "imports" else null} = map result m.imports;
          }
        else
          returned (definition m);
      reading = f: {
        __functionArgs = prelude.functionArgs f;
        __functor =
          _: args:
          result (
            f (
              args
              // builtins.mapAttrs (_: visible) (
                builtins.intersectAttrs {
                  config = null;
                  aspect = null;
                } args
              )
            )
          );
      };
    in
    reading;
  inert =
    classKeys: m:
    builtins.isAttrs m
    && !(m ? __functor)
    && builtins.all (k: k == "key" || k == "_file" || k == "options" || k == "imports") (
      builtins.attrNames m
    )
    && builtins.isAttrs (m.options or { })
    && builtins.all (k: !(k == "includes" || k == "_module" || builtins.elem k classKeys)) (
      builtins.attrNames (m.options or { })
    )
    && builtins.isList (m.imports or [ ])
    && builtins.all (inert classKeys) (m.imports or [ ]);
  # A function is asked for its keys with arguments that refuse to be read, `config` among them. What cannot be told
  # so is taken to write anything.
  resultOf =
    m:
    let
      r = if builtins.isFunction m then m unread else m.__functor m unread;
      unread = prelude.genAttrs (
        [
          "config"
          "options"
          "name"
          "aspect"
          "_prefix"
        ]
        ++ builtins.attrNames (prelude.functionArgs m)
      ) (_: throw "gen-aspects: unread");
    in
    if isFunctionModule r then resultOf r else r;
  sayings =
    m:
    if isFunctionModule m then
      sayings (resultOf m)
    else if builtins.isPath m then
      sayings (import m)
    else if typeOf m == null && builtins.isAttrs m && (m ? imports || m ? config) then
      [
        (m.config or (removeAttrs m [
          "_file"
          "imports"
          "key"
        ])
        )
      ]
      ++ builtins.concatMap sayings (m.imports or [ ])
    else
      [ m ];
  asks =
    m:
    !(builtins.isAttrs m) || m ? __functor || builtins.any asks (m.imports or [ ] ++ m.require or [ ]);
  # a module and all it imports, as attribute sets
  spread =
    m:
    let
      r = if isFunctionModule m then resultOf m else m;
    in
    if !(builtins.isAttrs r) || r ? _type then
      throw "gen-aspects: unread"
    else
      [ r ] ++ builtins.concatMap spread ((r.imports or [ ]) ++ (r.require or [ ]));
  keysIn =
    v:
    if typeOf v == "merge" then
      builtins.concatMap keysIn v.contents
    else if typeOf v == "if" || typeOf v == "override" || typeOf v == "order" then
      keysIn v.content
    else if typeOf v != null then
      throw "gen-aspects: unread"
    else
      builtins.attrNames v;
  writtenBy =
    m:
    if m ? config || m ? options then
      keysIn (m.config or { })
    else
      builtins.attrNames (
        removeAttrs m [
          "_file"
          "key"
          "imports"
          "require"
          "disabledModules"
          "freeformType"
          "meta"
        ]
      );

  # `{ active; places; writes; listens; typeAt; kindAt; addressOf; }` of one construction: whether a module may write anything; whether one may write
  # `includes` or a nested key, so that the places of an aspect's list are known only once it is folded; and the aspect
  # type at a position. Built once per `cnf`. null where no module can write, unless that is for the schema to say,
  # which is not read before an aspect is.
  of = cnf: make false cnf;
  # The account of an aspect among whose definitions beside a guard are module functions (`functions`, `{ file; value; }`):
  # they may write as a module may, and ask as one. They are no modules of the aspects in its list, so they stand in
  # its record beside the account (lib/types.nix `mkGuardCarrier`).
  withFunctions =
    cnf: vocab: functions:
    let
      base = if vocab.modules == null then make true cnf else vocab.modules;
      keys = keysOf vocab.declared (map (d: d.value) functions);
    in
    base
    // {
      active = true;
      listens = true;
      writes = k: !keys.success || builtins.elem k keys.value.touched || base.writes k;
      places = !keys.success || keys.value.places || base.places;
    };
  # The options of an aspect that are plain: its `own` and those that the aspect modules of `cnf` and its facets' modules
  # declare, read from the modules as they stand. A module may declare one of its own again. Where one does not say
  # without its arguments what it declares, none of theirs is known.
  declaredOptions =
    cnf:
    let
      modules = modulesOf cnf;
      declared = builtins.tryEval (
        let
          all = builtins.concatMap spread modules;
          options = builtins.zipAttrsWith (_: os: os) (map (m: m.options or { }) all);
        in
        builtins.seq options (builtins.attrNames options)
      );
    in
    if modules != [ ] && declared.success then declared.value else [ ];
  plainOptions =
    own: cnf:
    let
      modules = modulesOf cnf;
      declared = builtins.tryEval (
        let
          all = builtins.concatMap spread modules;
          options = builtins.zipAttrsWith (_: os: os) (map (m: m.options or { }) all);
        in
        builtins.seq options options
      );
    in
    if modules != [ ] && declared.success then
      builtins.filter (k: !(declared.value ? ${k})) own
      ++ (import ./plain-options.nix).plainIn (
        removeAttrs declared.value (builtins.filter (k: !(builtins.elem k own)) structural)
      )
    else
      own;
  modulesOf =
    cnf:
    cnf.aspectModules
    ++ map (e: e.module) (
      builtins.filter (e: builtins.isAttrs e && (e.category or null) == "facet" && e ? module) (
        builtins.attrValues cnf.keySemantics
      )
    );
  # every key that the modules `all` write or declare, and whether one is `includes` or a nested key, beside the `names` that
  # an aspect has without them
  keysOf =
    names: all:
    builtins.tryEval (
      let
        modules = builtins.concatMap spread all;
        declared = builtins.concatMap (m: builtins.attrNames (m.options or { })) modules;
        touched = builtins.concatMap writtenBy modules ++ declared;
        known = names ++ [ "_module" ] ++ declared;
      in
      builtins.deepSeq touched {
        inherit touched;
        places = builtins.any (k: k == "includes" || !(builtins.elem k known)) touched;
      }
    );
  make =
    always: cnf0:
    let
      cnf = cnf0 // {
        __modules = self;
      };
      laws = keyLawsOf cnf0;
      entries = builtins.filter builtins.isAttrs (builtins.attrValues cnf.keySemantics);
      classKeys = builtins.filter (k: (cnf.keySemantics.${k}.category or null) == "class") (
        builtins.attrNames cnf.keySemantics
      );
      own =
        cnf.aspectModules
        ++ map (e: e.module) (builtins.filter (e: (e.category or null) == "facet" && e ? module) entries);
      ownInert = builtins.all (inert classKeys) own;
      all = own ++ prelude.optional (cnf.schemaDefs != null) cnf.schemaDefs.module;
      keys = keysOf (structural ++ builtins.attrNames cnf.keySemantics) all;
      element = aspectSubmoduleAt laws cnf null;
      self = if ownInert && cnf0.schemaDefs == null then null else account;
      account = {
        active = !ownInert || !(inert classKeys cnf.schemaDefs.module);
        places = !keys.success || keys.value.places;
        # whether a module may write `k`
        writes = k: !keys.success || builtins.elem k keys.value.touched;
        extensible = cnf.schemaDefs != null;
        # what the module function `f` and its imports say without their arguments, one value under `mkMerge`; null where `f`
        # is no module function of this construction
        saidBy =
          f:
          if (import ./can-take.nix { inherit prelude; }).upTo cnf.moduleArgs f then
            {
              _type = "merge";
              contents = sayings f;
            }
          else
            null;
        inherit identityDepth;
        # whether one is a function, which may ask what the aspect says
        listens = builtins.any asks all;
        # what each key of an aspect is, at a position. A function: a record repeats no name of a class as data, so one
        # who renames a class in a tree has nothing of it to find here.
        kindAt =
          vocab:
          kindOf {
            keyLaws = laws;
            inherit (vocab) classKeys declared;
          };
        # the id of the aspect declared at a path of this tree, or of the origin that a `keyRef` names
        addressOf = ref: mintAspectId (ref.origin or cnf.providerPrefix) { meta.loc = ref.path; };
        # a guard below an undeclared key stands at a position of its own
        typeAt =
          vocab:
          if vocab.nesting == null && vocab.closedKeys == cnf.closedKeys then
            element
          else
            aspectSubmoduleAt laws (cnf // { inherit (vocab) closedKeys; }) vocab.nesting;
      };
    in
    if always then account else self;
in
{
  # `hasClassContent` for the fold (lib/module-fold.nix), which is handed this record
  inherit
    of
    withFunctions
    applied
    guardReturned
    hasClassContent
    plainOptions
    declaredOptions
    ;
  # The account a record carries, null where none of its modules can write anything. A function written at a class key is
  # a part of its aspect, so no module is for it.
  accountOf =
    v:
    if
      (v.meta.vocab.modules.active or v.__keys.vocab.modules.active or false) && !(v ? writtenAtClassKey)
    then
      v.meta.vocab.modules or v.__keys.vocab.modules
    else
      null;
  vocabOf = v: v.meta.vocab or v.__keys.vocab;
}
