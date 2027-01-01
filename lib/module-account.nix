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
}:
let
  typeOf = v: if builtins.isAttrs v then v._type or null else null;

  # ── what the modules can write, read from their keys ──
  isFunctionModule = m: builtins.isFunction m || builtins.isAttrs m && m ? __functor;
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
  of =
    cnf0:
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
      # every key that a module writes or declares
      keys = builtins.tryEval (
        let
          modules = builtins.concatMap spread all;
          declared = builtins.concatMap (m: builtins.attrNames (m.options or { })) modules;
          touched = builtins.concatMap writtenBy modules ++ declared;
          known = structural ++ builtins.attrNames cnf.keySemantics ++ [ "_module" ] ++ declared;
        in
        builtins.deepSeq touched {
          inherit touched;
          places = builtins.any (k: k == "includes" || !(builtins.elem k known)) touched;
        }
      );
      element = aspectSubmoduleAt laws cnf null;
      self = if ownInert && cnf0.schemaDefs == null then null else account;
      account = {
        active = !ownInert || !(inert classKeys cnf.schemaDefs.module);
        places = !keys.success || keys.value.places;
        # whether a module may write `k`
        writes = k: !keys.success || builtins.elem k keys.value.touched;
        extensible = cnf.schemaDefs != null;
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
    self;
in
{
  # `hasClassContent` for the fold (lib/module-fold.nix), which is handed this record
  inherit of hasClassContent;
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
