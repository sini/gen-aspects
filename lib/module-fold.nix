# WHAT AN ASPECT'S MODULES SAY HOLDS FOR EVERY INSTANCE OF IT. A plain aspect mounts them in its submodule (lib/types.nix
# `aspectSubmoduleAt`): the aspect modules, each facet entry's `module` and the schema's definitions module. A guard
# record is no submodule, so the definitions that fired are folded here by that same submodule, once, in the order they
# were written, with their files and priorities. A record carries the type's own account of its
# modules (`of`) in the vocabulary it was checked under; where none may write anything, the firing keeps its own law
# (lib/content-law.nix).
{
  prelude,
  merge,
  kindOf,
  hasClassContent,
  keyLawsOf,
  aspectSubmoduleAt,
  # the names of the options every aspect has
  structural,
}:
let
  classFunctions = import ./class-functions.nix { inherit prelude merge; };
  typeOf = v: if builtins.isAttrs v then v._type or null else null;
  isGuard = e: (e.__guard or false) == true;
  isTyped = e: e ? id_hash && e ? key;
  plainSet =
    v: builtins.isAttrs v && !(v ? _type) && !(v ? __functor) && !(isGuard v) && !(isTyped v);
  # `f` at each list a value of `includes` holds, under its properties
  overLists =
    f: v:
    if builtins.isList v then
      f v
    else if typeOf v == "merge" then
      v // { contents = map (overLists f) v.contents; }
    else if typeOf v == "if" || typeOf v == "override" || typeOf v == "order" then
      v // { content = overLists f v.content; }
    else
      v;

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

  # `{ active; places; listens; typeAt; kindAt; }` of one construction: whether a module may write anything; whether one may write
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
      places = builtins.tryEval (
        let
          modules = builtins.concatMap spread all;
          declared =
            structural
            ++ builtins.attrNames cnf.keySemantics
            ++ [ "_module" ]
            ++ builtins.concatMap (m: builtins.attrNames (m.options or { })) modules;
        in
        builtins.any (m: m ? options.includes) modules
        || builtins.any (k: k == "includes" || !(builtins.elem k declared)) (
          builtins.concatMap writtenBy modules
        )
      );
      element = aspectSubmoduleAt laws cnf null;
      self = if ownInert && cnf0.schemaDefs == null then null else account;
      account = {
        active = !ownInert || !(inert classKeys cnf.schemaDefs.module);
        places = !places.success || places.value;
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

  # ── the fold ──
  # An element that was placed or judged before (a typed aspect, a guard, one of this library's own elements, what a
  # function written at a class key fired to) keeps its place and is no element for the type: it is handed through whole.
  held = e: {
    __includeElement = true;
    fired = e;
  };
  isHeld = e: builtins.isAttrs e && e ? fired && (e.__includeElement or false) == true && !(e ? tag);
  hold = map (
    e:
    if !(builtins.isAttrs e) then
      e
    else if isTyped e || isGuard e || classFunctions.classOf e != null || e ? __includeElement then
      held e
    else if plainSet e && e ? includes then
      e // { includes = overLists hold e.includes; }
    else
      e
  );
  unlifted =
    e:
    if builtins.isAttrs e && e ? __lifted then
      removeAttrs e [
        "__lifted"
        "writtenAlone"
      ]
    else
      e;
  # A child that was typed here has its place under the instance, as an element of a fired body has: it is keyed by the
  # relation, never by a position of this fold. One with a name is keyed by where its name is written.
  release =
    e:
    if isHeld e then
      unlifted e.fired
    # one that a module writes here is no declaration of the tree: it is what a guard in a fired body is
    else if
      builtins.isAttrs e && isGuard e && builtins.elem "includes" (builtins.tail (e.meta.loc or [ "" ]))
    then
      removeAttrs e [ "meta" ]
    else if
      builtins.isAttrs e
      && isTyped e
      && !(isGuard e)
      && builtins.elem "includes" (builtins.tail (e.meta.loc or [ "" ]))
    then
      if e.meta ? sighting then
        e // { includes = map release e.includes; }
      else
        removeAttrs e [
          "id_hash"
          "key"
          "name"
        ]
        // {
          meta = removeAttrs e.meta [ "loc" ];
          includes = map release e.includes;
        }
    else
      e;
  # the definitions' nested keys hold lists of the same kind
  nestedHold =
    kind: v:
    if plainSet v then
      builtins.mapAttrs (
        k: x:
        if k == "includes" then
          overLists hold x
        else if kind k == "nested" then
          nestedUnder kind x
        else
          x
      ) v
    else
      v;
  nestedUnder =
    kind: v:
    if typeOf v == "merge" then
      v // { contents = map (nestedUnder kind) v.contents; }
    else if typeOf v == "if" || typeOf v == "override" || typeOf v == "order" then
      v // { content = nestedUnder kind v.content; }
    else
      nestedHold kind v;
  nestedRelease =
    kind: v:
    if builtins.isAttrs v && isTyped v && !(isGuard v) then
      builtins.mapAttrs (
        k: x:
        if k == "includes" then
          map (e: if isHeld e then unlifted e.fired else e) x
        else if kind k == "nested" then
          nestedRelease kind x
        else
          x
      ) v
    else
      v;

  refusal =
    loc: k:
    throw "gen-aspects: aspect `${prelude.concatStringsSep "." loc}`: a module mounted into every aspect would write something else at `${k}' given what another definition of this aspect says. That definition is a function for an entity below this scope, so it stands in an instance of its own there, and the module writes once, at this scope, without it. Say what the module reads in a definition that holds at this scope, or make an aspect of the function and include that by name.";

  # `m`, each part of it refused where it is read if `o` has something else there. Nothing else is opened.
  same = {
    __same = true;
  };
  isSame = v: builtins.isAttrs v && v ? __same;
  sameLeaves =
    v:
    if builtins.isList v then
      map (_: held same) v
    else if typeOf v == "merge" then
      v // { contents = map sameLeaves v.contents; }
    else if typeOf v == "if" || typeOf v == "override" || typeOf v == "order" then
      v // { content = sameLeaves v.content; }
    else
      same;
  agreed =
    refused: m: o:
    if isSame o || isHeld o && isSame o.fired then
      m
    else if builtins.isAttrs m && builtins.isAttrs o then
      if (m.type or null) == "derivation" && m ? outPath then
        if (o.outPath or null) == m.outPath then m else refused
      else if builtins.attrNames m == builtins.attrNames o then
        builtins.mapAttrs (k: x: agreed refused x o.${k}) m
      else
        refused
    else if builtins.isList m && builtins.isList o then
      if builtins.length m == builtins.length o then
        prelude.imap0 (i: x: agreed refused x (builtins.elemAt o i)) m
      else
        refused
    else if builtins.isFunction m && builtins.isFunction o then
      let
        applied = x: agreed refused (m x) (o x);
      in
      if builtins.functionArgs m == { } then
        applied
      else
        {
          __functor = _: applied;
          __functionArgs = builtins.functionArgs m;
        }
    else if m == o then
      m
    else
      refused;

  # `{ entry; rankOf; lifted; }`: the aspect as its modules and the definitions `defs` (`{ file; value; }`, as written)
  # make it. `rankOf k` is the priority at which `k` is defined, null where nobody defines it; `lifted` the class key of
  # each element of the list that a function at a class key fired to. `beside`: what definitions of this aspect that
  # stand in instances below the scope say. The modules see none of it, and a module that reads a key where that would
  # differ is refused at the read.
  fold =
    {
      modules,
      vocab,
      meta,
      loc,
      beside,
    }:
    defs:
    let
      type = modules.typeAt vocab;
      kind = modules.kindAt vocab;
      # an aspect's record publishes a key that its reader imports as the modules that set it, one placed in a list as
      # it is written
      asModules = meta ? keyLaws;
      said = map (d: d.value) defs;
      # the lists, each with the elements of functions at a class key where the strongest one stands
      lists = classFunctions.apart said;
      given = prelude.imap0 (
        i: d:
        let
          list = builtins.elemAt lists.at i;
        in
        d
        // {
          value = nestedHold kind (removeAttrs d.value [ "includes" ]) // {
            ${if list == null then null else "includes"} = overLists hold list;
          };
        }
      ) defs;
      # The aspect's own submodule, evaluated at its place as its type evaluates it. Its options say who defined what.
      # An element's stamp is written by its include member, so a guard at such a place states its own.
      base = type.getSubModules ++ [
        {
          config = {
            _module.args.name = prelude.last loc;
            ${if builtins.elem "includes" (builtins.tail loc) then "meta" else null} = {
              inherit loc;
            };
          };
        }
      ];
      plain = merge.evalModuleTree { prefix = loc; } (base ++ map type.nests.entry given);
      inherit (plain) options;

      # ── what the definitions below would change ──
      # The aspect as the modules have it here, and as they would have it with what the definitions below say, all but the
      # key that is read. Where the two differ in what is read, the read is refused; what is not read is not compared.
      # A module that asks whether a class or the list has content is answered for all the definitions; one that opens
      # them sees this scope's alone.
      below = builtins.filter builtins.isAttrs beside;
      belowKeys = builtins.attrNames (builtins.foldl' (acc: v: acc // v) { } below);
      isImported = k: kind k == "module";
      withBelow =
        k:
        merge.evalModuleTree { prefix = loc; } (
          base
          ++ map type.nests.entry (
            if k == "includes" || kind k == "class" then
              map (
                d:
                if d.value ? ${k} then
                  d
                  // {
                    value = d.value // {
                      ${k} = sameLeaves d.value.${k};
                    };
                  }
                else
                  d
              ) given
            else
              given
          )
          ++ map (v: {
            _file = "<gen-aspects>";
            # an entry holds a key that a reader imports as the modules that set it
            imports = builtins.concatMap (x: if x == k then [ ] else v.${x}.imports or [ ]) (
              builtins.filter isImported (builtins.attrNames v)
            );
            config = prelude.filterAttrs (_: x: x != null) (
              builtins.mapAttrs (
                x: y:
                if x == "includes" then
                  (if classFunctions.ranksAList y then merge.mkOverride 1499 [ (held { }) ] else null)
                else if kind x == "class" then
                  (if hasClassContent y then merge.mkOverride 1499 same else null)
                else
                  y
              ) (prelude.filterAttrs (x: _: x != k && !(isImported x)) v)
            );
          }) below
        );
      at =
        k:
        if builtins.all (x: x == k) belowKeys then
          plain.config.${k}
        else
          agreed (refusal loc k) plain.config.${k} (withBelow k).config.${k};

      # Whether anybody defines `k`; an option's own default is no definition.
      stated = r: k: r.options.${k}.isDefined && !(r.provenance.${k}.defaulted or false);
      rankOf =
        k:
        if (options.${k}._type or null) == "option" && stated plain k then
          options.${k}.highestPrio
        else
          null;
      # Elements of functions at a class key do not lose with a list (lib/class-functions.nix): where a module's list is
      # the stronger one they follow it. One yields where its class key is forced.
      forced = k: classFunctions.isForced (rankOf k);
      survivors = builtins.filter (e: !(forced (classFunctions.classOf e))) lists.lifted;
      listLost =
        lists.lifted != [ ]
        && (
          lists.alone
          || (
            let
              p = rankOf "includes";
            in
            p != null && p < lists.rank
          )
        );
      includes =
        let
          l = at "includes";
        in
        if listLost then
          l ++ map held survivors
        else if lists.lifted == [ ] then
          l
        else
          map (
            e:
            if
              isHeld e && classFunctions.classOf e.fired != null && forced (classFunctions.classOf e.fired)
            then
              { }
            else
              e
          ) l;
      # A key whose option the reader declares, or that is read by importing it, keeps the form the firing publishes
      # (README, "Consume a typed channel or facet at its option"). What a module sets beside it may not differ for the
      # definitions below either.
      option =
        k:
        let
          o = options.${k};
          w = withBelow k;
        in
        if builtins.all (x: x == k) belowKeys then
          o // { stated = stated plain k; }
        else
          o
          // {
            stated = agreed (refusal loc k) (stated plain k) (stated w k);
            definitionsWithLocations =
              agreed (refusal loc k) o.definitionsWithLocations
                w.options.${k}.definitionsWithLocations;
          };
      published =
        k:
        let
          o = option k;
          ds = o.definitionsWithLocations;
          ranked = v: if o.highestPrio == 100 then v else merge.mkOverride o.highestPrio v;
        in
        if kind k == "typed" then
          if !o.stated then
            merge.mkMerge [ ]
          else if builtins.length ds == 1 then
            ranked (builtins.head ds).value
          else
            ranked (merge.mkMerge (map (d: merge.mkDefinition { inherit (d) file value; }) ds))
        else if asModules then
          {
            imports = map (d: {
              _file = d.file;
              config.${k} = ranked d.value;
            }) (if o.stated then ds else [ ]);
          }
        else if o.stated && builtins.length ds == 1 then
          ranked (builtins.head ds).value
        else
          at k;
      entry =
        builtins.mapAttrs
          (
            k: x:
            if k == "includes" then
              map release includes
            else if k == "meta" && !asModules then
              removeAttrs x [
                "loc"
                "aspect-chain"
                "_module"
              ]
            else if k == "meta" then
              {
                imports = [
                  {
                    _file = meta.file or "<unknown>";
                    config.meta = removeAttrs x [
                      "loc"
                      "aspect-chain"
                      "_module"
                    ];
                  }
                ];
              }
            else
              let
                kd = kind k;
              in
              if kd == "typed" || kd == "module" then
                published k
              else if kd == "nested" then
                nestedRelease kind (at k)
              else
                at k
          )
          (
            removeAttrs plain.config [
              "_module"
              "key"
              "id_hash"
            ]
          );
    in
    {
      inherit entry rankOf;
      lifted = map (e: if isHeld e then classFunctions.classOf e.fired else null) includes;
    };
in
{
  inherit of fold;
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
