# Guard-function defunctionalization — closed predicate vocabulary + global applyGuard.
# Theory: Reynolds 1972 "Elimination of Higher-Order Functions" (md:718; FUNVAL->ENV->CONT at
# md:874/1318) as formalized by Danvy & Nielsen 2001 (obligations O1-O7). A guard = predicate +
# body; the predicate is pure first-order data, so identity (identity.nix guardKey) never hashes a
# closure. A context closure crosses the gen-rules door, never this one (den-hoag-lwbb1 stage 2b).
{
  prelude,
  cnfDoor,
  merge,
  T,
  GT,
  classContentType,
  kindOf,
  oneAt,
  orEmpty,
  mintAspectId,
  moduleAccount,
}:
let
  tm = T.term;

  # The condition vocabulary (design Section 3): constructors emitting terms of the one algebra.
  # `class` and `tagEq` read this library's own context fields and lower to the core `eq`.
  pred = {
    class = v: tm.eq [ "class" ] v;
    tagEq = k: v: tm.eq [ "tags" k ] v;
    inherit (tm)
      eq
      has
      all
      any
      always
      not
      ;
  };

  # A guard is a condition term and a body (design Section 3). The body is a term or first-order data,
  # lifted to its term where the guard meets its `cnf` (lib/guard-term.nix `checkGuard`).
  guard = condition: body: {
    __guard = true;
    inherit condition body;
  };

  # THE FIRING RECORD (den-hoag-7gp66 P2 L5): `applyGuardWith` / `applyGuardScoped` take `{ context;
  # sources; scope; }`, three configuration operands with no natural order, as one keyed open record
  # (R5: a missing field refused by name at its application, an extra one admitted), then the guard,
  # the subject, last. The spec is bound once; the library's own firing (`instanceOf`, `applyGuard`)
  # calls the unchecked core.
  firingRecord = prelude.door {
    name = "gen-aspects.applyGuardWith";
    required = [
      "context"
      "sources"
      "scope"
    ];
    open = true;
  };

  classFunctions = import ./class-functions.nix { inherit prelude merge; };
  contentLaw = import ./content-law.nix {
    inherit
      prelude
      merge
      classContentType
      kindOf
      orEmpty
      mintAspectId
      ;
    # Guarded definitions of one key follow the key laws of unguarded ones: the aspect type joins two lists at an
    # undeclared key (gen-merge `mergeDefaultOption`), so a list that fires joins as it does with no guard there. What
    # is not all lists is `anything`'s to merge or to refuse.
    leaf =
      let
        isListDef = d: builtins.isList d.value;
      in
      loc: defs:
      if builtins.all isListDef defs then
        builtins.concatMap (d: d.value) defs
      else
        merge.types.anything.merge loc defs;
  };

  moduleFold = import ./module-fold.nix {
    inherit prelude merge;
    inherit (moduleAccount) hasClassContent applied;
  };

  # The vocabulary over a CONSTRUCTED `cnf`, unchecked: `mkGuardVocab` is it behind the `cnf` door,
  # and `instanceOf` reads its core from it directly.
  guardVocabOf =
    cnf:
    let
      at = loc: "aspect `${prelude.concatStringsSep "." loc}`";
      checked = loc: GT.checkGuardIn null loc cnf (at loc);
      fireAt =
        args: loc: g:
        GT.fireScoped cnf (at loc) args (checked loc g);
      fires = ctx: g: GT.decide cnf null ctx (checked (g.meta.loc or [ "<guard>" ]) g) == true;
      # Multi-def guard carrier discharge (den-hoag-sezf Arm B): one fragment per definition. A record
      # fragment is a first-order guard, fired as one; an unconditional fragment always survives.
      dischargeFragment =
        takes: args: loc: f:
        if f.kind == "record" then
          GT.fireScopedTaking cnf (at loc) takes args (checked loc f.guard)
        else
          {
            # the module functions of the aspect say nothing here: they are mounted in its fold (lib/types.nix `standingFor`)
            value = f.fires or f.body;
            inherit (args) scope;
          };
      # `{ value; scope; }`: the firing's value, and its instantiation scope (lib/guard-term.nix
      # `fireScoped`), a carrier's the union of its surviving fragments' scopes. Their keys are nested
      # identifiers, which name the registration and the position, so two fragments share a key only
      # where they share the closure. `ranked`: a carrier's record also carries `ranks`, which only the
      # instance relation reads (`applyGuardScopedCore`); a record that will not be ranked has no such
      # attribute, so firing it allocates nothing for it.
      applyGuardIn =
        ranked: args: g:
        # THE QUESTION, whether what an aspect says stands, is asked by who reads its content.
        # A carrier the walk handed out (lib/walk.nix) carries it (`__judged`, null or throws: lib/types.nix `judgePlain`), and
        # the fold of its module functions says it of them (`judged`: true, or the refusal; lib/module-fold.nix). A firing for one context is read where it is
        # fired. An instance of the relation is fired also for what it leads to, by who reads any other instance, so it hands
        # the question on, and the relation asks it in the one place where it gives an entry out (lib/instance.nix `vertices`).
        # An edited one is refused wherever it is fired: its edit took the place of what it says (lib/types.nix `editedGuardWith`).
        assert
          args ? instance || !(g ? __judgeOnFire || g.__edits or [ ] != [ ]) || g.__judged or null == null;
        if g ? fragments then
          let
            loc = g.meta.loc or [ "<guard-carrier>" ];
            files = g.meta.files or (map (_: null) g.fragments);
            # The carrier instance's formals: the union over its record fragments (`lib/instance.nix`).
            takes = prelude.unique (
              builtins.concatMap (f: GT.instanceTakes cnf args.context (checked loc f.guard)) (
                builtins.filter (f: f.kind == "record") g.fragments
              )
            );
            fired = prelude.genList (i: {
              r = dischargeFragment takes args loc (builtins.elemAt g.fragments i);
              file = builtins.elemAt files i;
            }) (builtins.length g.fragments);
            kept = builtins.filter (x: x.r.value != null) fired;
            # Of each element of the merged `includes`, the class key it was written at, null for one of the list; null for
            # all where none was. Asked where definitions compete for it (`ranks`).
            lifted =
              if !(builtins.any classFunctions.holdsLifted kept) then
                null
              else
                let
                  ds = builtins.concatMap (
                    x:
                    prelude.optional (builtins.isAttrs x.r.value && x.r.value ? includes) {
                      file = if x.file != null then x.file else g.meta.file or "<unknown>";
                      value = x.r.value.includes;
                    }
                  ) kept;
                in
                map classFunctions.classOf (
                  classFunctions.marked (builtins.filter (d: builtins.isAttrs d.value) (map (x: x.r) kept)) (
                    loc ++ [ "includes" ]
                  ) (merge.types.listOf merge.types.raw) ds
                );
          in
          {
            value =
              if kept == [ ] then
                null
              else
                # The position's declared law (`contentLaw`), not a pre-merge of the content: a conflicting
                # scalar is still refused by name (ADR-0025 item 1), and `mergeDefaultOption`'s `//`, which
                # drops a definition's keys without a message, is never used (den-hoag-ywlww).
                #
                # Each key's definitions take gen-merge's spine, so a property marker a raw fragment holds at
                # a nested key is discharged at fire time, where a fired record's content can meet its
                # priority. So is the coerced fragment's: its typed body keeps, at each nested key and at
                # each declared `includes`, the priority that selected its winners (gen-merge
                # `partialAttrsOf`, den-hoag-fjdnf; `partialSubmodule`, den-hoag-5ov3p), and an `includes`
                # nobody wrote is its declared default at `mkOptionDefault`, so the typed half, the
                # remainders and the fired content meet in one priority pass, as T4's definitions do; one
                # survivor takes the law as several do, because the law is not the identity on one
                # definition. Each survivor keeps its fragment's defining file (`meta.files`). The key set
                # is strict and each key's value a thunk, but reading one class key has been measured to force
                # a sibling that throws at WHNF at ANY key (a known gap, unmoved from main).
                (args.law or contentLaw) (g.meta or { }) loc (
                  prelude.reverseList (
                    map (x: {
                      file = if x.file != null then x.file else g.meta.file or "<unknown>";
                      value = x.r.value;
                    }) kept
                  )
                );
            scope = builtins.foldl' (acc: x: acc // x.r.scope) args.scope kept;
            # the carrier itself, which carries its question
            ${if g ? __judgeOnFire && args ? instance then "asks" else null} = g;
            ${if args ? instance then "project" else null} =
              state:
              let
                selected = map (
                  x:
                  x
                  // {
                    r = if x.r.keyed or false then x.r.project state else x.r;
                  }
                ) kept;
              in
              {
                value = (args.law or contentLaw) (g.meta or { }) loc (
                  prelude.reverseList (
                    map (x: {
                      file = if x.file != null then x.file else g.meta.file or "<unknown>";
                      value = x.r.value;
                    }) selected
                  )
                );
                scope = builtins.foldl' (acc: x: acc // x.r.scope) args.scope selected;
              };
            ${if args ? instance then "keyed" else null} = builtins.any (x: x.r.keyed or false) kept;
            # The priority under which this instance defines `k`, null where it does not: the other
            # definitions of the aspect, which stand in instances of their own, are ranked against
            # it (lib/instance.nix `rivals`). Asked of `null`, it says what of the merged `includes` is in no such contest
            # (`lifted`).
            ${if ranked then "ranks" else null} =
              k:
              if k == null then
                lifted
              else
                # A key the definition wrote, an empty `includes` at any priority included, is a definition; one it did not
                # write is absent, since gen-rules' door forges no `includes` (den-hoag-7z9yc (d)), and an empty `mkMerge`
                # ranks as none.
                builtins.foldl' (acc: x: classFunctions.strongerOf acc (classFunctions.rankIn k x.r)) null kept;
          }
        else if (g.__guard or false) == true then
          let
            r = fireAt args (g.meta.loc or [ "<guard>" ]) g;
          in
          if (g.meta or { }) ? keyLaws && r.value != null then
            r
            // {
              value = g.__served.placed or (oneAt g.meta r.value);
              ${if r ? project then "project" else null} =
                state:
                let
                  x = r.project state;
                in
                x // { value = g.__served.placed or (oneAt g.meta x.value); };
            }
          else
            r
        # A context closure has no arm here (den-hoag-lwbb1 stage 2b): it crosses the gen-rules door.
        else if prelude.isFunction g then
          throw "gen-aspects.guard: applyGuard: a context closure was handed where a guard record belongs. gen-aspects holds first-order guards only; a closure crosses the gen-rules door. Declare the aspect through the framework's surface, or write it as a guard term (`guard (pred.has <coordinate>) <body>`)."
        else
          throw "gen-aspects.guard: applyGuard: not a guard record";
      # THE ONE PLACE WHERE WHAT FIRED MEETS THE ASPECT'S MODULES, for a record whose modules may write something: it carries
      # the type's own account of them (lib/module-account.nix). The definitions that survived admission are
      # folded by the aspect's own submodule, which mounts the modules, in the order they were written and with their
      # files and priorities; that fold stands for the position's law. With no survivor there is no aspect: the value is
      # null. A function written at a class key is a part of its aspect and carries no such account.
      foldedIn =
        ranked: args: g:
        let
          # A body that is no attribute set, or that is an aspect of its own, is handed on as it is.
          foldable =
            d: builtins.isAttrs d.value && !(d.value ? _type) && !(d.value ? id_hash && d.value ? key);
          asDefinition =
            v:
            removeAttrs v [
              "key"
              "id_hash"
            ]
            // {
              ${if v ? meta then "meta" else null} = removeAttrs v.meta [
                "loc"
                "aspect-chain"
                "__typed"
                "sighting"
              ];
            };
          at' = g.meta.loc or [ "<guard>" ];
          foldOf =
            loc:
            moduleFold.fold {
              modules = moduleAccount.accountOf g;
              vocab = moduleAccount.vocabOf g;
              meta = g.meta or { };
              beside = g.__beside or [ ];
              inherit loc;
            };
          # stands for `contentLaw`, which takes the last definition first
          law =
            meta: loc: defs:
            let
              said = contentLaw meta loc defs;
            in
            if builtins.all foldable defs then
              foldOf loc (prelude.reverseList defs) // { inherit said; }
            # Beside other definitions an aspect written by its value is one of this aspect's, without what its own type said of
            # its identity. Alone it is the aspect it was.
            else if
              builtins.length defs != 1 && builtins.all (d: builtins.isAttrs d.value && !(d.value ? _type)) defs
            then
              foldOf loc (
                prelude.reverseList (map (d: if foldable d then d else d // { value = asDefinition d.value; }) defs)
              )
              // {
                inherit said;
              }
            else
              {
                entry = said;
                inherit said;
              };
          one =
            value:
            law (g.meta or { }) at' [
              {
                file = g.meta.file or "<unknown>";
                inherit value;
              }
            ];
          spoken = args // {
            inherit law;
            # what a function at a class key fired to is no aspect, at any depth
            markLifted = "deep";
          };
          carrier = g ? fragments;
          # A guard that a module wrote into the list is a part, which the relation decides for each reader. Fired for one
          # context alone, it is decided there.
          decided =
            e:
            if !(builtins.isAttrs e) || e ? id_hash && e ? key then
              e
            else if e ? __part && (e.body.__bodyTerm or null) != "Ref" then
              (
                let
                  holds = GT.decide cnf (args.supplied or null) args.context e.__part.guard;
                in
                if holds == true then
                  (applyGuardScoped (removeAttrs args [ "markLifted" ]) e.__part.guard).value
                else if holds == false then
                  { }
                else
                  e.__part.guard
              )
            else if (e.__guard or false) != true && builtins.isList (e.includes or null) then
              e // { includes = map decided e.includes; }
            else
              e;
          settled = entry: if args ? instance then entry else decided entry;
          fired = if carrier then applyGuardIn ranked spoken g else fireAt spoken at' g;
          foldedOf = x: if carrier then x.value else one x.value;
          whole = foldedOf fired;
        in
        if fired.value == null then
          fired
        else
          fired
          // {
            value =
              assert args ? instance || whole.judged or true;
              settled whole.entry;
            ${if args ? instance && whole ? judged then "judged" else null} = whole.judged;
            # what the definitions say without the modules
            inherit (whole) said;
            ${if fired ? project then "project" else null} =
              state:
              let
                x = fired.project state;
              in
              x // { value = settled (foldedOf x).entry; };
            ${if fired ? ranks && whole ? rankOf then "ranks" else null} =
              k:
              if k != null then
                whole.rankOf k
              else if fired.ranks null == null then
                null
              else
                whole.lifted;
          };
      plainly = applyGuardIn false;
      # The same record by the position's own law, with its definitions as written kept beside (`written`): what an
      # aspect's modules are held against, where its parts stand below a part of its own (`foldedIn`, `beside`).
      writtenIn =
        given: g:
        let
          # a function at a class key is no aspect in any list
          args = given // {
            markLifted = "deep";
          };
          carrier = g ? fragments;
          loc = g.meta.loc or [ "<guard>" ];
          file = g.meta.file or "<unknown>";
          vocab = moduleAccount.vocabOf g;
          fired =
            if carrier then
              applyGuardIn true (
                args
                // {
                  law = meta: loc: defs: {
                    entry = contentLaw meta loc defs;
                    written = prelude.reverseList defs;
                  };
                }
              ) g
            else
              fireAt args loc g;
          # a lone record's fields in the form its firing publishes
          formed = v: if (g.meta or { }) ? keyLaws then g.__served.placed or (oneAt g.meta v) else v;
          # a lone definition's classes and list are resolved as the law resolves those of several
          alone =
            v:
            let
              resolved =
                k: type:
                merge.mergeDefs (loc ++ [ k ]) type [
                  {
                    inherit file;
                    value = v.${k};
                  }
                ];
            in
            v
            // prelude.genAttrs (builtins.filter (k: v ? ${k}) vocab.classKeys) (k: resolved k classContentType)
            // (
              if v ? includes then
                { includes = resolved "includes" (merge.types.listOf merge.types.raw); }
              else
                { }
            );
          # What the modules cut is cut for the whole aspect, its entities' lists included (`__cuts`).
          cut =
            entry:
            if g ? __cuts && builtins.isAttrs entry then
              entry // builtins.mapAttrs (k: cuts: entry.${k} or [ ] ++ cuts) g.__cuts
            else
              entry;
          # An aspect written in the list is one of its own, and the modules are for it.
          finished =
            e:
            let
              entry = cut e;
            in
            if builtins.isAttrs entry && builtins.isList (entry.includes or null) then
              entry
              // {
                includes = moduleFold.children {
                  inherit loc vocab;
                  modules = g.__silent;
                } entry.includes;
              }
            else
              entry;
          foldedOf =
            v:
            if carrier then
              v.entry
            else if builtins.isAttrs v && !(v ? _type) then
              alone (formed v)
            else
              v;
          # A function at a class key is no aspect: its element is marked while the aspects beside it get their modules.
          entryOf =
            v:
            let
              entry = foldedOf v;
              done = finished (
                entry
                // {
                  includes = prelude.imap0 (
                    i: e: if builtins.elemAt marks i == null then e else e // { __lifted = builtins.elemAt marks i; }
                  ) entry.includes;
                }
              );
            in
            if marks == null then
              finished entry
            else
              done // { includes = map classFunctions.unmarked done.includes; };
          raw = fired.value;
          # of each element of the list the class key it was written at, null where none was
          marks =
            if carrier then
              fired.ranks null
            else if builtins.isAttrs raw && classFunctions.holdsLifted { r.value = raw; } then
              map classFunctions.classOf (foldedOf raw).includes
            else
              null;
        in
        if fired.value == null then
          fired
        else
          fired
          // {
            value = entryOf fired.value;
            written =
              if carrier then
                fired.value.written
              else
                [
                  {
                    inherit file;
                    value = raw;
                  }
                ];
            ranks = fired.ranks or (k: if k == null then marks else classFunctions.rankIn k { value = raw; });
            ${if fired ? project then "project" else null} =
              state:
              let
                x = fired.project state;
              in
              x // { value = entryOf x.value; };
          };
      # What the modules write where the aspect stands for several entities and not for the reader (lib/module-fold.nix
      # `place`): nothing is fired, for the entities' own instances were.
      placedIn =
        args: g:
        let
          placed = moduleFold.place {
            modules = moduleAccount.accountOf g;
            vocab = moduleAccount.vocabOf g;
            loc = g.meta.loc or [ "<guard>" ];
            meta = g.meta or { };
          } g.__place;
        in
        {
          value = placed.entry;
          inherit (args) scope;
          ranks = k: if k == null then null else placed.rankOf k;
        };
      applyGuardScoped =
        args: g: (if moduleAccount.accountOf g == null then plainly else foldedIn false) args g;
      applyGuardWithCore =
        args: g:
        (
          (
            if
              (g.meta.vocab.modules.active or g.__keys.vocab.modules.active or false) && !(g ? writtenAtClassKey)
            then
              foldedIn false
            else
              plainly
          )
            args
            g
        ).value;
    in
    {
      applyGuardScopedCore = applyGuardIn true;
      foldGuardScopedCore = foldedIn true;
      writtenGuardScopedCore = writtenIn;
      placedGuardScopedCore = placedIn;
      inherit
        pred
        guard
        fires
        ;
      applyGuardWith = firingRecord (args: applyGuardWithCore args);
      applyGuardScoped = firingRecord (args: applyGuardScoped args);
      vocab = {
        whenClass = name: guard (pred.class name);
        whenTagEq = tag: value: guard (pred.tagEq tag value);
        whenEq = path: value: guard (pred.eq path value);
        whenAll = ps: guard (pred.all ps);
        whenAny = ps: guard (pred.any ps);
        always = body: guard pred.always body;
      };
      # The single firing entry, with no sources: a door node refuses here by name (it fires through
      # `instanceOf` / `instancesFor`, which carry them).
      applyGuard =
        ctx: g:
        applyGuardWithCore {
          context = ctx;
          sources = null;
          scope = { };
        } g;
    };
in
{
  inherit pred guard guardVocabOf;
  mkGuardVocab = cnfDoor prelude "gen-aspects.mkGuardVocab" (
    cnf:
    removeAttrs (guardVocabOf cnf) [
      "applyGuardScopedCore"
      "foldGuardScopedCore"
      "writtenGuardScopedCore"
      "placedGuardScopedCore"
    ]
  );
}
