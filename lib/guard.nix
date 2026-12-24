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
  orEmpty,
}:
let
  tm = T.term;
  inherit (import ./push-down.nix { inherit prelude merge; }) standing;
  includesType = merge.types.listOf merge.types.raw;
  # The `includes` of a carrier's fragments that hold no guard, folded as the content law folds them, so
  # the declared sites stand at the positions the fired list has (`facts.nix` `declInfo`).
  unconditionalIncludes =
    loc: fragments:
    merge.mergeDefs (loc ++ [ "includes" ]) includesType (
      builtins.concatMap
        (
          d:
          if builtins.isAttrs d.value && d.value ? includes then
            [ (d // { value = d.value.includes; }) ]
          else
            [ ]
        )
        (
          prelude.reverseList (
            standing loc (
              map (f: {
                file = "<unknown>";
                value = f.body;
              }) (builtins.filter (f: f.kind or null != "record") fragments)
            )
          )
        )
    );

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
      fires = ctx: g: GT.holds cnf ctx (checked (g.meta.loc or [ "<guard>" ]) g);
      # Multi-def guard carrier discharge (den-hoag-sezf Arm B): one fragment per definition. A record
      # fragment is a first-order guard, fired as one; an unconditional fragment always survives.
      dischargeFragment =
        takes: args: loc: f:
        if f.kind == "record" then
          GT.fireScopedTaking cnf (at loc) takes args (checked loc f.guard)
        else
          {
            value = f.body;
            inherit (args) scope;
          };
      # `{ value; scope; }`: the firing's value, and its instantiation scope (lib/guard-term.nix
      # `fireScoped`), a carrier's the union of its surviving fragments' scopes. Their keys are nested
      # identifiers, which name the registration and the position, so two fragments share a key only
      # where they share the closure.
      applyGuardScoped =
        let
          # A guard carrier's content law over its survivors: the position's DECLARED law (ADR-0039, T4 the
          # reference; Artemis 01MAGVJFBS), read from first-order facts the carrier holds (`meta.classKeys`,
          # `meta.declared`; lib/types.nix `mkGuardCarrier`). Over plain-attrset survivors, per key:
          # - a class key folds by the class's declared type (`classContentType`), so its survivors stay
          #   separate module definitions, each with its own `_file`, as T4's do;
          # - `includes` folds by `listOf raw`, which concatenates; elements are carried as written;
          # - any other declared key (a channel, a facet, `meta`, ...) folds by `anything`, unchanged: its
          #   payload is not an aspect position, whatever key names it holds;
          # - an undeclared key is a nested aspect position (the freeform slot) and folds by this same law.
          # Survivors that are not all plain attrsets (a scalar or list body, a construction carrying
          # `__mint`, a mix) take `anything` whole.
          # ORDER: an aspect is a module evaluation, which reads its definitions last first, once per level.
          # The law turns the list once per level too, for class content, `includes` and nested positions, so
          # each fold receives what T4's receives: the definitions in T4's order, each with the priorities it
          # was written with. Known gaps: a declared channel or facet (below); and reading one class key can
          # force a sibling that throws.
          contentLaw =
            classKeys: declared: functions: contributed: root:
            let
              # AN ASPECT MODULE'S OWN CONTRIBUTION is not among the fragments: it belongs to the aspect as reached, and
              # is evaluated for none. A value it would be part of is refused by name, never handed out short: a declared
              # key's always; class content and `includes` where a module function stands beside the guard. A definition
              # that outranks the module's is complete without it.
              complete =
                at: k: ds: v:
                # asked last, and one key at a time: it evaluates the modules, once per cnf
                if
                  (functions || !(builtins.elem k classKeys || k == "includes"))
                  && contributed.${k} or null != null
                  && !(strongest ds != null && strongest ds < contributed.${k})
                then
                  throw "gen-aspects: aspect `${merge.showOption at}`: an aspect module (`cnf.aspectModules`, or a facet's `module`) defines this key, and a guard stands among the aspect's definitions. What such a module defines does not reach an aspect with a guard, so the value would be incomplete. Write what the module defines for this key as the last definition of the aspect, and keep the module from defining it for this aspect."
                else
                  v;
              # the priority the definitions stand at, null where none does
              strongest =
                ds:
                builtins.foldl' (p: q: if p == null || q < p then q else p) null (
                  builtins.concatMap (d: prioritiesIn d.value) ds
                );
              prioritiesIn =
                v:
                if !(builtins.isAttrs v) || !(v ? _type) then
                  [ 100 ]
                else if v._type == "if" then
                  if v.condition then prioritiesIn v.content else [ ]
                else if v._type == "merge" then
                  builtins.concatMap prioritiesIn v.contents
                else if v._type == "override" then
                  [ v.priority ]
                else
                  [ 100 ];
              isGuardValue = v: builtins.isAttrs v && v ? __guard && !(v ? _type) && v.__guard == true;
              nestedGuard =
                loc: defs:
                let
                  file = (builtins.head defs).file or "<unknown>";
                  named =
                    v:
                    v
                    // {
                      name = prelude.last loc;
                      meta = (v.meta or { }) // {
                        inherit loc file;
                      };
                    };
                  fragmentsOf =
                    d:
                    if !(isGuardValue d.value) then
                      [
                        {
                          f = {
                            kind = "unconditional";
                            body = d.value;
                          };
                          inherit (d) file;
                        }
                      ]
                    else if d.value ? fragments then
                      prelude.imap0 (i: f: {
                        inherit f;
                        file = builtins.elemAt (d.value.meta.files or (map (_: d.file) d.value.fragments)) i;
                      }) d.value.fragments
                    else
                      let
                        g = checked loc d.value;
                      in
                      [
                        {
                          f = {
                            kind = "record";
                            guard = g;
                            inherit (g) condition body __mint;
                          };
                          inherit (d) file;
                        }
                      ];
                  fs = builtins.concatMap fragmentsOf defs;
                in
                # A lone guard is a carrier of one fragment too: its body then folds by the content law, which takes a
                # property in it down to the keys. Handed on as written, a reader would meet the property record.
                if builtins.length defs == 1 && (builtins.head defs).value ? fragments then
                  named (builtins.head defs).value
                else
                  named {
                    __guard = true;
                    fragments = map (x: x.f) fs;
                    # its positions are the enclosing carrier's, where a loader reads them
                    positions = {
                      includes = [ ];
                      returned = [ ];
                      nested = { };
                    };
                    meta = {
                      inherit
                        classKeys
                        declared
                        functions
                        contributed
                        ;
                      files = map (x: x.file) fs;
                    };
                  };
              law =
                loc: defs0:
                let
                  # A definition may be an aspect UNDER a property once its own priority is taken off
                  # (`mkForce (mkMerge [ .. ])`), or a module function's result: its keys are read as T4's
                  # evaluation reads them.
                  defs =
                    let
                      ds = standing loc defs0;
                    in
                    if ds == [ ] then [ ((builtins.head defs0) // { value = { }; }) ] else ds;
                  turned = prelude.reverseList defs;
                in
                if loc != root && builtins.any (d: isGuardValue d.value) defs then
                  # A guard among the definitions of a nested key: the value is the guard, or the carrier, the key holds
                  # where no guard stands above it (lib/types.nix `mkGuardCarrier`), to be fired where it is read. Folded
                  # as an attrset, the guard's own keys and a sibling's would be one record and the sibling lost.
                  nestedGuard loc defs
                else if
                  builtins.all (d: builtins.isAttrs d.value) defs
                  && !((builtins.head defs).value ? __mint && builtins.all (d: d.value ? __mint) defs)
                then
                  builtins.listToAttrs (
                    map (
                      k:
                      let
                        at = loc ++ [ k ];
                        ds = builtins.concatMap (
                          d: if d.value ? ${k} then [ (d // { value = d.value.${k}; }) ] else [ ]
                        ) turned;
                      in
                      {
                        name = k;
                        value =
                          if builtins.elem k classKeys then
                            complete at k ds (merge.mergeDefs at classContentType ds)
                          else if k == "includes" then
                            complete at k ds (merge.mergeDefs at includesType ds)
                          else if builtins.elem k declared then
                            # Not turned: `anything` joins the payloads before the key's own type reads them, and a
                            # module payload is turned again by the evaluation it is handed to, a list is not. The
                            # order is right for the first and reversed for the second until the key folds by its
                            # declared type (den-hoag-1olpz).
                            complete at k ds (merge.mergeDefs at merge.types.anything (prelude.reverseList ds))
                          else
                            merge.mergeDefs at self (orEmpty k ds);
                      }
                    ) (prelude.unique (builtins.concatMap (d: builtins.attrNames d.value) defs))
                  )
                else
                  merge.types.anything.merge loc defs;
              self = merge.types.defineType {
                name = "aspectGuardContent";
                mergeDefs = law;
              };
            in
            law;
        in
        args: g:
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
            survivors = map (x: x.r) kept;
          in
          {
            value =
              if survivors == [ ] then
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
                contentLaw (g.meta.classKeys or [ ]) (g.meta.declared or [ ]) (g.meta.functions or false)
                  (g.meta.contributed or { })
                  loc
                  loc
                  (
                    map (x: {
                      file = if x.file != null then x.file else g.meta.file or "<unknown>";
                      value = x.r.value;
                    }) kept
                  );
            scope = builtins.foldl' (acc: r: acc // r.scope) args.scope survivors;
          }
        else if g.__guard or false then
          fireAt args (g.meta.loc or [ "<guard>" ]) g
        # A context closure has no arm here (den-hoag-lwbb1 stage 2b): it crosses the gen-rules door.
        else if prelude.isFunction g then
          throw "gen-aspects.guard: applyGuard: a context closure was handed where a guard record belongs. gen-aspects holds first-order guards only; a closure crosses the gen-rules door. Declare the aspect through the framework's surface, or write it as a guard term (`guard (pred.has <coordinate>) <body>`)."
        else
          throw "gen-aspects.guard: applyGuard: not a guard record";
      applyGuardWithCore = args: g: (applyGuardScoped args g).value;
    in
    {
      applyGuardScopedCore = applyGuardScoped;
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
  inherit
    pred
    guard
    guardVocabOf
    unconditionalIncludes
    ;
  mkGuardVocab = cnfDoor prelude "gen-aspects.mkGuardVocab" (
    cnf: removeAttrs (guardVocabOf cnf) [ "applyGuardScopedCore" ]
  );
}
