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
  liftCarrierKey,
  liftMountsOf,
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
        args: loc: f:
        if f.kind == "record" then
          fireAt args loc f.guard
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
          # Order matches T4 at DEPTH-0 class keys only. Known gaps, unmoved from main: class keys at a
          # nested position, `includes` across fragments, typed channel/facet lists and `mkBefore`/`mkAfter`
          # on a typed fragment's `includes` reach their fold in an order T4 does not use.
          includesType = merge.types.listOf merge.types.raw;
          # The lifted carrier through the carrier's fragments (den-hoag-0f82s, lib/types.nix
          # `liftedIncludes`): a loader definition beside a guard record is a coerced fragment and a raw
          # remainder, and the remainder holds the definition's lifted nodes in the mounted table, under
          # the `mkIf` that keeps a definition lifting nothing carrier-free. The fired content's
          # `includes` gains its survivors' lifted nodes, per class, in fragment order, after every
          # authored element, so a lift is never dropped where the carrier fires. The nodes are read off
          # the survivors' own values, through `mkIf` and `mkMerge`, never off the mount's merged value,
          # which a definition lifting nothing leaves without definitions.
          liftMounts = liftMountsOf cnf;
          liftsOf =
            v:
            let
              ty = if builtins.isAttrs v then v._type or null else null;
            in
            if ty == "if" then
              (if v.condition then liftsOf v.content else [ ])
            else if ty == "merge" then
              builtins.concatMap liftsOf v.contents
            else if builtins.isAttrs v && v ? ${liftCarrierKey} then
              [ v.${liftCarrierKey} ]
            else
              [ ];
          liftedInto =
            kept: r:
            let
              cs = builtins.concatMap (
                x:
                builtins.concatMap (
                  n: if builtins.isAttrs x.r.value && x.r.value ? ${n} then liftsOf x.r.value.${n} else [ ]
                ) liftMounts
              ) kept;
            in
            if liftMounts == [ ] || !(builtins.isAttrs r) || cs == [ ] then
              r
            else
              r
              // {
                includes =
                  (r.includes or [ ])
                  ++ builtins.concatMap (c: builtins.concatMap (k: c.${k}) (builtins.attrNames c)) cs;
              };
          contentLaw =
            classKeys: declared:
            let
              law =
                loc: defs:
                if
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
                        ) defs;
                      in
                      {
                        name = k;
                        value =
                          if builtins.elem k classKeys then
                            merge.mergeDefs at classContentType (prelude.reverseList ds)
                          else if k == "includes" then
                            merge.mergeDefs at includesType ds
                          else if builtins.elem k declared then
                            merge.mergeDefs at merge.types.anything ds
                          else
                            merge.mergeDefs at self ds;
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
            fired = prelude.genList (i: {
              r = dischargeFragment args loc (builtins.elemAt g.fragments i);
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
                liftedInto kept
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
                  (
                    contentLaw (g.meta.classKeys or [ ]) (g.meta.declared or [ ]) loc (
                      map (x: {
                        file = if x.file != null then x.file else g.meta.file or "<unknown>";
                        value = x.r.value;
                      }) kept
                    )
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
  inherit pred guard guardVocabOf;
  mkGuardVocab = cnfDoor prelude "gen-aspects.mkGuardVocab" (
    cnf: removeAttrs (guardVocabOf cnf) [ "applyGuardScopedCore" ]
  );
}
