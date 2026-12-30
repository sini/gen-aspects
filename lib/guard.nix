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
      fires = ctx: g: GT.decide cnf null ctx (checked (g.meta.loc or [ "<guard>" ]) g) == true;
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
      # where they share the closure. `ranked`: a carrier's record also carries `ranks`, which only the
      # instance relation reads (`applyGuardScopedCore`); a record that will not be ranked has no such
      # attribute, so firing it allocates nothing for it.
      applyGuardIn =
        let
          # Property discharge precedes the consumer's read of a definition's file.
          asDefinition =
            file: v:
            if (v._type or null) == "if" then
              merge.mkIf v.condition (asDefinition file v.content)
            else if (v._type or null) == "merge" then
              merge.mkMerge (map (asDefinition file) v.contents)
            else
              merge.mkDefinition {
                inherit file;
                value = v;
              };
          kindOf =
            classKeys: declared: laws: k:
            let
              kind = laws.${k} or (if builtins.elem k classKeys then "class" else null);
            in
            if kind == "class" then
              "class"
            else if k == "includes" then
              "includes"
            else if kind == "typed" then
              "typed"
            else if kind == "raw" then
              "raw"
            else if k == "name" || k == "description" then
              "str"
            else if k == "key" || k == "id_hash" then
              "written"
            else if kind == "module" || builtins.elem k declared then
              "module"
            else
              "nested";
          oneAt =
            classKeys: declared: laws: file: v:
            if builtins.isAttrs v && !(v ? __mint) && !(v ? _type) then
              builtins.mapAttrs (
                k: x:
                let
                  kd = kindOf classKeys declared laws k;
                in
                if kd == "module" then
                  {
                    imports = [
                      {
                        _file = file;
                        config.${k} = x;
                      }
                    ];
                  }
                else if kd == "nested" then
                  oneAt classKeys declared laws file x
                else
                  x
              ) v
            else
              v;
          includesType = merge.types.listOf merge.types.raw;
          contentLaw =
            classKeys: declared: laws:
            let
              # Nested freeform positions reverse module order at each level.
              lawAt =
                flip: loc: defs:
                if
                  builtins.all (d: builtins.isAttrs d.value) defs
                  && !((builtins.head defs).value ? __mint && builtins.all (d: d.value ? __mint) defs)
                then
                  builtins.listToAttrs (
                    map (
                      k:
                      let
                        at = loc ++ [ k ];
                        kd = kindOf classKeys declared laws k;
                        ds = builtins.concatMap (
                          d: if d.value ? ${k} then [ (d // { value = d.value.${k}; }) ] else [ ]
                        ) defs;
                      in
                      {
                        name = k;
                        value =
                          if kd == "class" then
                            merge.mergeDefs at classContentType ds
                          else if kd == "includes" then
                            merge.mergeDefs at includesType (if flip then prelude.reverseList ds else ds)
                          else if kd == "typed" then
                            merge.mkMerge (map (d: asDefinition d.file d.value) ds)
                          else if kd == "raw" then
                            merge.mergeDefs at merge.types.raw ds
                          else if kd == "str" then
                            merge.mergeDefs at merge.types.str ds
                          else if kd == "written" then
                            throw "gen-aspects: the option `${merge.showOption at}' is written by the aspect type; remove the definition."
                          else if kd == "module" then
                            {
                              imports = map (d: {
                                _file = d.file;
                                config.${k} = d.value;
                              }) (prelude.reverseList ds);
                            }
                          else
                            merge.mergeDefs at (if flip then selfF else selfT) (orEmpty k (prelude.reverseList ds));
                      }
                    ) (prelude.unique (builtins.concatMap (d: builtins.attrNames d.value) defs))
                  )
                else
                  merge.types.anything.merge loc defs;
              # A nested aspect position reads each winner as module config, as T4's submodule does. gen-merge's
              # override strip keeps a winner's `content` undischarged (as nixpkgs' `dischargeProperties`
              # does), so a winner can still be an `mkIf`, an `mkMerge` or an inner `mkOverride`. Each is pushed
              # down onto the winner's keys (gen-merge `pushDownProperties`, restated from the published
              # `mkIf` and `mkOverride`), and each key's own fold then decides its condition and its rank. Below
              # such a property, a marker with no keys to take it (`mkBefore`, `mkDefinition`, ...) and a value
              # that is not an attribute set are refused by name, as the same definitions with no guard are.
              pushDown =
                loc: v:
                let
                  at = prelude.concatStringsSep "." loc;
                  under =
                    w:
                    if !(builtins.isAttrs w) then
                      throw "gen-aspects.guard: guard carrier at `${at}`: mkIf, mkMerge or mkOverride wraps a value of type `${builtins.typeOf w}` at this nested aspect position. A property there is pushed onto the position's keys, so it wraps an attribute set, and the same definitions with no guard are refused too. Write the value without the property, or define the keys it wraps."
                    else if !(w ? _type) then
                      [ w ]
                    else if w._type == "merge" then
                      builtins.concatMap under w.contents
                    else if w._type == "if" then
                      map (builtins.mapAttrs (_: merge.mkIf w.condition)) (under w.content)
                    else if w._type == "override" then
                      map (builtins.mapAttrs (_: merge.mkOverride w.priority)) (under w.content)
                    else
                      throw "gen-aspects.guard: guard carrier at `${at}`: a `${w._type}` marker sits under mkIf, mkMerge or mkOverride at this nested aspect position. The property is pushed onto the position's keys, as a submodule reads it, and a `${w._type}` marker has no keys to take it, so the same definitions with no guard are refused too. Write the marker at the key it applies to (`${at}.<key>`), or remove the property around it.";
                in
                if
                  builtins.isAttrs v && v ? _type && (v._type == "if" || v._type == "merge" || v._type == "override")
                then
                  under v
                else
                  [ v ];
              selfT = nested true;
              selfF = nested false;
              nested =
                flip:
                merge.types.defineType {
                  name = "aspectGuardContent";
                  mergeDefs =
                    loc: defs:
                    let
                      ds = builtins.concatMap (
                        d:
                        if builtins.isAttrs d.value && d.value ? _type then
                          map (v: d // { value = v; }) (pushDown loc d.value)
                        else
                          [ d ]
                      ) defs;
                    in
                    if ds == [ ] then { } else lawAt flip loc ds;
                };
            in
            lawAt true;
        in
        ranked: args: g:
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
                contentLaw (g.meta.classKeys or [ ]) (g.meta.declared or [ ]) (g.meta.keyLaws or { }) loc (
                  prelude.reverseList (
                    map (x: {
                      file = if x.file != null then x.file else g.meta.file or "<unknown>";
                      value = x.r.value;
                    }) kept
                  )
                );
            scope = builtins.foldl' (acc: r: acc // r.scope) args.scope survivors;
            # The priority under which this instance defines `k`, null where it does not: the other
            # definitions of the aspect, which stand in instances of their own, are ranked against
            # it (lib/instance.nix `rivals`).
            ${if ranked then "ranks" else null} =
              k:
              let
                least =
                  ps:
                  if ps == [ ] then null else builtins.foldl' (a: p: if p < a then p else a) (builtins.head ps) ps;
                priorityOf =
                  v:
                  if !(builtins.isAttrs v && v ? _type) then
                    100
                  else if v._type == "if" then
                    if v.condition then priorityOf v.content else null
                  else if v._type == "merge" then
                    least (builtins.filter (p: p != null) (map priorityOf v.contents))
                  else if v._type == "override" then
                    v.priority
                  else
                    100;
              in
              least (
                builtins.concatMap (
                  r:
                  let
                    # A key the definition wrote, an empty `includes` at any priority included, is a
                    # definition; one it did not write is absent, since gen-rules' door forges no
                    # `includes` (den-hoag-7z9yc (d)), and an empty `mkMerge` ranks as none.
                    defines = builtins.isAttrs r.value && r.value ? ${k};
                    p = if defines then priorityOf r.value.${k} else null;
                  in
                  prelude.optional (p != null) p
                ) survivors
              );
          }
        else if (g.__guard or false) == true then
          let
            r = fireAt args (g.meta.loc or [ "<guard>" ]) g;
          in
          if (g.meta or { }) ? keyLaws && r.value != null then
            r
            // {
              value = oneAt g.meta.classKeys g.meta.declared g.meta.keyLaws (g.meta.file or "<unknown>") r.value;
            }
          else
            r
        # A context closure has no arm here (den-hoag-lwbb1 stage 2b): it crosses the gen-rules door.
        else if prelude.isFunction g then
          throw "gen-aspects.guard: applyGuard: a context closure was handed where a guard record belongs. gen-aspects holds first-order guards only; a closure crosses the gen-rules door. Declare the aspect through the framework's surface, or write it as a guard term (`guard (pred.has <coordinate>) <body>`)."
        else
          throw "gen-aspects.guard: applyGuard: not a guard record";
      applyGuardScoped = applyGuardIn false;
      applyGuardWithCore = args: g: (applyGuardScoped args g).value;
    in
    {
      applyGuardScopedCore = applyGuardIn true;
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
