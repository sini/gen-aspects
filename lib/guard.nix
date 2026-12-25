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
      # 32jgz CONTENT HALF (port onto joint-5086bf83): the aspect modules' content at a REACHED
      # instance. Applied per firing, with `config` and `aspect` bound to the instance's own fired
      # value (a knot, as the aspect submodule's fixpoint binds them) and `name` to the aspect's name.
      # Each module's definitions ride as one more survivor of the instance's content law. Applied only
      # where the firing produced a value, so it never decides whether an instance exists.
      amStructured =
        merge.moduleSyntax.structured or [
          "_class"
          "_file"
          "key"
          "disabledModules"
          "imports"
          "options"
          "config"
          "meta"
          "freeformType"
        ];
      amPush =
        v:
        if builtins.isAttrs v && (v._type or null) == "merge" then
          builtins.concatMap amPush v.contents
        else if builtins.isAttrs v && (v._type or null) == "if" then
          map (d: builtins.mapAttrs (_: x: merge.mkIf v.condition x) d) (amPush v.content)
        else if builtins.isAttrs v && (v._type or null) == "override" then
          map (d: builtins.mapAttrs (_: x: merge.mkOverride v.priority x) d) (amPush v.content)
        else
          [ v ];
      # The modules that can define content: a module function, or a module with `config`, `imports` or
      # shorthand content. A declaration-only module (gen-rules' registration mount) defines none, so
      # a cnf whose aspect modules are all declarations pays nothing at a firing. Read once per cnf.
      # OQ6: the module sources T4 applies to an aspect, in its import order: facet modules, the
      # schema-declared module, then `cnf.aspectModules`; carried by the type as `meta.amSources`
      amModsOf =
        srcs:
        builtins.filter (
          m:
          prelude.isFunction m
          || !(builtins.isAttrs m)
          || m ? config
          || m ? imports
          || (!(m ? options) && removeAttrs m amStructured != { })
        ) srcs;
      amMods = amModsOf cnf.aspectModules;
      # MUTANT MB: each definition carries its source (the module's `_file` or `key`, else its index in
      # `cnf.aspectModules`), so a refusal names the module and the instance it was applied at.
      amSrcDefsOf = loc: view: amSrcDefsIn (amModsOf cnf.aspectModules) loc view;
      # A module given as a path is imported, as the module system does.
      amImport =
        m0:
        if builtins.isPath m0 || (builtins.isString m0 && builtins.substring 0 1 m0 == "/") then
          import m0
        else
          m0;
      # Every definition the modules `ms` make in `_module.args` (in `config._module.args`, or shorthand
      # `_module.args`), through their `imports`, as `{ name; value; }` with a property kept as written. A module
      # function is applied (`argsOf` its formals) to read its own. A source whose definitions are not an attribute
      # set at `config`, `_module` or `args` once its properties are pushed down is `{ opaque = true; }`.
      amArgDefsIn =
        argsOf: ms:
        builtins.concatMap (
          m0:
          let
            m = amImport m0;
            v = if prelude.isFunction m then m (argsOf (prelude.functionArgs m)) else m;
            c = if v ? config || v ? options then v.config or { } else v;
            level =
              k: xs:
              builtins.concatMap (
                d:
                if !(builtins.isAttrs d) || d ? _type then
                  [ null ]
                else if d ? ${k} then
                  amPush d.${k}
                else
                  [ ]
              ) xs;
            sets = level "args" (level "_module" (amPush c));
          in
          if !(builtins.isAttrs v) then
            [ { opaque = true; } ]
          else
            map (
              a:
              if builtins.isAttrs a && !(a ? _type) then
                {
                  defs = prelude.mapAttrsToList (name: value: { inherit name value; }) a;
                }
              else
                { opaque = true; }
            ) sets
            ++ amArgDefsIn argsOf (if builtins.isList (v.imports or null) then v.imports else [ ])
        ) ms;
      # A definition's properties are resolved exactly as the module system resolves `_module.args` (nixpkgs
      # `mergeDefinitions` over `lazyAttrsOf raw`, whose `raw` merges by `mergeOneOption`): `mkMerge` and `mkIf`
      # discharged at the top (`dischargeProperties`), then only the definitions at the strongest priority kept with
      # one `mkOverride` layer stripped (`filterOverrides'`), then `mkOrder` stripped, then exactly one taken. What
      # stands inside the stripped override is handed over as written, as nixpkgs hands it.
      argDischarge =
        v:
        if builtins.isAttrs v && (v._type or null) == "merge" then
          builtins.concatMap argDischarge v.contents
        else if builtins.isAttrs v && (v._type or null) == "if" then
          (
            if !(builtins.isBool v.condition) then
              throw "gen-aspects: `mkIf` called with a non-Boolean condition in an aspect module's `_module.args`"
            else if v.condition then
              argDischarge v.content
            else
              [ ]
          )
        else
          [ v ];
      argPrio = v: if builtins.isAttrs v && (v._type or null) == "override" then v.priority else 100;
      amSrcDefsIn =
        mods: loc: view:
        let
          at = prelude.concatStringsSep "." loc;
          # an argument this evaluation does not hold is refused by name where read, never handed as a
          # stand-in a module would read silently or abort on
          noArg =
            a: why:
            throw "gen-aspects: aspect `${at}`: an aspect module applied beside a guard read the module argument `${a}`, ${why}; the aspect without a guard refuses it too, or serves it from its own evaluation of `_module.args`. Set `${a}` once, as a plain value, in an aspect module's `_module.args`, or read it outside the guarded aspect.";
          # the module system's own arguments as far as this evaluation holds them: the instance's own `name`,
          # `config` and `aspect`, and an argument the aspect modules set in `_module.args` by exactly one plain
          # definition. The module system passes EVERY argument a module function names from `_module.args`, a
          # formal with a default included (nixpkgs `applyModuleArgs`), so a default is never read here. An argument
          # set more than once is refused by name, as the module system's `_module.args` merge refuses it; one set
          # with a property (`mkDefault`, `mkIf`, ...) or by a source that cannot be read is refused by name too.
          own = {
            name = prelude.last loc;
            config = view;
            aspect = view;
          };
          table =
            let
              ds = amArgDefsIn argsFor mods;
            in
            {
              opaque = builtins.any (d: d ? opaque) ds;
              byName = builtins.groupBy (d: d.name) (builtins.concatMap (d: d.defs or [ ]) ds);
            };
          # the instance's own arguments are answered before anything is read of `_module.args`
          arg =
            a:
            if own ? ${a} then
              own.${a}
            else
              let
                ds = builtins.concatMap (d: argDischarge d.value) (table.byName.${a} or [ ]);
                best = builtins.foldl' (p: v: if argPrio v < p then argPrio v else p) 100000 ds;
                kept = builtins.filter (v: argPrio v == best) ds;
                x0 = builtins.head kept;
                x1 = if builtins.isAttrs x0 && (x0._type or null) == "override" then x0.content else x0;
                x = if builtins.isAttrs x1 && (x1._type or null) == "order" then x1.content else x1;
              in
              if table.opaque then
                noArg a "and an aspect module's `_module.args` is not an attribute set this evaluation can read"
              else if ds == [ ] then
                noArg a "which no aspect module sets in `_module.args` (a module function's default for it is not used: the module system passes every argument it names from `_module.args`)"
              else if builtins.length kept > 1 then
                noArg a "which ${toString (builtins.length kept)} definitions set in `_module.args` at one priority, where the module system takes one"
              else
                x;
          # a module function written with formals is given exactly the arguments it names, read lazily, so its
          # arguments never depend on what the modules set; one written without formals gets the instance's own
          # arguments alone (`options` and `lib` refused by name where read), as the module system gives it no
          # `_module.args`
          argsFor =
            fa:
            if fa == { } then
              {
                options = noArg "options" "which the per-instance application does not supply";
                lib = noArg "lib" "which the per-instance application does not supply";
              }
              // own
            else
              builtins.mapAttrs (a: _: arg a) fa;
          go =
            src: m0:
            let
              m = amImport m0;
              isF = prelude.isFunction m;
              fa = if isF then prelude.functionArgs m else { };
              v = if isF then m (argsFor fa) else m;
              structured = builtins.isAttrs v && (v ? config || v ? options);
              cfg = if structured then v.config or { } else removeAttrs v amStructured;
              here =
                if builtins.isPath m0 then
                  toString m0
                else if builtins.isAttrs v then
                  toString (v._file or v.key or src)
                else
                  src;
            in
            builtins.concatMap (go here) (v.imports or [ ])
            ++ map (d: {
              src = here;
              value = removeAttrs d [ "_module" ];
            }) (amPush cfg);
        in
        builtins.filter (d: d.value != { }) (
          builtins.concatLists (prelude.imap0 (i: m: go "aspect-module source ${toString i}" m) mods)
        );
      amDefsOf = loc: view: map (d: d.value) (amSrcDefsOf loc view);
      # CONTENT HALF (Artemis 01MAMZ3N01, 01MAMZDQ79): a module's definitions at a position keep
      # - every declared content key (`includes` excepted: a position, behind sch5t R1);
      # - an undeclared (nested) key the AUTHOR's definitions already hold there: content at an authored
      #   nested position;
      # - an undeclared key ONLY a module writes is a new position, not built here: it is refused BY NAME
      #   where it is read (catchable), naming the module, the aspect and the context.
      # Each kept definition is MARKED (`fromAspectModule`), so a rule asked of the author's definitions
      # (the channel default's "all off") reads `!(d.fromAspectModule or false)`.
      amShape =
        declared: authored: loc: ctx: ds:
        builtins.filter (d: d.value != { }) (
          map (
            d:
            d
            // {
              value = prelude.mapAttrs (
                k: v:
                if builtins.elem k declared || builtins.elem k authored then
                  v
                else
                  throw "gen-aspects: aspect `${prelude.concatStringsSep "." loc}`: ${amFile loc ctx d} writes the nested key `${k}`, which no definition of the aspect authors. A position written only by an aspect module beside a guard is not built yet (den-hoag-32jgz positions half, after sch5t R1); author `${k}` in the aspect's own definition, or move the module's write there."
              ) (prelude.filterAttrs (k: _: builtins.elem k declared || !(builtins.elem k amSkipKeys)) d.value);
            }
          ) ds
        );
      amSkipKeys = [ "_module" ];
      # The module's `config`: the instance's value over the declared defaults, with what the firing
      # CANNOT know refused by name where read (theory F1/F2/S1): a nested position holding a guard (it
      # fires on its own, maybe per user), an `includes` element of a fired body (it has no address), and
      # the same inside a nested or referenced aspect, walked lazily. A nested aspect the instance holds
      # reads as the aspect type reads it: its declared defaults at its own name and loc (`viewAt`),
      # under what its definitions set, as at the instance itself. A declared key reads its option's value: what
      # the instance holds there, merged once more by the option's own type and `apply` (`V.typed`), so a submodule
      # option's defaulted field is there (den-hoag-32jgz F7). A guard or carrier HELD BY VALUE anywhere inside a
      # key's value (an attrset, a list, a typed aspect, a function's result) is refused by name where read: it
      # fires on its own, so its value is not known here (F6, theory F1's rule one level further).
      # `viewAt` is the aspect type's `{ declaring; at0; at; }` (lib/types.nix `amViewWith`): `at0 l` is the position's
      # record `{ defaults; typed; }`, and where an aspect-module source declares an option, `at l cfg` is the record
      # whose declarations read `cfg` as their `config` (C1, nixpkgs' answer), handed the view being built, so an
      # `apply` or `default` reading `config` reads this instance's. `V` is the one for `loc`.
      amNoView = {
        defaults = { };
        typed = _: x: x;
      };
      amNoViewAt = {
        declaring = false;
        at0 = _: amNoView;
        at = _: _: amNoView;
      };
      amWalk =
        at: x:
        if builtins.isAttrs x && (x.__guard or false) then
          throw "gen-aspects: an aspect module read `config` at `${prelude.concatStringsSep "." at}`, which holds a guard by value; it fires on its own, so its value is not known to this evaluation (den-hoag-32jgz, theory F1). Read it from the instance that fires it, or hold an aspect without a guard."
        else if builtins.isAttrs x && !(x ? _type) && !(x ? outPath) && !(x ? __functor) then
          prelude.mapAttrs (k: amWalk (at ++ [ k ])) x
        else if builtins.isList x then
          prelude.imap0 (i: amWalk (at ++ [ (toString i) ])) x
        else if prelude.isFunction x && prelude.functionArgs x == { } then
          a: amWalk at (x a)
        else
          x;
      amViewOf =
        declared: viewAt: loc: V: v:
        prelude.mapAttrs (
          k: x:
          let
            at = loc ++ [ k ];
            atS = prelude.concatStringsSep "." at;
          in
          if builtins.isAttrs x && (x.__guard or false) then
            throw "gen-aspects: an aspect module read `config` at `${atS}`, which holds a guard that fires on its own, below the instance being fired; its value is not known to this evaluation (den-hoag-32jgz, theory F1). Read it from the instance that fires it."
          # a declared key whose standing definitions leave an unresolved property (`mkForce (mkIf false ..)`): the
          # aspect without a guard refuses this key too; a reader is refused by name, never handed the raw record
          else if
            builtins.elem k declared
            && builtins.isAttrs x
            && builtins.elem (x._type or null) [
              "if"
              "override"
              "merge"
              "order"
            ]
          then
            throw "gen-aspects: an aspect module read `config.${k}` at `${atS}`, whose definitions leave no value beside the guard: the property `${x._type}` stands unresolved (such as `mkForce (mkIf false ..)`), and the aspect without a guard refuses this key too (den-hoag-32jgz). Give `${k}` a definition that holds a value, or keep the module from reading it."
          else if k == "includes" && builtins.isList x then
            prelude.imap0 (
              i: e:
              if builtins.isAttrs e && (e.__guard or false) then
                throw "gen-aspects: an aspect module read `config.includes` element ${toString i} at `${atS}`, a guard that fires on its own (den-hoag-32jgz, theory F1)."
              else if builtins.isAttrs e && !(e ? key) && !(e ? _type) && !(e ? outPath) then
                throw "gen-aspects: an aspect module read `config.includes` element ${toString i} at `${atS}`, an element of a fired guard's body: it has no declared address in this evaluation, so its `key`, `name` and identity would differ from the delivered element's (den-hoag-32jgz, theory F2)."
              else if builtins.isAttrs e && !(e ? _type) && !(e ? outPath) then
                amViewOf declared viewAt (at ++ [ (toString i) ]) amNoView e
              else
                e
            ) x
          else if !(builtins.elem k declared) && builtins.isAttrs x && !(x ? _type) && !(x ? outPath) then
            (
              if viewAt.declaring then
                let
                  V = viewAt.at at self;
                  self = amViewOf declared viewAt at V (V.defaults // x);
                in
                self
              else
                let
                  V = viewAt.at0 at;
                in
                amViewOf declared viewAt at V (V.defaults // x)
            )
          else if builtins.elem k declared then
            V.typed k (amWalk at x)
          else
            amWalk at x
        ) v;
      amContext =
        ctx:
        prelude.concatStringsSep ", " (
          map (k: "${k}=${toString (ctx.${k}.name or "?")}") (builtins.attrNames ctx)
        );
      amFile =
        loc: ctx: d:
        "${d.src} (aspect module, applied at aspect `${prelude.concatStringsSep "." loc}`, context ${amContext ctx})";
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
            contentLawHooked null { } classKeys declared functions contributed root;
          # 32jgz: `hook loc fin ds` adds the aspect modules' definitions at a NESTED authored position (below
          # the root), read against that position's own final value; `amMeta` rides into a nested carrier's meta
          contentLawHooked =
            hook: amMeta: classKeys: declared: functions: contributed: root:
            let
              # AN ASPECT MODULE'S OWN CONTRIBUTION is not among the fragments: it belongs to the aspect as reached, and
              # is evaluated for none. A value it would be part of is refused by name, never handed out short: a declared
              # key's always; class content and `includes` where a module function stands beside the guard. A definition
              # that outranks the module's is complete without it.
              # 32jgz content half: an aspect module's content is evaluated at the reached instance (its own
              # definitions among the survivors), so no value is handed out short of it and nothing is refused for
              # it; joint's refusal and its per-cnf evaluation are gone (the act's precondition)
              complete =
                _at: _k: _ds: v:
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
                    meta = amMeta // {
                      inherit
                        classKeys
                        declared
                        functions
                        contributed
                        ;
                      files = map (x: x.file) fs;
                    };
                  };
              # 32jgz: at a nested authored position whose definitions are all plain attrsets, the modules apply
              # there, with that position's `name` and `config`; a guard there makes a nested carrier, which
              # applies them when it fires
              law =
                loc: defs0:
                if hook == null || loc == root then
                  lawCore loc defs0
                else
                  let
                    ds = standing loc defs0;
                    plain = builtins.all (
                      d:
                      builtins.isAttrs d.value
                      && !(d.value.__guard or false)
                      && !(d.value ? _type)
                      && !(d.value ? __mint)
                      && !(d.value ? outPath)
                    ) ds;
                  in
                  if ds == [ ] || !plain then
                    lawCore loc defs0
                  else
                    let
                      ms = hook loc fin ds;
                      # ORDER (T4's), as at the instance: a module's channel and facet definitions before the
                      # position's own, its class content and its `includes` after them
                      part =
                        keep:
                        map (
                          d:
                          d
                          // {
                            value = prelude.filterAttrs (k: _: keep (builtins.elem k classKeys || k == "includes")) d.value;
                          }
                        ) ms;
                      fin = lawCore loc (part (c: !c) ++ defs0 ++ part (c: c));
                    in
                    fin;
              lawCore =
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
            # 32jgz content half: the aspect modules at the reached instance, and at each nested authored position
            gMods = amModsOf (g.meta.amSources or cnf.aspectModules);
            declaredG = g.meta.declared or [ ];
            viewAt = g.meta.optionViewAt or amNoViewAt;
            modsAt =
              l: fin: authored:
              map
                (d: {
                  file = amFile l args.context d;
                  inherit (d) value;
                  fromAspectModule = true;
                })
                (
                  amShape declaredG authored l args.context (
                    amSrcDefsIn gMods l (
                      if viewAt.declaring then
                        let
                          V = viewAt.at l self;
                          self = amViewOf declaredG viewAt l V (V.defaults // fin);
                        in
                        self
                      else
                        let
                          V = viewAt.at0 l;
                        in
                        amViewOf declaredG viewAt l V (V.defaults // fin)
                    )
                  )
                );
            hook =
              if gMods == [ ] then
                null
              else
                l: fin: ds:
                modsAt l fin (prelude.unique (builtins.concatMap (d: builtins.attrNames d.value) ds));
            amMeta = prelude.filterAttrs (
              k: _:
              builtins.elem k [
                "amSources"
                "optionViewAt"
              ]
            ) g.meta;
            keptDefs = map (x: {
              file = if x.file != null then x.file else g.meta.file or "<unknown>";
              value = x.r.value;
            }) kept;
            authoredTop = prelude.unique (
              builtins.concatMap (
                x: if builtins.isAttrs x.r.value then builtins.attrNames x.r.value else [ ]
              ) kept
            );
            final =
              contentLawHooked hook amMeta (g.meta.classKeys or [ ]) declaredG (g.meta.functions or false)
                (g.meta.contributed or { })
                loc
                loc
                (
                  let
                    ms = if gMods == [ ] then [ ] else modsAt loc final authoredTop;
                    cK = g.meta.classKeys or [ ];
                    part =
                      keep:
                      map (
                        d:
                        d // { value = prelude.filterAttrs (k: _: keep (builtins.elem k cK || k == "includes")) d.value; }
                      ) ms;
                  in
                  # ORDER (T4's): a module's channel and facet definitions come before the aspect's own, its class
                  # content and its `includes` after them
                  part (c: !c) ++ keptDefs ++ part (c: c)
                );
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
                final;
            scope = builtins.foldl' (acc: r: acc // r.scope) args.scope survivors;
          }
        else if g.__guard or false then
          let
            loc = g.meta.loc or [ "<guard>" ];
            r = fireAt args loc g;
            # 32jgz content half at a lone guard: the keys a module defines and the body's nested positions meet the
            # content law; every other key of the body stays as fired
            gMods = amModsOf (g.meta.amSources or cnf.aspectModules);
            declaredG = g.meta.declared or [ ];
            viewAt = g.meta.optionViewAt or amNoViewAt;
            modsAt =
              l: fin: authored:
              map
                (d: {
                  file = amFile l args.context d;
                  inherit (d) value;
                  fromAspectModule = true;
                })
                (
                  amShape declaredG authored l args.context (
                    amSrcDefsIn gMods l (
                      if viewAt.declaring then
                        let
                          V = viewAt.at l self;
                          self = amViewOf declaredG viewAt l V (V.defaults // fin);
                        in
                        self
                      else
                        let
                          V = viewAt.at0 l;
                        in
                        amViewOf declaredG viewAt l V (V.defaults // fin)
                    )
                  )
                );
            hook =
              l: fin: ds:
              modsAt l fin (prelude.unique (builtins.concatMap (d: builtins.attrNames d.value) ds));
            amMeta = prelude.filterAttrs (
              k: _:
              builtins.elem k [
                "amSources"
                "optionViewAt"
              ]
            ) g.meta;
            body = if builtins.isAttrs r.value then r.value else { };
            msr = modsAt loc fin (builtins.attrNames body);
            mkeys = builtins.listToAttrs (
              map
                (k: {
                  name = k;
                  value = null;
                })
                (
                  builtins.concatMap (d: builtins.attrNames d.value) msr
                  ++ builtins.filter (k: !(builtins.elem k declaredG)) (builtins.attrNames body)
                )
            );
            fin =
              body
              // contentLawHooked hook amMeta (g.meta.classKeys or [ ]) declaredG false { } loc loc (
                let
                  cK = g.meta.classKeys or [ ];
                  part =
                    keep:
                    map (
                      d:
                      d // { value = prelude.filterAttrs (k: _: keep (builtins.elem k cK || k == "includes")) d.value; }
                    ) msr;
                in
                part (c: !c)
                ++ [
                  {
                    file = g.meta.file or "<unknown>";
                    value = builtins.intersectAttrs mkeys body;
                  }
                ]
                ++ part (c: c)
              );
          in
          if
            gMods == [ ]
            || !((g.meta or { }) ? declared)
            || r.value == null
            || !(builtins.isAttrs r.value)
            || mkeys == { }
          then
            r
          else
            r // { value = fin; }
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
