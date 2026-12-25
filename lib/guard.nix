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
  placeholderName,
  placeheldNames,
  keyVocab,
  survives,
}:
let
  tm = T.term;
  # Whether nobody defines a declared key in the end. The author's definitions decide it: an aspect module's
  # (`fromAspectModule`) is asked only where the author wrote none.
  switchedOff =
    ds:
    let
      own = d: !(d.fromAspectModule or false);
    in
    !(builtins.any (d: own d && survives d.value) ds)
    && (builtins.any own ds || !(builtins.any (d: survives d.value) ds));
  # A value, in what an aspect module reads as its `config`, that has been through its option's type and `apply` already
  # (every declared key but one whose definitions are only joined, `amViewOf`). It never leaves the firing.
  settledTag = "gen-aspects:settled";
  settled = value: {
    _type = settledTag;
    inherit value;
  };
  # On what a finished guard brought to a position: a declared key it does not hold has the default there, which in nixpkgs
  # stands as a definition of it, so nothing weaker beside it counts. Taken off where the position is folded.
  takenMark = "gen-aspects:taken";
  # On the definitions of one key, handed on as they are: none carries a priority, an order or a condition, so the type reads
  # them once, where the last guard is taken, as it would read what each link made of them (`shapeOf`, `parts`).
  partsTag = "gen-aspects:parts";
  unsettled =
    v:
    if builtins.isAttrs v then
      v ? ${partsTag} || (v._type or null) == "merge" && builtins.all unsettled v.contents
    else
      !(builtins.isFunction v);
  # `parts` of one key, some of them `done`: what an earlier finished guard made of the key by the same type. Such a value goes
  # through as it is, so a chain of finished guards checks nothing twice; the other definitions are ranked against it, and
  # settled, as they are in nixpkgs. `merged` is the type's own merge, for a type that has no `shape` (lib/types.nix).
  handOn =
    shape: merged: at: parts:
    let
      through =
        map (d: if isDone d.value then d // { value = d.value.${takenMark}; done = true; } else d)
          (
            merge.mergeDefs at inOrder (
              map (p: {
                inherit (p) file;
                value = if p.done or false then { ${takenMark} = p.value; } else p.value;
              }) parts
            )
          );
      isDone = v: builtins.isAttrs v && v ? ${takenMark};
      keyed =
        typeOf: ds:
        prelude.genAttrs (prelude.unique (builtins.concatMap (d: builtins.attrNames d.value) ds)) (
          k:
          let
            inside = typeOf k;
            here = at ++ [ k ];
            ps = builtins.concatMap (
              d: prelude.optional (d.value ? ${k}) (d // { value = d.value.${k}; })
            ) ds;
          in
          if builtins.any (p: p.done or false || survives p.value) ps then
            handOn inside.shape (inside.merged here) here ps
          else
            joined (map (p: p.value) ps)
        );
      plain = builtins.all (d: builtins.isAttrs d.value && !(d.value ? _type) && !(d.value ? __functor)) through;
    in
    if shape != null && shape ? parts then
      if builtins.all (p: unsettled p.value) parts then
        {
          _type = "merge";
          contents = builtins.concatMap (
            p: if builtins.isAttrs p.value then p.value.contents else [ p.value ]
          ) parts;
          ${partsTag} = true;
        }
      else
        merged parts
    else if !(builtins.any (p: p.done or false) parts) || shape == null then
      merged parts
    else if !(builtins.any (d: d.done or false) through) then
      merged parts
    else if shape ? list then
      joined (map (d: d.value) through)
    else if shape ? each && plain then
      keyed (_: shape.each) through
    else if
      shape ? fields
      && plain
      && builtins.all (d: builtins.all (k: shape.fields ? ${k}) (builtins.attrNames d.value)) through
    then
      # a submodule reads its definitions last first
      keyed (k: shape.fields.${k}) (prelude.reverseList through)
    # a group of options belongs to the submodule around it, which turned them; a property on it ranks option by option
    else if
      shape ? group
      && plain
      && builtins.all (p: !(p.value ? _type)) parts
      && builtins.all (d: builtins.all (k: shape.group ? ${k}) (builtins.attrNames d.value)) through
    then
      keyed (k: shape.group.${k}) through
    else
      merged parts;
  inOrder = merge.types.defineType {
    name = "definitionsInOrder";
    mergeDefs = _: defs: defs;
  };
  # one whose definitions are all switched off
  settledOff = value: settled value // { isOff = true; };
  # What a module reads at a key whose definitions are all switched off: a name or description that no definition gives
  # in the end is the placeholder's (lib/types.nix `placeheldNames`).
  placeheldIn =
    fin:
    fin
    // builtins.mapAttrs (
      k: v: if fin ? ${k} && !(fin.${k}.isOff or false) then fin.${k} else v
    ) placeheldNames;
  # What the aspect at `loc` holds at `at` without its guard (`meta.unguarded`, lib/types.nix `unguardedOf`), or `fold`,
  # the definitions' own, where it holds nothing.
  heldIn =
    meta: loc: fire:
    let
      unguarded = meta.unguarded.aspect loc fire;
    in
    fold: at:
    builtins.foldl' (v: k: if builtins.isAttrs v && v ? ${k} then v.${k} else fold) unguarded (
      prelude.genList (i: builtins.elemAt at (builtins.length loc + i)) (
        builtins.length at - builtins.length loc
      )
    );
  inherit (import ./push-down.nix { inherit prelude merge; })
    standing
    standingNested
    isFinishedGuard
    layoutOf
    laidOut
    unblocked
    joined
    ;
  includesType = merge.types.listOf merge.types.raw;
  inherit (import ./place-lifted.nix { inherit prelude merge; })
    entriesOf
    arrivingIn
    hands
    ranked
    winningPriority
    lowered
    brought
    resultLower
    noteLaid
    insideLower
    bodyLower
    recordsIn
    place
    splitMarked
    survivors
    readsBeyond
    unmarked
    isLiftedNode
    tableOf
    foldedMark
    leavesOf
    mapLeaves
    writtenOver
    ;
  # The `includes` of one position from its definitions, in the order the fold takes them. A lifted node is not ranked by
  # a priority on `includes` (lib/place-lifted.nix), at any level.
  foldIncludes =
    table: taken: loc: defs:
    let
      at = loc ++ [ "includes" ];
      own' = map (
        d:
        # a loader's entries hold their own list; any other definition is a guard's body
        if d.value ? includes && !(table != null && d.value ? ${table} && hands d.value.${table}) then
          d // { value = arrivingIn d.value; }
        else
          d
      ) (map settledDepth (builtins.filter (d: builtins.isAttrs d.value) defs));
      settledDepth =
        d:
        if d.value ? includes && builtins.isAttrs d.value.includes then
          d // { value = d.value // { includes = brought d.value.includes; }; }
        else
          d;
      # A node that reads a coordinate its instance does not carry gives every value of it one answer. Until that is
      # cured, such a node is handed on only where the ordinary merge keeps its list, so no priority the author wrote is
      # overruled for content that may be another reader's. What a module function returned does not outrank it.
      serves =
        address: n:
        taken == null || !(readsBeyond table taken n) || kept ? ${builtins.toJSON address};
      kept = survivors (
        map (d: d.value.includes or (merge.mkMerge [ ])) own'
      );
      winning = winningPriority (builtins.concatMap (d: prelude.optional (d.value ? includes) d.value.includes) own');
      parts = prelude.imap0 (
        i: d:
        let
          # a fired function's result given as a definition brings the door's mark in the same table, and no entries
          own = if table != null && d.value ? ${table} && hands d.value.${table} then d.value.${table} else null;
          split = splitMarked table serves i d.value d.value.includes;
        in
        if own != null then
          {
            inherit d;
            entries = ranked winning (entriesOf own);
          }
          // prelude.optionalAttrs (d.value ? includes) { inherit (d.value) includes; }
        else if d.value ? includes then
          {
            inherit d;
            inherit (split) includes;
            entries =
              if builtins.any (n: n ? brought) (builtins.head split.entries).nodes then
                ranked winning split.entries
              else
                split.entries;
          }
        else
          {
            inherit d;
            entries = [ ];
          }
      ) own';
      ds = builtins.concatMap (p: prelude.optional (p ? includes) (p.d // { value = p.includes; })) parts;
    in
    place (
      n:
      unmarked table n
      # the slot it left, read by gen-delivery where the element cannot be delivered
      // prelude.optionalAttrs (n ? holds) {
        # a copy leaves the position it was taken from: it is no declaration of that aspect here
        meta = removeAttrs (n.meta or { }) [ "loc" ] // {
          inherit (n) holds;
        };
      }
    ) (builtins.concatMap (p: p.entries) parts) (
      merge.mergeDefs at includesType (
        ds
        ++ [
          {
            file = "<default>";
            value = merge.mkOptionDefault [ ];
          }
        ]
      )
    );
  # The `includes` of a carrier's fragments that hold no guard, folded as the content law folds them, so
  # the declared sites stand at the positions the fired list has (`facts.nix` `declInfo`).
  unconditionalIncludes =
    table: loc: g:
    let
      # a finished guard's own (`finished`, below), of which only the list is read
      finished =
        defs:
        let
          ds = map (
            d:
            if d.value ? includes then
              d // { value = d.value // { includes = lowered survives (g.meta.classKeys or [ ]) d.value.includes; }; }
            else
              d
          ) (standing loc defs);
          lists = builtins.filter (d: d.value ? includes) (prelude.reverseList ds);
        in
        if table != null && builtins.any (d: d.value ? ${table}) ds then
          ds
        else
          prelude.optional (lists != [ ]) {
            file = "<unknown>";
            value.includes = merge.mkMerge (map (d: d.value.includes) lists);
          };
    in
    foldIncludes table null loc (
      prelude.reverseList (
        standing loc (
          unblocked finished (
            laidOut g (
              i: depth:
              let
                f = builtins.elemAt g.fragments i;
              in
              prelude.optional (f.kind or null != "record") {
                file = "<unknown>";
                value = f.body;
                inherit depth;
              }
            )
          )
        )
      )
    );

  # A fired body as a definition of its aspect's own evaluation (`meta.unguarded`), which only modules read: its class
  # functions are no elements its author listed, so they are left out of `includes` there, as from what a module sees
  # beside a guard (`amViewOf`). So at every nested aspect, which is each key not in `declared`.
  listedOnly =
    table: declared: v:
    if table == null || !(builtins.isAttrs v) || (v.__guard or false) == true || v ? outPath || v ? __functor then
      v
    else if v ? contents then
      v // { contents = map (listedOnly table declared) v.contents; }
    else if v ? _type then
      v // prelude.optionalAttrs (v ? content) { content = listedOnly table declared v.content; }
    else
      builtins.mapAttrs (k: x: if builtins.elem k declared then x else listedOnly table declared x) v
      // prelude.optionalAttrs (v ? includes) {
        inherit (splitMarked table (_: _: true) 0 v v.includes) includes;
      };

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
        how: takes: args: loc: g:
        GT.fireScopedTaking how cnf (at loc) takes args (checked loc g);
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
      amSrcDefsOf = loc: view: amSrcDefsIn (amModsOf cnf.aspectModules) loc (prelude.last loc) view;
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
        # `name`: the aspect's, or the placeholder at a key whose definitions are all switched off (`orEmpty`)
        mods: loc: name: view:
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
            inherit name;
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
            depth: src: m0:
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
            map (d: {
              inherit depth;
              src = here;
              value = removeAttrs d [ "_module" ];
            }) (prelude.reverseList (amPush cfg))
            ++ builtins.concatMap (go (depth + 1) here) (v.imports or [ ]);
        in
        # `depth` counts from the aspect type's own modules; `standing` puts it in order. The parts of one module's
        # `mkMerge` are one definition, which keeps its order where definitions are turned.
        builtins.filter (d: d.value != { }) (
          builtins.concatLists (prelude.imap0 (i: m: go 0 "aspect-module source ${toString i}" m) mods)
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
                  throw "gen-aspects: aspect `${prelude.concatStringsSep "." loc}`: ${amFile loc ctx d} writes the nested key `${k}`, which no definition of the aspect authors. A position written only by an aspect module beside a guard is not built yet; author `${k}` in the aspect's own definition, or move the module's write there."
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
        valued = _: fold: _: fold;
      };
      amNoViewAt = {
        readings = { };
        shapes = { };
        unwritten = { };
        applies = _: false;
        nested = false;
        declaring = false;
        at0 = _: amNoView;
        at = _: _: amNoView;
      };
      amWalk =
        at: x:
        if builtins.isAttrs x && (x.__guard or false) == true then
          throw "gen-aspects: an aspect module's `config`, or an option's `apply`, read `${prelude.concatStringsSep "." at}`, which holds a guard by value; it fires on its own, so its value is not known to this evaluation. Read it from the instance that fires it, or hold an aspect without a guard."
        else if builtins.isAttrs x && !(x ? _type) && !(x ? outPath) && !(x ? __functor) then
          prelude.mapAttrs (k: amWalk (at ++ [ k ])) x
        else if builtins.isList x then
          prelude.imap0 (i: amWalk (at ++ [ (toString i) ])) x
        else if prelude.isFunction x && prelude.functionArgs x == { } then
          a: amWalk at (x a)
        else
          x;
      amTable = tableOf cnf;
      isNone = e: builtins.isAttrs e && e.${foldedMark} or null == "none";
      amViewOf =
        declared: viewAt: loc: V: v:
        prelude.mapAttrs (
          k: x:
          let
            at = loc ++ [ k ];
            atS = prelude.concatStringsSep "." at;
          in
          if builtins.isAttrs x && (x.__guard or false) == true then
            throw "gen-aspects: an aspect module read `config` at `${atS}`, which holds a guard that fires on its own, below the instance being fired. It takes something this reader has several of, or none (a host with two users has two values of a function of `user`), so there is no one value to read here. Take that argument in the outer function too (`{ host, user, ... }: ..`): then each has a part and a value of its own."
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
            throw "gen-aspects: an aspect module read `config.${k}` at `${atS}`, whose definitions leave no value beside the guard: the property `${x._type}` stands unresolved (such as `mkForce (mkIf false ..)`), and the aspect without a guard refuses this key too. Give `${k}` a definition that holds a value, or keep the module from reading it."
          else if k == "includes" && builtins.isList x then
            # a class function is no element its author listed: the module sees the list as written
            prelude.imap0 (
              i: e:
              if builtins.isAttrs e && (e.__guard or false) == true then
                throw "gen-aspects: an aspect module read `config.includes` element ${toString i} at `${atS}`, a guard that fires on its own, so its value is not known to this evaluation."
              else if builtins.isAttrs e && !(e ? key) && !(e ? _type) && !(e ? outPath) then
                throw "gen-aspects: an aspect module read `config.includes` element ${toString i} at `${atS}`, an element of a fired guard's body: it has no declared address in this evaluation, so its `key`, `name` and identity would differ from the delivered element's."
              else if builtins.isAttrs e && !(e ? _type) && !(e ? outPath) then
                amViewOf declared viewAt (at ++ [ (toString i) ]) amNoView (removeAttrs e [ foldedMark ])
              else
                e
            ) (
              # nor is one whose whole body is switched off, as in nixpkgs
              builtins.filter (e: !(amTable != null && isLiftedNode amTable e) && !(isNone e)) x
            )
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
          else if builtins.elem k declared && builtins.isAttrs x && (x._type or null) == settledTag then
            amWalk at x.value
          else if builtins.elem k declared then
            V.typed k (amWalk at x)
          else
            amWalk at x
        ) v;
      # A position's record (`viewAt`) with `self`, what a module mounted there reads as its `config` over the values `fin`.
      positionView =
        declared: viewAt: loc: fin:
        let
          V = if viewAt.declaring then viewAt.at loc self else viewAt.at0 loc;
          self = amViewOf declared viewAt loc V (V.defaults // fin);
        in
        {
          inherit self;
          inherit (V) valued;
        };
      # Whether the option of the declared key `k` gives its value (`viewAt.readings`, lib/types.nix `readingsOf`), or the
      # join of its definitions is the value. A loader's table holds records its own law has joined.
      optioned =
        viewAt: table: k:
        k != table && (viewAt.readings.${k} or null) != null;
      # AN UNNAMED PART IS AN ASPECT TOO, so what the aspect modules define is content of it. Whether it gets that is one
      # question, asked here: a part that holds the facts of an aspect (`meta.declared`) gets it at its own firing, by the
      # content law, like any other. `elementOf` gives a part written in a body the facts of the aspect around it (`meta`),
      # at its place in the list, `i`, which no author can write as a name. A class function is content of the aspect that
      # wrote it, and has no content of its own.
      takesContent = part: part ? lifted || (part.meta or { }) ? holds || (part.meta or { }) ? declared;
      elementOf =
        meta: i: part:
        if !(canWrite { inherit meta; }) || takesContent part && !(isDeclared part) then
          part
        # a declared aspect has what the modules gave it under its own name; here it is another element, and they are asked again (`askedAgain`)
        else if takesContent part then
          part // { meta = part.meta // { listed = (elementOf meta i { __guard = true; }).meta; }; }
        else
          let
            loc = (meta.loc or [ "<guard>" ]) ++ [
              "includes"
              "[definition 1-entry ${toString (i + 1)}]"
            ];
            file = meta.file or "<unknown>";
          in
          part
          // {
            meta = {
              inherit file;
            }
            // (part.meta or { })
            // {
              inherit loc;
              inherit (meta) declared;
              classKeys = meta.classKeys or [ ];
              table = meta.table or null;
              element = true;
            }
            // builtins.intersectAttrs {
              amSources = null;
              optionViewAt = null;
            } meta
            // prelude.optionalAttrs (meta ? unguardedAt) {
              inherit (meta) unguardedAt;
              unguarded = meta.unguardedAt loc [
                {
                  inherit file;
                  value = part;
                }
              ];
            };
          };
      isDeclared = part: (part.meta or { }) ? declared && !(part.meta ? element) && !(part ? lifted) && !(part.meta ? holds);
      # what the modules make of `given`, the content of an aspect that stands as the element `meta` says
      askedAgain =
        ask: args: meta: given:
        applied given true null [ ] [ ] ask args {
          __guard = true;
          inherit meta;
        };
      # A finished aspect a fired list holds by value, with what the modules write into it as an element. Where they write nothing it stays the
      # reference it is; where they do, it says something else than its aspect, and is content written there (facts.nix `editedCopy`).
      withListed =
        ask: args: meta: x:
        let
          r = askedAgain ask args meta {
            value = x;
            inherit (args) scope;
          };
          # A finished aspect has them whether anyone wrote them or not, so no condition is asked for its keys. What a function gave has those it
          # wrote: a `null` beside them would be a definition.
          kept = builtins.filter (k: x ? ${k}) ([ "includes" ] ++ meta.classKeys);
          # a condition that can't be read is a write: the class it stands in refuses, as anywhere
          writes =
            k:
            builtins.any (
              d:
              d.value ? ${k}
              && (
                let
                  c = builtins.tryEval (survives d.value.${k});
                in
                !c.success || c.value
              )
            ) r.written;
        in
        x
        // builtins.listToAttrs (
          map (k: {
            name = k;
            value = if writes k then r.value.${k} else x.${k};
          }) kept
          ++ map (k: {
            name = k;
            value = r.value.${k};
          }) (
            builtins.filter (k: !(builtins.elem k kept) && writes k) (
              prelude.unique (builtins.concatMap (d: builtins.attrNames d.value) r.written)
            )
          )
        );
      isListedAspect = x: builtins.isAttrs x && x ? id_hash && x ? key && (x.__guard or false) != true && !(standsInList x);
      # written in a list, and no aspect of its own (lib/types.nix `isContentCopy`)
      standsInList =
        x:
        let
          chain = (x.meta or { }).aspect-chain or null;
        in
        builtins.isList chain && chain != [ ] && builtins.elem "includes" (builtins.tail chain);
      # an element that is no aspect written there takes no content: a reference, a guard, and one switched off whole
      isBare = r: GT.isOff r || r.value ? _type || (r.value.__keyRef or false) == true || (r.value.__guard or false) == true;
      # A FINISHED ASPECT A PART GIVES has what the modules gave it under its own name. The part is another element, so they are asked
      # again, and it is content of this element, as an aspect taken over by value is content of its taker.
      asContent =
        v:
        removeAttrs v [
          "key"
          "id_hash"
        ]
        // {
          meta = removeAttrs (v.meta or { }) [
            "loc"
            "aspect-chain"
          ];
        };
      # An element a fired list holds as plain content, named or not, that no firing and no type has given anything. One with a
      # `key` of its own is told by it, and a finished aspect listed by value is that aspect.
      isPlainElement =
        table: x:
        builtins.isAttrs x
        && !(x ? key || x ? id_hash || x ? _type || x ? outPath || x ? __functor || x ? __bodyTerm || x ? ${foldedMark})
        && !((x.__guard or false) == true || (x.__keyRef or false) == true)
        && !(table != null && isLiftedNode table x);
      # Whether an aspect of a fired body holds, below a nested key, a function nobody here gave one answer: it reads what this
      # reader has several of, and stands unfired. `keys`: the declared keys, which are no nested position.
      holdsUnfired =
        keys: v:
        builtins.isAttrs v
        && (
          if (v.__guard or false) == true then
            true
          else if v ? _type then
            builtins.any (holdsUnfired keys) (v.contents or [ (v.content or null) ])
          else
            !(v ? outPath || v ? __functor)
            && builtins.any (x: x.success && holdsUnfired keys x.value) (
              map builtins.tryEval (builtins.attrValues (removeAttrs v ([ "includes" ] ++ keys)))
            )
        );
      # Whether a list of the body, at any level, holds such a function as an element. A class function is none.
      listsUnfired =
        v:
        builtins.isAttrs v
        && builtins.any (
          l:
          builtins.isList l
          && builtins.any (
            x: builtins.isAttrs x && (if (x.__guard or false) == true then !((x.meta or { }) ? holds) else !(x ? id_hash) && listsUnfired x)
          ) l
        ) (leavesOf (_: l: [ l ]) [ ] (v.includes or [ ]));
      # A PLAIN ELEMENT OF THE LIST IS AN ASPECT TOO: the content law gives it what the aspect modules define, as it does a part that
      # is a function (`elementOf`). The element is the answer; nothing is fired for it. It is done before the list is folded, so what
      # the element gets goes down with it. The value is not opened for the rest of the answer (`holds`): what it is may hang on that.
      # An element that holds an unfired function (`holdsUnfired`) is handed on without that content: a module may read the function,
      # which has no one value here, and the host was served before without the element's content. Where a list of the same body holds
      # such a function too the host was never served, so there the module runs, and its reading refuses by name.
      withElements =
        apart: how: args: g: takes: a:
        let
          besideUnfired = g.meta.besideUnfired or false || listsUnfired a.value;
        in
        if how.ask == null || !(canWrite g) then
          a
        else
          a
          // {
            value =
              if !(builtins.isAttrs a.value && a.value ? includes) then
                a.value
              else
                a.value
                // {
                  includes = mapLeaves true (
                    _: l:
                    if !(builtins.isList l) then
                      l
                    else
                      prelude.imap0 (
                        i: x:
                        let
                          # a finished aspect that a function fired in place gave (`through`)
                          finished = builtins.isAttrs x && x.${foldedMark} or null == "finished";
                          e = {
                            __guard = true;
                            meta = (elementOf g.meta i given.value).meta // {
                              inherit besideUnfired;
                            };
                          };
                          given = {
                            value = if finished then removeAttrs x [ foldedMark ] else x;
                            inherit (args) scope;
                          };
                          keys = g.meta.declared ++ g.meta.classKeys or [ ];
                          r = applied given apart null takes [ ] how.ask args e;
                        in
                        if !finished && isFinishedGuard x && !(x ? fragments) && isDeclared x then
                          elementOf g.meta i x
                        else if !finished && !(isListedAspect x) && !(isPlainElement (g.meta.table or null) x) then
                          x
                        else if !besideUnfired && holdsUnfired keys (if finished then withHeld how takes args keys given else given).value then
                          # what stands in it is content of its own; a finished or a named one is told by its value
                          if finished || x ? name then given.value else (withElements apart how args e takes given).value
                        else if finished || isListedAspect x then
                          withListed how.ask args e.meta given.value
                        else if r.folded == false then
                          r.value
                        else
                          r.value // { ${foldedMark} = r.folded; }
                      ) l
                  ) [ ] a.value.includes;
                };
          };
      # whether an aspect module can define content where this guard fires, told without firing it
      # the class keys of this vocabulary: a part has none of its own
      classKeysHere = (keyVocab cnf null).classKeys;
      canWrite = g: (g.meta or { }) ? declared && amModsOf (g.meta.amSources or cnf.aspectModules) != [ ];
      # whether such a module may read what its aspect holds: it takes `config`, or its arguments can't be told from here
      mayReadConfig =
        let
          reads =
            m:
            if prelude.isFunction m then
              let
                a = prelude.functionArgs m;
              in
              a == { } || a ? config || a ? aspect
            else if builtins.isAttrs m && builtins.isList (m.imports or [ ]) then
              # each source stands in the `imports` of its label
              builtins.any reads (m.imports or [ ])
            else
              true;
        in
        g: builtins.any reads (amModsOf (g.meta.amSources or cnf.aspectModules));
      # That value for a live key of the aspect at `loc`, from its definitions `ds` and their join `fold`; `here` is the
      # position's record. A guard held by value is handed on, to be fired by whoever reads it; an `apply`, and a module's
      # `config` (`asRead`), would take it for the aspect it stands for, so there it is refused where it is read (`amWalk`).
      valueAt =
        asRead: viewAt: here: table: loc: k: fold: ds:
        let
          at = loc ++ [ k ];
          valued = if viewAt.declaring then here.valued else viewAt.valued loc;
        in
        if !(optioned viewAt table k) then
          fold
        else if asRead || viewAt.applies k then
          valued k (amWalk at fold) (map (d: d // { value = amWalkWritten at d.value; }) ds)
        else
          valued k fold ds;
      # the same in a value still under its properties
      amWalkWritten =
        at: v:
        if !(builtins.isAttrs v && v ? _type) then
          amWalk at v
        else if v._type == "merge" then
          v // { contents = map (amWalkWritten at) v.contents; }
        else if v ? content then
          v // { content = amWalkWritten at v.content; }
        else
          v;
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
        how: takes: args: loc: f:
        if f.kind == "record" then
          asTaken how args loc f.guard (fireAt how takes args loc f.guard)
        else
          {
            value = f.body;
            inherit (args) scope;
          };
      # A function that was taken over (`ed = config.aspects.dev;` beside other definitions) is that aspect first, with what the modules write into
      # it under its own name.
      asTaken =
        how: args: loc: g: r:
        if how.ask == null || !(isDeclared g) || g.meta.loc or loc == loc || !(canWrite g) || !(builtins.isAttrs r.value) then
          r
        else
          r // { value = withListed how.ask args (g.meta // { classKeys = g.meta.classKeys or [ ]; }) r.value; };
      # `{ value; scope; }`: the firing's value, and its instantiation scope (lib/guard-term.nix
      # `fireScoped`), a carrier's the union of its surviving fragments' scopes. Their keys are nested
      # identifiers, which name the registration and the position, so two fragments share a key only
      # where they share the closure.
      # `apart`: whether the firing is an instance's (lib/guard-term.nix `fireScopedTaking`). `known`: the names the instance
      # takes, where the caller holds them and has decided the condition TRUE (a lone guard's mint, lib/instance.nix);
      # null where this firing decides both.
      # `extra`: what the instance takes beside that, so that a part inside it which reads it is fired in place.
      # The answer's `holds` says whether the body holds parts of its own, told without opening one.
      # `opened`: per definition what it opens to (`openInstance`), where the caller holds it, else null.
      applyGuardScoped = applyGuardAs false null null [ ] null;
      # A FINISHED GUARD UNDER A NESTED KEY OF A FIRED BODY (`inherit (other) sub`) is no part the door left there, so
      # nothing has fired it. Where an aspect module can read it, it is a part like any other: fired as written with what
      # the instance takes, or with what the reader has of it (`ask`). The position's own law folds what it gives.
      # `keys`: the declared keys and the class keys, which are no nested position. One guard written in this body is the
      # position's own (`nestedGuard`); a finished one says where it was placed. A key that throws refuses its reader.
      plainKeys =
        keys: v:
        if builtins.isAttrs v && !(v ? _type) && !(v ? outPath) && !(v ? __mint) && !(v ? __functor) && (v.__guard or false) != true then
          prelude.filterAttrs (_: x: x.success) (builtins.mapAttrs (_: builtins.tryEval) (removeAttrs v keys))
        else
          { };
      isFinished = v: builtins.isAttrs v && (v.__guard or false) == true && (v.meta or { }) ? loc;
      holdsFinished =
        keys: v:
        builtins.any (x: isFinished x.value || holdsFinished keys x.value) (builtins.attrValues (plainKeys keys v));
      # A LISTED ASPECT HOLDS THEM TOO (`includes = [ config.aspects.other ]`): a finished aspect whose nested key is a finished
      # guard. What is delivered is that aspect, by its own instance; only what a module of the listing one reads of it changes.
      listsHolding =
        keys: v:
        let
          xs = if builtins.isAttrs v && !(v ? _type) then v.includes or [ ] else [ ];
        in
        builtins.isList xs && builtins.any (e: isListedGuard e || isListed e && holdsFinished keys e) xs;
      isListed = e: builtins.isAttrs e && e ? id_hash && (e.__guard or false) != true;
      # the listed aspect is a finished guard itself; a class function a loader lifted into the list is no aspect
      isListedGuard = e: isFinished e && !(e ? lifted) && !(e.meta ? holds);
      # `v` with those parts as a module reads them: `apply` fires one by its own law, or answers null
      listedRead =
        keys: apply: v:
        let
          within =
            w:
            let
              xs = plainKeys keys w;
            in
            w
            // prelude.filterAttrs (_: x: x != null) (
              builtins.mapAttrs (_: x: apply x.value) (prelude.filterAttrs (_: x: isFinished x.value) xs)
            )
            // builtins.mapAttrs (_: x: within x.value) (
              prelude.filterAttrs (_: x: !(isFinished x.value) && holdsFinished keys x.value) xs
            );
        in
        # the list is opened by who reads it: a module may write `includes` from the very value it reads here
        if builtins.isAttrs v && !(v ? _type) && v ? includes then
          v
          // {
            includes =
              if !(listsHolding keys v) then
                v.includes
              else
                map (
                  e:
                  if isListedGuard e then
                    let
                      a = apply e;
                    in
                    if a == null then e else a // builtins.intersectAttrs { name = null; key = null; id_hash = null; } e
                  else if isListed e && holdsFinished keys e then
                    within e
                  else
                    e
                ) v.includes;
          }
        else
          v;
      withHeld =
        how: takes: args: keys: r:
        let
          part =
            g:
            let
              loc = g.meta.loc;
              fragments =
                g.fragments or [
                  {
                    kind = "record";
                    guard = g;
                  }
                ];
              reads = builtins.concatMap (f: GT.derivedReads cnf args.context (checked loc f.guard)) (
                builtins.filter (f: f.kind == "record") fragments
              );
              lacks = builtins.any (k: !(builtins.elem k takes)) reads;
              answer = if !lacks || how.ask == null then null else how.ask g;
              kept = builtins.filter (f: f.value != null) (
                map (dischargeFragment how (if answer == null then takes else takes ++ builtins.attrNames answer.sources) (
                  if answer == null then
                    args
                  else
                    args
                    // {
                      context = args.context // answer.context;
                      sources = args.sources // answer.sources;
                    }
                ) loc) fragments
              );
            in
            {
              gone = answer != null && answer.nobody or false;
              value = if lacks && answer == null || kept == [ ] then g else merge.mkMerge (map (f: f.value) kept);
            };
          raw = r.raw or r.value;
          go =
            w: v:
            let
              xs = plainKeys keys w;
              parts = builtins.mapAttrs (_: x: part x.value) (prelude.filterAttrs (_: x: isFinished x.value) xs);
              below = builtins.mapAttrs (k: x: go x.value v.${k}) (prelude.filterAttrs (_: x: holdsFinished keys x.value) xs);
            in
            removeAttrs v (builtins.attrNames (prelude.filterAttrs (_: x: x.gone) parts))
            // builtins.mapAttrs (_: x: x.value) (prelude.filterAttrs (_: x: !x.gone) parts)
            // below;
        in
        if holdsFinished keys raw then
          r
          // {
            value = go raw r.value;
            holds = true;
          }
        else if listsHolding keys raw then
          r // { holds = true; }
        else
          r;
      applyGuardAs = applied null;
      # `fired`: the firing's own answer, where the caller holds it and asks for the content law alone (`through`), else null.
      applied =
        let
          # A guard carrier's content law over its survivors: the position's DECLARED law (ADR-0039, T4 the
          # reference; Artemis 01MAGVJFBS), read from first-order facts the carrier holds (`meta.classKeys`,
          # `meta.declared`; lib/types.nix `mkGuardCarrier`). Over plain-attrset survivors, per key:
          # - a class key folds by the class's declared type (`classContentType`), so its survivors stay
          #   separate module definitions, each with its own `_file`, as T4's do;
          # - `includes` folds by `listOf raw`, which concatenates; elements are carried as written;
          # - any other declared key whose definitions are all switched off reads what the aspect holds there without
          #   a guard (`unguarded`, lib/types.nix `mkGuardCarrier`);
          # - any other declared key (a channel, a facet, `meta`, ...) is what its option makes of its definitions, type and
          #   `apply` (lib/types.nix `readingsOf`), or, where the option says nothing about several, their join as
          #   `anything` joins them: its payload is not an aspect position, whatever key names it holds;
          # - an undeclared key is a nested aspect position (the freeform slot) and folds by this same law.
          # Survivors that are not all plain attrsets (a scalar or list body, a construction carrying
          # `__mint`, a mix) take `anything` whole.
          # ORDER: an aspect is a module evaluation, which reads its definitions last first, once per level.
          # The law turns the list once per level too, for every key, so each fold receives what T4's receives:
          # the definitions in T4's order, each with the priorities it was written with. Known gap: reading one
          # class key can force a sibling that throws.
          # `lent`: what the instance at `root` holds and this fold is not given (a lone guard's other keys), for the
          # options that read it.
          # The law answers `{ out; read; }`: what is handed out, and what an aspect module reads as its `config`, where each
          # switched-off key is marked as settled. The definitions and the values are shared.
          # 32jgz: `hook loc fin ds` adds the aspect modules' definitions at a NESTED authored position (below
          # the root), read against that position's own final value; `amMeta` rides into a nested carrier's meta
          contentLaw =
            heldAt: lent: hook: amMeta: table: taken: classKeys: declared: functions: contributed: root:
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
              # A module's class value under a condition that refuses to be read (`undecided`) keeps the condition, inside a
              # module: the class it stands in refuses, and nothing else at the node does.
              stillAsked = d: if d.fromAspectModule or false && undecided d.value then d // { value.imports = [ d.value ]; } else d;
              undecided =
                v:
                builtins.isAttrs v
                && (v._type or null) == "if"
                && (
                  let
                    c = builtins.tryEval v.condition;
                  in
                  !c.success || c.value == true && undecided v.content
                );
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
                          depth = d.stood or 0;
                        }
                      ]
                    else if d.value ? fragments then
                      prelude.imap0 (i: f: {
                        inherit f;
                        file = builtins.elemAt (d.value.meta.files or (map (_: d.file) d.value.fragments)) i;
                      }) d.value.fragments
                    else
                      let
                        below = builtins.genList (i: builtins.elemAt loc (builtins.length root + i)) (
                          builtins.length loc - builtins.length root
                        );
                        vocab = keyVocab cnf declared;
                        # the position's own judgement: below a listed freeform key nothing is gated, and a value written
                        # straight below an undeclared key is an orphan leaf
                        g = GT.checkGuardIn (
                          vocab
                          // {
                            closedKeys = vocab.closedKeys && !(builtins.any (k: builtins.elem k vocab.freeformKeys) below);
                            nesting = {
                              anchor = root;
                              deep = true;
                            };
                          }
                        ) loc cnf (at loc) d.value;
                      in
                      [
                        {
                          f = {
                            kind = "record";
                            guard = g;
                            inherit (g) condition body __mint;
                          };
                          inherit (d) file;
                          depth = d.stood or 0;
                        }
                      ];
                  fs = builtins.concatMap fragmentsOf defs;
                  byValue = builtins.any (d: isFinishedGuard d.value) defs;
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
                        table
                        ;
                      # fired by whoever reads it, for that reader's own context: no instance is shared
                      nested = true;
                      files = map (x: x.file) fs;
                      # how deep each stood, for the order it is fired in
                      ${if byValue then null else "depths"} = map (x: x.depth) fs;
                      ${if byValue then "layout" else null} = map (
                        d: if isFinishedGuard d.value then layoutOf (d.stood or 0) d.value else d.stood or 0
                      ) defs;
                      # the reading without a guard is this position's own
                      ${if amMeta ? unguardedAt then "unguarded" else null} = amMeta.unguardedAt loc defs;
                    };
                  };
              # The definitions `parts` of a key beside its default, which stands as a definition: without those that are weaker, and
              # so for each field of a submodule, whose default holds them all. The `default` is looked at only where something
              # is weaker: it may throw. Null says that nobody wrote, and outranks nothing.
              overDefault =
                default: shape: at: parts:
                let
                  p = strongest parts;
                  through = merge.mergeDefs at inOrder (map (d: { inherit (d) file value; }) parts);
                  names = prelude.unique (builtins.concatMap (d: builtins.attrNames d.value) through);
                in
                if p == null then
                  parts
                else if p > 100 then
                  if default == null then parts else [ (builtins.head parts // { value = default; }) ]
                else if
                  shape != null
                  && shape ? fields
                  && !(shape.grouped or false)
                  && builtins.all (
                    d: builtins.isAttrs d.value && !(d.value ? _type) && !(d.value ? __functor)
                  ) through
                  && builtins.all (k: shape.fields ? ${k}) names
                then
                  [
                    (
                      builtins.head parts
                      // {
                        value = prelude.genAttrs names (
                          k:
                          joined (
                            map (d: d.value) (
                              overDefault (fieldOf default k) shape.fields.${k}.shape (at ++ [ k ]) (
                                # a submodule reads its definitions last first
                                builtins.concatMap (
                                  d: prelude.optional (d.value ? ${k}) (d // { value = d.value.${k}; })
                                ) (prelude.reverseList through)
                              )
                            )
                          )
                        );
                      }
                    )
                  ]
                else
                  parts;
              # what a submodule's default holds at a field: its own value, else what the field's own option gives
              fieldOf = default: k: if !(builtins.isAttrs default) then null else default.${k} or (merge.mkMerge [ ]);
              standingHere = loc: if loc == root then standing loc else standingNested loc;
              # A FINISHED GUARD TAKEN BY VALUE, `defs` what is left of it here: one definition, whose parts keep their order
              # at every level. So each key is folded among its own definitions, as it is in the finished value, a declared
              # one by its option's type: what stands deeper in them (a function's result, a module in a submodule) passes
              # nothing beside the guard, and a priority or an order there is settled. `includes` and a key whose type says
              # nothing about several definitions join them, and there a priority still ranks. Handed over as one
              # definition, so a guard that takes this one in turn reads nothing twice; only the definitions with a loader's
              # table stay apart, because each entry there belongs to its own list.
              finished =
                loc: defs:
                let
                  ds = standingHere loc defs;
                  handing = table != null && builtins.any (d: d.value ? ${table}) ds;
                  apart = {
                    includes = null;
                    ${table} = null;
                  };
                  names = prelude.unique (builtins.concatMap (d: builtins.attrNames d.value) ds);
                  keys = builtins.filter (k: k != takenMark && !(handing && apart ? ${k})) names;
                  # turned, as the content law hands a key's definitions on
                  turned = prelude.reverseList ds;
                  valueOf =
                    k:
                    let
                      at = loc ++ [ k ];
                      parts = builtins.concatMap (
                        d:
                        prelude.optional (d.value ? ${k}) {
                          inherit (d) file;
                          value = if k == "includes" then lowered survives classKeys d.value.${k} else d.value.${k};
                          done = d.value ? ${takenMark} && survives d.value.${k};
                        }
                      ) turned;
                    in
                    if !(builtins.any (d: survives d.value) parts) then
                      joined (map (d: d.value) parts)
                    # taken here in turn from a finished guard that does not hold the key: its default stands (`takenMark`)
                    else if
                      viewAt.unwritten ? ${k}
                      && builtins.any (d: d.value ? ${takenMark}) ds
                      && !(builtins.any (p: p.done) parts)
                    then
                      viewAt.merged loc k (overDefault viewAt.unwritten.${k} (viewAt.shapes.${k} or null) at parts)
                    else if builtins.elem k classKeys then
                      merge.mergeDefs at classContentType parts
                    else if k != "includes" && k != table && !(builtins.elem k declared) then
                      joined (merge.mergeDefs at finishedType parts)
                    else if
                      k != "includes"
                      && builtins.elem (viewAt.readings.${k} or null) [
                        "merged"
                        "evaluated"
                      ]
                    then
                      handOn (viewAt.shapes.${k} or null) (viewAt.merged loc k) at parts
                    else if k == "includes" then
                      merge.mkMerge (map (d: d.value) parts)
                    else
                      joined (map (d: d.value) parts);
                in
                # none of it fires here: it still holds its defaults
                if ds == [ ] && loc == root then
                  [
                    {
                      file = "<unknown>";
                      value.${takenMark} = true;
                    }
                  ]
                else if
                  ds == [ ]
                  || builtins.any (
                    d: !(builtins.isAttrs d.value) || isGuardValue d.value || d.value ? __mint || d.value ? outPath
                  ) ds
                then
                  ds
                else
                  (
                    if handing then
                      map
                        (
                          d:
                          d
                          // {
                            value =
                              builtins.intersectAttrs apart d.value
                              // prelude.optionalAttrs (d.value ? includes) {
                                includes = lowered survives classKeys d.value.includes;
                              };
                          }
                        )
                        (
                        builtins.filter (d: d.value ? includes || d.value ? ${table}) ds
                      )
                    else
                      [ ]
                  )
                  ++ [
                    {
                      inherit (builtins.head ds) file;
                      value = prelude.genAttrs keys valueOf // {
                        ${takenMark} = true;
                      };
                    }
                  ];
              # a nested key of it: the values it stands for, in order
              finishedType = merge.types.defineType {
                name = "aspectFinishedGuard";
                mergeDefs =
                  loc: defs:
                  let
                    ds = standingNested loc defs;
                  in
                  if builtins.any (d: isGuardValue d.value) ds then
                    [ (nestedGuard loc ds) ]
                  else
                    map (d: d.value) (finished loc defs);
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
                    ds = standingNested loc defs0;
                    plain = builtins.all (
                      d:
                      builtins.isAttrs d.value
                      && (d.value.__guard or false) != true
                      && !(d.value ? _type)
                      && !(d.value ? __mint)
                      && !(d.value ? outPath)
                    ) ds;
                  in
                  if ds == [ ] || !plain then
                    lawCore loc defs0
                  else
                    let
                      ms = hook loc both.read ds;
                      # the type's own modules are read before the definitions of their depth
                      both = lawCore loc (ms ++ defs0);
                    in
                    both;
              lawCore =
                loc: defs0:
                let
                  one = v: {
                    out = v;
                    read = v;
                  };
                  # A definition may be an aspect UNDER a property once its own priority is taken off
                  # (`mkForce (mkMerge [ .. ])`), or a module function's result: its keys are read as T4's
                  # evaluation reads them.
                  defs1' =
                    let
                      ds = standingHere loc defs0;
                    in
                    if ds == [ ] then [ ((builtins.head defs0) // { value = { }; }) ] else ds;
                  held = builtins.any (d: builtins.isAttrs d.value && d.value ? ${takenMark}) defs1';
                  defs1 =
                    if held then
                      map (
                        d: if builtins.isAttrs d.value then d // { value = removeAttrs d.value [ takenMark ]; } else d
                      ) defs1'
                    else
                      defs1';
                  # The table's handed entries are placed in `includes`; its registrations stay a key of the content.
                  defs =
                    if table == null || !(builtins.any (d: builtins.isAttrs d.value && d.value ? ${table}) defs1) then
                      defs1
                    else
                      map (
                        d:
                        if builtins.isAttrs d.value && d.value ? ${table} then
                          (
                            let
                              r = recordsIn d.value.${table};
                            in
                            d // { value = removeAttrs d.value [ table ] // prelude.optionalAttrs (r != null) { ${table} = r; }; }
                          )
                        else
                          d
                      ) defs1;
                  whole = prelude.reverseList defs1;
                  turned = prelude.reverseList defs;
                in
                if loc != root && builtins.any (d: isGuardValue d.value) defs then
                  # A guard among the definitions of a nested key: the value is the guard, or the carrier, the key holds
                  # where no guard stands above it (lib/types.nix `mkGuardCarrier`), to be fired where it is read. Folded
                  # as an attrset, the guard's own keys and a sibling's would be one record and the sibling lost.
                  one (nestedGuard loc defs1)
                else if
                  builtins.all (d: builtins.isAttrs d.value) defs
                  && !((builtins.head defs).value ? __mint && builtins.all (d: d.value ? __mint) defs)
                then
                  let
                    entries = map (
                      k:
                      let
                        at = loc ++ [ k ];
                        written = builtins.concatMap (
                          d: if d.value ? ${k} then [ (d // { value = d.value.${k}; }) ] else [ ]
                        ) turned;
                        ds =
                          if
                            held
                            && viewAt.unwritten ? ${k}
                            && !(builtins.any (
                              d: d.value ? ${takenMark} && d.value ? ${k} && survives d.value.${k}
                            ) defs1')
                            && strongest written != null
                          then
                            overDefault viewAt.unwritten.${k} (viewAt.shapes.${k} or null) at written
                          else
                            written;
                      in
                      rec {
                        inherit ds;
                        name = k;
                        value =
                          if builtins.elem k classKeys then
                            complete at k ds (merge.mergeDefs at classContentType (map stillAsked ds))
                          else if k == "includes" then
                            complete at k ds (foldIncludes table taken loc whole)
                          # nobody defines it in the end: what the aspect reads there without a guard (its option's
                          # default, `apply` and check, or an aspect module's own definition)
                          else if builtins.elem k declared && switchedOff ds then
                            heldAt fold at
                          else if builtins.elem k declared then
                            valueAt false viewAt here table loc k fold ds
                          else
                            nested.out;
                        fold = complete at k ds (merge.mergeDefs at merge.types.anything ds);
                        # a nested position is folded once, for what the aspect holds and for what a module reads
                        nested =
                          let
                            own = orEmpty k ds;
                          in
                          # the mark does not pass gen-merge's spine, and one empty definition needs none
                          if (builtins.head own).isOff or false then
                            (
                              let
                                r = law at own;
                              in
                              r // { read = placeheldIn r.read; }
                            )
                          else
                            merge.mergeDefs at self own;
                      }
                    ) (
                      let
                        ks = prelude.unique (builtins.concatMap (d: builtins.attrNames d.value) defs);
                      in
                      # a definition that handed nodes over has an `includes`, written or not
                      if table != null && builtins.any (d: d.value ? ${table} && hands d.value.${table}) whole then
                        prelude.unique (ks ++ [ "includes" ])
                      else
                        ks
                    );
                    # what the position's options see as their `config`
                    here = positionView declared viewAt loc (if loc == root then lent // read else read);
                    read = builtins.listToAttrs (
                      map (e: {
                        inherit (e) name;
                        value =
                          if builtins.elem e.name classKeys || e.name == "includes" then
                            e.value
                          else if !(builtins.elem e.name declared) then
                            e.nested.read
                          else if !(switchedOff e.ds) && !(optioned viewAt table e.name) then
                            e.value
                          else if switchedOff e.ds then
                            settledOff e.value
                          else if viewAt.applies e.name then
                            settled e.value
                          else
                            settled (valueAt true viewAt here table loc e.name e.fold e.ds);
                      }) entries
                    );
                  in
                  {
                    out = builtins.listToAttrs entries;
                    inherit read;
                  }
                else
                  one (merge.types.anything.merge loc defs);
              viewAt = amMeta.optionViewAt or amNoViewAt;
              self = merge.types.defineType {
                name = "aspectGuardContent";
                mergeDefs = law;
              };
            in
            loc: defs:
            law loc (unblocked (finished loc) defs);
        in
        fired: apart: opened: known: extra: ask: args: g:
        let
          how = {
            inherit apart ask resultLower;
            element =
              let
                # an element of the body's own list, or of one in it, in an instance: `labelEntry` reaches it and takes the mark off
                marks =
                  pos:
                  ask != null
                  && builtins.all (s: !(builtins.isString s) || s == "includes" || s == "content" || s == "contents") pos;
              in
              {
                none = pos: v: if marks pos then v // { ${foldedMark} = "none"; } else v;
                through =
                  pos: part: takes: args: r:
                  let
                    e = elementOf (g.meta or { }) (prelude.last pos) part;
                    x = applied r apart null takes [ ] ask args e;
                    folded = x.folded or (e ? fragments);
                  in
                  if !(e ? meta.element) then
                    r.value
                  # `withElements` gives it its content, where it can see the list it stands in
                  else if marks pos && builtins.isAttrs r.value && r.value ? id_hash && !(isBare r) then
                    r.value // { ${foldedMark} = "finished"; }
                  else if marks pos && builtins.isAttrs x.value && folded != false then
                    x.value // { ${foldedMark} = folded; }
                  else
                    x.value;
              };
            wide = extra != [ ];
          };
          listedAs =
            takes:
            listedRead ((g.meta.declared or [ ]) ++ g.meta.classKeys or [ ]) (
              x:
              let
                reads = builtins.concatMap (f: GT.derivedReads cnf args.context (checked x.meta.loc f.guard)) (
                  builtins.filter (f: f.kind == "record") (
                    x.fragments or [
                      {
                        kind = "record";
                        guard = x;
                      }
                    ]
                  )
                );
                lacks = builtins.any (k: !(builtins.elem k takes)) reads;
                answer = if !lacks || ask == null then null else ask x;
              in
              if lacks && answer == null || answer != null && answer.nobody or false then
                null
              else
                (applyGuardAs apart null null (takes ++ builtins.attrNames (answer.sources or { })) ask (
                  if answer == null then
                    args
                  else
                    args
                    // {
                      context = args.context // answer.context;
                      sources = args.sources // answer.sources;
                    }
                ) x).value
            );
        in
        if g ? fragments then
          let
            loc = g.meta.loc or [ "<guard-carrier>" ];
            files = g.meta.files or (map (_: null) g.fragments);
            # The carrier instance's formals: the union over its record fragments (`lib/instance.nix`).
            takes = prelude.unique (
              builtins.concatMap (f: GT.instanceTakes cnf args.context (checked loc f.guard)) (
                builtins.filter (f: f.kind == "record") g.fragments
              )
              ++ extra
            );
            fireFragment =
              own: f:
              (if gMods == [ ] then (r: r) else r: withElements apart how args g takes (withHeld how takes args (declaredG ++ g.meta.classKeys or [ ]) r)) (
                dischargeFragment (how // own) takes args loc f
              );
            fired = prelude.genList (i: {
              r =
                let
                  r = fireFragment (if opened == null then { } else { opened = builtins.elemAt opened i; }) (
                    builtins.elemAt g.fragments i
                  );
                in
                let
                  w = noteLaid classKeysHere r.value;
                  # what a function gave; any other definition went through the merge of its aspect already
                  v =
                    if (builtins.elemAt g.fragments i).kind == "record" && builtins.isAttrs w && w ? id_hash && w ? includes then w // { includes = insideLower classKeysHere w.includes; } else w;
                in
                r // { value = if g.meta.laidInside or false then bodyLower 1 (g.meta.classKeys or [ ]) v else v; };
              file = builtins.elemAt files i;
              depth = if g.meta ? depths then builtins.elemAt g.meta.depths i else 0;
            }) (builtins.length g.fragments);
            kept = builtins.filter (x: x.r.value != null) fired;
            survivors = map (x: x.r) kept;
            # 32jgz content half: the aspect modules at the reached instance, and at each nested authored position
            gMods = amModsOf (g.meta.amSources or cnf.aspectModules);
            declaredG = g.meta.declared or [ ];
            viewAt = g.meta.optionViewAt or amNoViewAt;
            modsAt =
              l: name: fin: authored:
              map
                (d: {
                  file = amFile l args.context d;
                  inherit (d) value;
                  # imported by the aspect type: one level lower where the aspect is declared than where it is nested
                  depth = d.depth + (if l != loc || viewAt.nested || g.meta.nested or false then 0 else 1);
                  fromAspectModule = true;
                })
                (
                  amShape declaredG authored l args.context (amSrcDefsIn gMods l name (positionView declaredG viewAt l (if l == loc then listedAs takes fin else fin)).self)
                );
            hook =
              if gMods == [ ] then
                null
              else
                l: fin: ds:
                let
                  off = builtins.any (d: d.isOff or false) ds;
                in
                modsAt l (if off then placeholderName else prelude.last l) (if off then placeheldIn fin else fin) (
                  prelude.unique (builtins.concatMap (d: builtins.attrNames d.value) ds)
                );
            amMeta = prelude.filterAttrs (
              k: _:
              builtins.elem k [
                "amSources"
                "optionViewAt"
                "unguardedAt"
              ]
            ) g.meta;
            defOf = depth: x: {
              file = if x.file != null then x.file else g.meta.file or "<unknown>";
              value = x.r.value;
              inherit depth;
            };
            # flat, for the keys the aspect's author wrote
            keptDefs = map (x: defOf x.depth x) kept;
            # the same, a finished guard's together
            laid =
              if g.meta ? layout then
                laidOut g (
                  i: depth:
                  let
                    x = builtins.elemAt fired i;
                  in
                  prelude.optional (x.r.value != null) (defOf depth x)
                )
              else
                keptDefs;
            authoredTop = prelude.unique (
              builtins.concatMap (
                d: if builtins.isAttrs d.value then builtins.attrNames d.value else [ ]
              ) (standing loc keptDefs)
            );
            firedBody =
              f:
              listedOnly (g.meta.table or null) ([ "includes" ] ++ g.meta.classKeys or [ ] ++ g.meta.declared or [ ]) (
                listedAs takes (fireFragment { } f).value
              );
            both =
              contentLaw
                (heldIn g.meta loc firedBody)
                { }
                hook
                amMeta
                (g.meta.table or null)
                (if g.meta.nested or false then null else takes)
                (g.meta.classKeys or [ ])
                declaredG
                (g.meta.functions or false)
                (g.meta.contributed or { })
                loc
                loc
                given;
            final = both.out;
            # The priority under which this instance defines `k`, null where it does not: the other definitions of the aspect, which
            # stand in instances of their own, are ranked against it (lib/instance.nix `rivals`). A finished guard was settled.
            ranks =
              k:
              let
                priorityOf =
                  d:
                  if d ? block then
                    prelude.optional (builtins.any (d: priorityOf d != [ ]) d.block) 100
                  else
                    prelude.optional (builtins.isAttrs d.value && d.value ? ${k} && survives d.value.${k}) (winningPriority [ d.value.${k} ]);
                ps = builtins.concatMap priorityOf (
                  builtins.concatMap (d: if d ? block then [ d ] else standing loc [ d ]) given
                );
              in
              if ps == [ ] then null else builtins.foldl' (a: p: if p < a then p else a) (builtins.head ps) ps;
            given =
              if gMods == [ ] then laid else modsAt loc (prelude.last loc) stated authoredTop ++ laid;
            # What a module reads of the aspect: of an instance that holds some of its definitions, the others that hold here too.
            cut = builtins.any (f: f ? stated) g.fragments;
            stated =
              if cut then
                (applied null apart null known extra ask args (g // { fragments = map (f: f.stated or f) g.fragments; })).read
              else
                both.read;
            # what a copy of this aspect wrote over it where it is listed (`config.aspects.f // { .. }`)
            written = builtins.intersectAttrs (prelude.genAttrs ([ "includes" ] ++ g.meta.classKeys or [ ]) (_: null)) g;
          in
          {
            value =
              if written != { } then
                writtenOver (g.meta.classKeys or [ ]) written (if survivors == [ ] then { } else final)
              else if survivors == [ ] then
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
            holds = builtins.any (x: x.r.holds or false) fired;
            inherit ranks;
            inherit (both) read;
            ${if cut then "stated" else null} = stated;
          }
        else if (g.__guard or false) == true then
          let
            loc = g.meta.loc or [ "<guard>" ];
            r = (r: r // { value = noteLaid classKeysHere r.value; }) ((if gMods == [ ] then (r: r) else r: withElements apart how args g instanceTakes (withHeld how instanceTakes args (declaredG ++ g.meta.classKeys or [ ]) r)) (
              if fired != null then
                fired
              else if known == null then
                fireAt (how // opening) (if extra == [ ] then null else instanceTakes) args loc g
              else
                fireAt (how // opening // { decided = true; }) instanceTakes args loc g
            ));
            opening = if opened == null then { } else { opened = builtins.head opened; };
            # 32jgz content half at a lone guard: the keys a module defines and the body's nested positions meet the
            # content law; every other key of the body stays as fired
            gMods = amModsOf (g.meta.amSources or cnf.aspectModules);
            declaredG = g.meta.declared or [ ];
            viewAt = g.meta.optionViewAt or amNoViewAt;
            modsAt =
              l: name: fin: authored:
              map
                (d: {
                  file = amFile l args.context d;
                  inherit (d) value;
                  # imported by the aspect type: one level lower where the aspect is declared than where it is nested
                  depth = d.depth + (if l != loc || viewAt.nested || g.meta.nested or false then 0 else 1);
                  fromAspectModule = true;
                })
                (
                  amShape declaredG authored l args.context (amSrcDefsIn gMods l name (positionView declaredG viewAt l (if l == loc then listedAs instanceTakes fin else fin)).self)
                );
            hook =
              if gMods == [ ] then
                null
              else
                l: fin: ds:
                let
                  off = builtins.any (d: d.isOff or false) ds;
                in
                modsAt l (if off then placeholderName else prelude.last l) (if off then placeheldIn fin else fin) (
                  prelude.unique (builtins.concatMap (d: builtins.attrNames d.value) ds)
                );
            amMeta = prelude.filterAttrs (
              k: _:
              builtins.elem k [
                "amSources"
                "optionViewAt"
                "unguardedAt"
              ]
            ) g.meta;
            body = if builtins.isAttrs r.value then r.value else { };
            instanceTakes =
              (if known == null then GT.instanceTakes cnf args.context (checked loc g) else known) ++ extra;
            firedBody =
              f:
              listedOnly (g.meta.table or null) ([ "includes" ] ++ g.meta.classKeys or [ ] ++ g.meta.declared or [ ])
                (listedAs instanceTakes (
                  withHeld how instanceTakes args (declaredG ++ g.meta.classKeys or [ ]) (
                    fireAt how (if extra == [ ] then null else instanceTakes) args loc f.guard
                  )
                ).value);
            heldAt = heldIn g.meta loc firedBody;
            # a declared key the body holds, and no module defines, is read as in a carrier: switched off, without the
            # guard; standing, through its option where that changes it, and else handed on as fired
            payloadRead =
              asRead: v:
              let
                payloads = prelude.filterAttrs (
                  k: _:
                  builtins.elem k declaredG
                  && k != "includes"
                  && !(builtins.elem k g.meta.classKeys)
                  && !(mkeys ? ${k})
                ) body;
              in
              if payloads == { } then
                v
              else
                v
                // builtins.mapAttrs (
                  k: x:
                  let
                    at = loc ++ [ k ];
                  in
                  if survives x && !(optioned viewAt (g.meta.table or null) k) then
                    x
                  else
                    let
                      ds = [
                        {
                          file = g.meta.file or "<unknown>";
                          value = x;
                        }
                      ];
                      fold = merge.mergeDefs at merge.types.anything ds;
                      value =
                        if survives x then
                          valueAt asRead viewAt here (g.meta.table or null) loc k fold ds
                        else
                          heldAt fold at;
                    in
                    if !asRead then
                      value
                    else if survives x then
                      settled value
                    else
                      settledOff value
                ) payloads;
            read = payloadRead true (finAs true);
            here = positionView declaredG viewAt loc read;
            msr = if gMods == [ ] then [ ] else modsAt loc (prelude.last loc) (g.meta.stated or read) (builtins.attrNames body);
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
            finAs = asRead: body // (if asRead then both.read else both.out);
            both =
              contentLaw heldAt read hook amMeta (g.meta.table or null) instanceTakes (g.meta.classKeys or [ ]) declaredG false { } loc loc
                (
                  msr
                  ++ [
                    {
                      file = g.meta.file or "<unknown>";
                      value = builtins.intersectAttrs mkeys body;
                    }
                  ]
                );
          in
          # `holds` is told by the firing itself: the value may hang on what is asked with it (lib/instance.nix `open`)
          r
          // {
            value =
              if !((g.meta or { }) ? declared) || !(builtins.isAttrs r.value) || g.meta ? element && isBare r then
                r.value
              else if gMods != [ ] && g.meta ? element && r.value ? id_hash then
                asContent (payloadRead false (if mkeys == { } then r.value else finAs false))
              else
                payloadRead false (if mkeys == { } then r.value else finAs false);
            # what the aspect modules defined here (`withListed`)
            written = msr;
            # for `labelEntry` (lib/types.nix): the class keys whose values the content law has folded, those an aspect
            # module defines too; every other one is the body's, as fired
            folded =
              if gMods == [ ] || !((g.meta or { }) ? declared) || !(builtins.isAttrs r.value) || g.meta ? element && isBare r then
                false
              else
                k: mkeys ? ${k};
          }
        # A context closure has no arm here (den-hoag-lwbb1 stage 2b): it crosses the gen-rules door.
        else if prelude.isFunction g then
          throw "gen-aspects.guard: applyGuard: a context closure was handed where a guard record belongs. gen-aspects holds first-order guards only; a closure crosses the gen-rules door. Declare the aspect through the framework's surface, or write it as a guard term (`guard (pred.has <coordinate>) <body>`)."
        else
          throw "gen-aspects.guard: applyGuard: not a guard record";
      applyGuardWithCore = args: g: (applyGuardScoped args g).value;
    in
    {
      applyGuardScopedCore = applyGuardAs true null null [ ] null;
      fireInstance = applyGuardAs true;
      inherit elementOf takesContent askedAgain mayReadConfig classKeysHere;
      # what each definition opens to at `args` (lib/guard-term.nix `openedAt`)
      openInstance =
        args: g:
        let
          open = loc: v: GT.openedAt cnf (at loc) args (checked loc v);
        in
        if g ? fragments then
          map (f: if f.kind == "record" then open (g.meta.loc or [ "<guard-carrier>" ]) f.guard else null) g.fragments
        else
          [ (open (g.meta.loc or [ "<guard>" ]) g) ];
      inherit canWrite;
      inherit
        pred
        guard
        fires
        ;
      applyGuardWith = firingRecord (args: applyGuardWithCore args);
      applyGuardScoped = firingRecord (args: g: removeAttrs (applyGuardScoped args g) [ "chained" "folded" "holds" "ranks" "raw" "read" "stated" ]);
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
    cnf: removeAttrs (guardVocabOf cnf) [
        "applyGuardScopedCore"
        "fireInstance"
        "openInstance"
        "canWrite"
        "askedAgain"
        "mayReadConfig"
        "elementOf"
        "takesContent"
      ]
  );
}
