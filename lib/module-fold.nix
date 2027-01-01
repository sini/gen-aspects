# WHAT AN ASPECT'S MODULES SAY HOLDS FOR EVERY INSTANCE OF IT. A plain aspect mounts them in its submodule (lib/types.nix
# `aspectSubmoduleAt`): the aspect modules, each facet entry's `module` and the schema's definitions module. A guard
# record is no submodule, so the definitions that fired are folded here by that same submodule, once, in the order they
# were written, with their files and priorities. A record carries the type's own account of its
# modules (lib/module-account.nix) in the vocabulary it was checked under; where none may write anything, the firing keeps its own law
# (lib/content-law.nix).
{
  prelude,
  merge,
  hasClassContent,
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
      e
      // {
        includes =
          let
            list = classFunctions.listAlone e.includes;
          in
          if list == null then merge.mkMerge [ ] else overLists hold list;
        # as it was written, for the functions in its list (`release`)
        meta = (if builtins.isAttrs (e.meta or null) then e.meta else { }) // {
          __written = e;
        };
      }
    else
      e
  );
  # A function or a guard in the list of a plain definition beside a guard has no node of its own, and neither has one in an
  # aspect written in place there. So it names none: its instance holds it as one that nobody can apply, which whoever
  # reads a class is told (gen-delivery), and the relation is served.
  placedIn = e: builtins.elem "includes" (builtins.tail (e.meta.loc or [ "" ]));
  unplaced =
    e:
    if !(builtins.isAttrs e) then
      e
    else if isGuard e then
      if placedIn e && !(e ? __part) && !(e ? fragments) then
        e // { meta = removeAttrs e.meta [ "loc" ]; }
      else
        e
    else if isTyped e && e ? includes && placedIn e then
      e // { includes = map unplaced e.includes; }
    else
      e;
  # A child that was typed here has its place under the instance, as an element of a fired body has: it is keyed by the
  # relation, never by a position of this fold. One with a name is keyed by where its name is written. A child with a
  # function at a class key is folded as any definition with one is, for its classes and its list.
  release =
    { modules, vocab }@at:
    e:
    if isHeld e then
      unplaced (classFunctions.unmarked e.fired)
    # A guard that a module writes here is no declaration of the tree. It is a part of the instance, decided for each who
    # reads it, as a function in a fired list is (lib/instance.nix `innerAt`).
    else if builtins.isAttrs e && isGuard e && placedIn e then
      let
        guard = removeAttrs e [ "meta" ];
      in
      guard
      // {
        __part = {
          inherit guard;
          scope = { };
        };
      }
    else if builtins.isAttrs e && isTyped e && !(isGuard e) && placedIn e then
      let
        written = e.meta.__written or { };
        folded =
          (fold
            {
              inherit modules;
              vocab = vocab // {
                nesting = null;
              };
              meta = { };
              inherit (e.meta) loc;
              inherit (e) name;
              beside = [ ];
            }
            [
              {
                file = "<unknown-file>";
                value = written;
              }
            ]
          ).entry;
        child =
          if classFunctions.liftedIn (written.includes or [ ]) == [ ] then
            e // { includes = map (release at) e.includes; }
          else
            e
            // builtins.intersectAttrs (prelude.genAttrs vocab.classKeys (_: null)) folded
            // {
              inherit (folded) includes;
            };
        meta = removeAttrs e.meta [ "__written" ];
      in
      if e.meta ? sighting then
        child
        // {
          meta =
            if e.meta ? __written then
              meta
              // {
                sighting = e.meta.sighting // {
                  value = written // {
                    includes = overLists hold written.includes;
                  };
                };
              }
            else
              meta;
        }
      else
        removeAttrs child [
          "id_hash"
          "key"
          "name"
        ]
        // {
          meta = removeAttrs meta [ "loc" ];
        }
    else
      e;
  # the definitions' nested keys hold lists of the same kind. Nothing is delivered from one in a fired body.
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
          map (
            e:
            if isHeld e then
              classFunctions.unmarked e.fired
            else if builtins.isAttrs e && e.meta or { } ? __written then
              e // { meta = removeAttrs e.meta [ "__written" ]; }
            else
              e
          ) x
        else if kind k == "nested" then
          nestedRelease kind x
        else
          x
      ) v
    else
      v;

  refusal =
    loc: k:
    throw "gen-aspects: aspect `${prelude.concatStringsSep "." loc}`: a module mounted into every aspect would write one thing at `${k}' for one entity below this scope and another for the next. The module writes into the aspect once for whoever reads it. What it writes depends on a definition that is a function for those entities, or is outranked by one for some of them alone. Make that definition say the same for all of them, or list the aspect at each entity.";

  # The elements of a definition's list as the aspect type reads them: an aspect written there mounts the modules as any
  # other. For the definitions of a part whose own modules stand elsewhere.
  children =
    {
      modules,
      vocab,
      loc,
    }:
    list:
    if
      builtins.all (
        e:
        builtins.isString e
        ||
          builtins.isAttrs e
          && (isTyped e || isGuard e || classFunctions.classOf e != null || e ? __includeElement || e == { })
      ) list
    then
      list
    else
      map (release { inherit modules vocab; })
        (merge.evalModuleTree { prefix = loc; } [
          {
            options.includes = merge.mkOption {
              inherit (((modules.typeAt vocab).getSubOptions loc).includes) type;
            };
            config.includes = hold list;
          }
        ]).config.includes;

  # `m`, each part of it refused where it is read if one of `others` has something else there. Nothing else is opened.
  agreed =
    refused: m: others:
    let
      all = test: builtins.all test others;
    in
    if others == [ ] then
      m
    else if builtins.isAttrs m && all builtins.isAttrs then
      if (m.type or null) == "derivation" && m ? outPath then
        if all (o: (o.outPath or null) == m.outPath) then m else refused
      else if all (o: builtins.attrNames m == builtins.attrNames o) then
        builtins.mapAttrs (k: x: agreed refused x (map (o: o.${k}) others)) m
      else
        refused
    else if builtins.isList m && all builtins.isList then
      if all (o: builtins.length m == builtins.length o) then
        prelude.imap0 (i: x: agreed refused x (map (o: builtins.elemAt o i) others)) m
      else
        refused
    else if builtins.isFunction m && all builtins.isFunction then
      let
        applied = x: agreed refused (m x) (map (o: o x) others);
      in
      if builtins.functionArgs m == { } then
        applied
      else
        {
          __functor = _: applied;
          __functionArgs = builtins.functionArgs m;
        }
    else if all (o: m == o) then
      m
    else
      refused;

  # The aspect's own submodule, evaluated at its place as its type evaluates it. Its options say who defined what. An
  # element's stamp is written by its include member, so a guard at such a place states its own.
  baseOf =
    type: loc: name:
    type.getSubModules
    ++ [
      {
        config = {
          _module.args = { inherit name; };
          ${if builtins.elem "includes" (builtins.tail loc) then "meta" else null} = {
            inherit loc;
          };
        };
      }
    ];
  # A DEFINITION AS THE FOLD TAKES IT. A function written at a class key is content of its class that only stands in the list
  # (lib/class-functions.nix), so the list is taken without it, and `classes` names the keys at which there is one. What
  # becomes of the lists then decides about none of them.
  taken =
    kind: d:
    let
      list = classFunctions.listAlone (d.value.includes or null);
      functions = classFunctions.liftedIn (d.value.includes or [ ]);
    in
    d
    // {
      classes = builtins.attrNames (
        builtins.listToAttrs (
          map (e: {
            name = classFunctions.classOf e;
            value = null;
          }) functions
        )
      );
      value = nestedHold kind (removeAttrs d.value [ "includes" ]) // {
        ${if d.value ? includes && list != null then "includes" else null} = overLists hold list;
      };
    };
  # A class that is refused is refused where it is read. Who asks for its rank, to place a function at that key, reads the
  # list, which does not depend on it.
  ranksSafely =
    kind: rankOf: k:
    if kind k == "class" then
      (
        let
          r = builtins.tryEval (rankOf k);
        in
        if r.success then r.value else null
      )
    else
      rankOf k;
  # Whether anybody defines `k`; an option's own default is no definition.
  stated = r: k: r.options.${k}.isDefined && !(r.provenance.${k}.defaulted or false);
  # A value's definitions at the priority `p` as the strongest there can be, and no others.
  raised =
    p: v:
    let
      t = typeOf v;
    in
    if t == "merge" then
      v // { contents = map (raised p) v.contents; }
    else if t == "if" then
      v // { content = raised p v.content; }
    else if (if t == "override" then v.priority else 100) != p then
      merge.mkMerge [ ]
    else
      merge.mkOverride (-1) (if t == "override" then v.content else v);

  # WHAT THE MODULES WRITE WHERE DEFINITIONS OF THE ASPECT STAND BELOW IT (`below`: for each entity there, those that hold
  # for it and not here, as written; `given`: those held here). For each entity everything is folded, nixpkgs' own
  # resolution decides, and what survives of the modules' content is kept. It stands here once for all of them, so where
  # two have something else the read is refused. Two entities' definitions never meet. What the definitions write is in no
  # answer but where they are held.
  #
  # `null` for a key that it says nothing of; else `{ value; option; rank; stated; }`, the key as the definitions held here
  # and that content make it.
  together =
    {
      modules,
      type,
      kind,
      loc,
      given,
      below,
      # the aspect as `given` and the modules make it
      plain,
      name,
    }:
    let
      # the definitions' own files carry a mark, which tells the modules' definitions from them
      own = " (a definition of this aspect)";
      marked = map (d: d // { file = d.file + own; });
      size = builtins.stringLength own;
      isOwn =
        f:
        let
          n = builtins.stringLength f;
        in
        n >= size && builtins.substring (n - size) size f == own;
      evaluated =
        defs: merge.evalModuleTree { prefix = loc; } (baseOf type loc name ++ map type.nests.entry defs);
      # A definition with a function at a class key writes that class. What it says is not asked.
      classed = map (
        d:
        if d.classes == [ ] then
          d
        else
          d
          // {
            value =
              d.value
              // prelude.genAttrs d.classes (
                k:
                merge.mkMerge [
                  (d.value.${k} or (merge.mkMerge [ ]))
                  { }
                ]
              );
          }
      );
      belowHere = map (map (taken kind)) below;
      functionsAt = builtins.listToAttrs (
        builtins.concatMap (
          d:
          map (name: {
            inherit name;
            value = null;
          }) d.classes
        ) (given ++ builtins.concatLists belowHere)
      );
      givenHere = classed given;
      here = evaluated (marked givenHere);
      # A module that asks for nothing says the same for every entity, and is evaluated once.
      worlds =
        if modules.listens then
          map (ds: if ds == [ ] then here else evaluated (marked (givenHere ++ classed ds))) belowHere
        else
          map (_: here) below;
      least = builtins.foldl' classFunctions.strongerOf null;
      # the priority at which an entity's own definitions write `k`
      belowAt = k: ds: least (map (classFunctions.rankIn k) (classed ds));
      survivors =
        k:
        let
          at =
            i: w:
            let
              p = if stated w k then w.options.${k}.highestPrio else null;
              rank =
                if modules.listens then
                  p
                else
                  classFunctions.strongerOf p (belowAt k (builtins.elemAt belowHere i));
            in
            {
              inherit rank;
              defs =
                if p == null || rank < p then
                  [ ]
                else if p < 1500 then
                  builtins.filter (d: !(isOwn d.file)) w.options.${k}.definitionsWithLocations
                else
                  # beside what is written at its priority stands the option's own default, which nobody wrote
                  let
                    inherit (w.provenance.${k}) winners;
                  in
                  builtins.concatLists (
                    prelude.imap0 (
                      n: d: if isOwn d.file || (builtins.elemAt winners n).file == "<default>" then [ ] else [ d ]
                    ) w.options.${k}.definitionsWithLocations
                  );
            };
          each = prelude.imap0 at worlds;
          # The classes of one reader are one contest: what one entity's definitions outrank is there for none.
          floor = if kind k == "class" then least (map (e: e.rank) each) else null;
          kept = map (e: if floor != null && floor < e.rank then e // { defs = [ ]; } else e) (
            map (e: if e.rank == null then e // { rank = 9999; } else e) each
          );
          refused = refusal loc k;
          first = builtins.head kept;
          content = map (d: removeAttrs d [ "file" ]);
          said = agreed refused (map (e: if e.defs == [ ] then null else e.rank) [ first ]) (
            map (e: [ (if e.defs == [ ] then null else e.rank) ]) (builtins.tail kept)
          );
          same = agreed refused (content first.defs) (map (e: content e.defs) (builtins.tail kept));
        in
        {
          rank = builtins.head said;
          defs =
            if builtins.tail kept == [ ] then
              first.defs
            else
              prelude.imap0 (i: d: d // { inherit (builtins.elemAt first.defs i) file; }) same;
        };
      heldAt = k: least (map (classFunctions.rankIn k) given);
      settle =
        k:
        let
          modulesOwn = survivors k;
          held = heldAt k;
          rank = classFunctions.strongerOf held modulesOwn.rank;
        in
        {
          inherit rank;
          # whether nothing that is held here stands
          outranked = held == null || rank < held;
          defs = if modulesOwn.rank == rank then modulesOwn.defs else [ ];
        };
      settledAt = prelude.genAttrs keys settle;
      # An undeclared key is no option, and its definitions are not told apart.
      keys =
        builtins.filter
          (
            k:
            modules.writes k
            && (modules.listens || k == "includes" || functionsAt ? ${k})
            && (plain.options.${k}._type or null) == "option"
          )
          (
            builtins.attrNames (
              removeAttrs plain.options [
                "_module"
                "key"
                "id_hash"
                "meta"
              ]
            )
          );
      whole = merge.evalModuleTree { prefix = loc; } (
        baseOf type loc name
        ++ map (
          d:
          type.nests.entry (
            d
            // {
              value = builtins.mapAttrs (
                k: v:
                if !(settledAt ? ${k}) then
                  v
                else if settledAt.${k}.outranked then
                  merge.mkMerge [ ]
                else
                  raised settledAt.${k}.rank v
              ) d.value;
            }
          )
        ) given
        ++ [
          {
            config = prelude.genAttrs keys (
              k:
              let
                inherit (settledAt.${k}) rank defs;
              in
              if rank == null then
                # what a module says for the definitions held here alone stands for nobody
                if stated plain k then
                  merge.mkOverride (-1) (plain.options.${k}.default or null)
                else
                  merge.mkMerge [ ]
              else
                merge.mkMerge (
                  map (
                    d:
                    merge.mkDefinition {
                      inherit (d) file;
                      value = merge.mkOverride (-1) (if d ? priority then merge.mkOrder d.priority d.value else d.value);
                    }
                  ) defs
                )
            );
          }
        ]
      );
      undeclared =
        k:
        let
          without = map (d: d // { value = removeAttrs d.value [ k ]; });
          values = map (ds: (evaluated (marked (givenHere ++ classed (without ds)))).config.${k}) belowHere;
        in
        agreed (refusal loc k) (builtins.head values) (builtins.tail values);
    in
    k:
    if settledAt ? ${k} then
      {
        value = whole.config.${k};
        option = whole.options.${k};
        inherit (settledAt.${k}) rank;
        stated = settledAt.${k}.rank != null;
      }
    else if kind k == "nested" && modules.listens && modules.writes k then
      {
        value = undeclared k;
        rank = null;
      }
    else
      null;

  # `{ entry; rankOf; lifted; }`: the aspect as its modules and the definitions `defs` (`{ file; value; }`, as written)
  # make it. `rankOf k` is the priority at which `k` is defined, null where nobody defines it; `lifted` the class key of
  # each element of the list that a function at a class key fired to. `beside`: for each entity below the scope, the
  # definitions of this aspect that hold there and not here, as written (`{ file; value; }`; `together`).
  fold =
    {
      modules,
      vocab,
      meta,
      loc,
      beside,
      # what the modules are told is its name, where that is not the last of its place
      name ? prelude.last loc,
    }:
    defs:
    let
      type = modules.typeAt vocab;
      kind = modules.kindAt vocab;
      # an aspect's record publishes a key that its reader imports as the modules that set it, one placed in a list as
      # it is written
      asModules = meta ? keyLaws;
      given = map (taken kind) defs;
      functions = builtins.concatMap (d: classFunctions.liftedIn (d.value.includes or [ ])) defs;
      plain = merge.evalModuleTree { prefix = loc; } (baseOf type loc name ++ map type.nests.entry given);
      inherit (plain) options;

      besides = together {
        inherit
          modules
          type
          kind
          loc
          given
          plain
          name
          ;
        # a class with a function at its key is asked about where nobody stands below too
        below = if beside == [ ] then [ [ ] ] else beside;
      };
      alone = beside == [ ] && builtins.all (d: d.classes == [ ]) given;
      at =
        if alone then
          k: plain.config.${k}
        else
          k:
          let
            b = besides k;
          in
          if b == null then plain.config.${k} else b.value;
      rankHere =
        k:
        if (options.${k}._type or null) == "option" && stated plain k then
          options.${k}.highestPrio
        else
          null;
      rankOf =
        if alone then
          rankHere
        else
          k:
          let
            b = besides k;
          in
          if b == null then rankHere k else b.rank;
      # Each function at a class key follows the list, once. One yields where its class key is forced, and leaves an empty
      # element, so that the others keep their places.
      includes =
        if functions == [ ] then
          at "includes"
        else
          at "includes"
          ++ map (
            e:
            if classFunctions.isForced (ranksSafely kind rankOf (classFunctions.classOf e)) then { } else held e
          ) functions;
      # A key whose option the reader declares, or that is read by importing it, keeps the form the firing publishes
      # (README, "Consume a typed channel or facet at its option").
      published =
        k:
        let
          b = if alone then null else besides k;
          o =
            if b == null then
              options.${k} // { stated = stated plain k; }
            else
              b.option // { inherit (b) stated; };
          ds = o.definitionsWithLocations;
          rank = rankOf k;
          ranked = v: if rank == 100 then v else merge.mkOverride rank v;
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
              map (release { inherit modules vocab; }) includes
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
      inherit entry;
      rankOf = ranksSafely kind rankOf;
      lifted = map (e: if isHeld e then classFunctions.classOf e.fired else null) includes;
    };
  # WHAT THE MODULES WRITE INTO AN ASPECT THAT STANDS FOR SEVERAL ENTITIES AND NOT FOR THE READER ITSELF: once, whoever
  # it is for. `each`: the definitions of each entity as written (`together`, with none held here). What the definitions
  # write is not in it: they stand in the entities' own instances.
  place =
    {
      modules,
      vocab,
      loc,
    }:
    each:
    let
      name = prelude.last loc;
      kind = modules.kindAt vocab;
      type = modules.typeAt vocab;
      alone = merge.evalModuleTree { prefix = loc; } (baseOf type loc name);
      besides = together {
        inherit
          modules
          type
          kind
          loc
          name
          ;
        given = [ ];
        below = each;
        plain = alone;
      };
      at =
        k:
        let
          b = besides k;
        in
        if b != null then
          b
        else
          {
            value = alone.config.${k};
            option = alone.options.${k};
            stated = stated alone k;
            rank = if stated alone k then alone.options.${k}.highestPrio else null;
          };
      publishedOf =
        k:
        let
          b = at k;
          ds = if b.stated then b.option.definitionsWithLocations else [ ];
          ranked = v: if b.rank == 100 then v else merge.mkOverride b.rank v;
        in
        if kind k == "typed" then
          ranked (merge.mkMerge (map (d: merge.mkDefinition { inherit (d) file value; }) ds))
        else
          {
            imports = map (d: {
              _file = d.file;
              config.${k} = ranked d.value;
            }) ds;
          };
    in
    {
      entry =
        builtins.mapAttrs
          (
            k: _:
            if k == "includes" then
              map (release { inherit modules vocab; }) (at k).value
            else if kind k == "typed" || kind k == "module" then
              publishedOf k
            else
              (at k).value
          )
          (
            removeAttrs alone.config [
              "_module"
              "key"
              "id_hash"
              "name"
              "description"
              "meta"
            ]
          );
      rankOf = ranksSafely kind (k: (at k).rank);
    };
in
{
  inherit fold place children;
}
