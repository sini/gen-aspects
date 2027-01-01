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
  # relation, never by a position of this fold. One with a name is keyed by where its name is written.
  release =
    e:
    if isHeld e then
      unplaced (unlifted e.fired)
    # A guard that a module writes here is no declaration of the tree. It is a part of the instance, decided for each who
    # reads it, as a function in a fired list is (lib/instance.nix `innerAt`).
    else if
      builtins.isAttrs e && isGuard e && builtins.elem "includes" (builtins.tail (e.meta.loc or [ "" ]))
    then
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

  eachRefusal =
    loc: k:
    throw "gen-aspects: aspect `${prelude.concatStringsSep "." loc}`: a module mounted into every aspect would write one thing at `${k}' for one entity below this scope and another for the next. The aspect is a function for those entities, and the module writes into it once for who reads it. Say what the module reads alike for all of them, or list the aspect at each entity.";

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
      map release
        (merge.evalModuleTree { prefix = loc; } [
          {
            options.includes = merge.mkOption {
              inherit (((modules.typeAt vocab).getSubOptions loc).includes) type;
            };
            config.includes = hold list;
          }
        ]).config.includes;

  # `m`, each part of it refused where it is read if `o` has something else there. Nothing else is opened.
  same = {
    __same = true;
  };
  isSame = v: builtins.isAttrs v && v ? __same;
  # A value of a class or of the list with each leaf handed out for `same`, under its own properties.
  sameLeaves =
    v:
    if v == null then
      null
    else if builtins.isList v then
      map (_: held same) v
    else if typeOf v == "merge" then
      v // { contents = map sameLeaves v.contents; }
    else if typeOf v == "if" || typeOf v == "override" || typeOf v == "order" then
      v // { content = sameLeaves v.content; }
    else
      same;
  # `others`: the same value as the modules have it with each of the definitions below, one reading for each entity. Each is
  # held against `m` alone. One that does not evaluate, as where two definitions conflict, has something else there.
  agreed =
    refused: m: others:
    let
      os = map (
        o:
        let
          r = builtins.tryEval o;
        in
        if r.success then r.value else refused
      ) others;
      left = builtins.filter (o: !(isSame o || isHeld o && isSame o.fired)) os;
      all = test: builtins.all test left;
    in
    builtins.seq m (
      if left == [ ] then
        m
      else if builtins.isAttrs m && all builtins.isAttrs then
        if (m.type or null) == "derivation" && m ? outPath then
          if all (o: (o.outPath or null) == m.outPath) then m else refused
        else if all (o: builtins.attrNames m == builtins.attrNames o) then
          builtins.mapAttrs (k: x: agreed refused x (map (o: o.${k}) left)) m
        else
          refused
      else if builtins.isList m && all builtins.isList then
        if all (o: builtins.length m == builtins.length o) then
          prelude.imap0 (i: x: agreed refused x (map (o: builtins.elemAt o i) left)) m
        else
          refused
      else if builtins.isFunction m && all builtins.isFunction then
        let
          applied = x: agreed refused (m x) (map (o: o x) left);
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
        refused
    );

  # The aspect's own submodule, evaluated at its place as its type evaluates it. Its options say who defined what. An
  # element's stamp is written by its include member, so a guard at such a place states its own.
  baseOf =
    type: loc:
    type.getSubModules
    ++ [
      {
        config = {
          _module.args.name = prelude.last loc;
          ${if builtins.elem "includes" (builtins.tail loc) then "meta" else null} = {
            inherit loc;
          };
        };
      }
    ];
  # Whether anybody defines `k`; an option's own default is no definition.
  stated = r: k: r.options.${k}.isDefined && !(r.provenance.${k}.defaulted or false);
  ranks = priority: v: if priority == 100 then v else merge.mkOverride priority v;
  # The aspect at its place over `given` and, without the key `k` that is read, over the definitions `others`.
  readingOf =
    {
      type,
      kind,
      loc,
    }:
    let
      withoutKey =
        k: d:
        d
        // {
          value = nestedHold kind (
            builtins.mapAttrs (
              x: y:
              if x == "includes" then overLists (builtins.filter (e: classFunctions.classOf e == null)) y else y
            ) (removeAttrs d.value [ k ])
          );
        };
      leavesOf =
        d:
        d
        // {
          value = builtins.mapAttrs (
            x: y: if x == "includes" || kind x == "class" then sameLeaves y else y
          ) d.value;
        };
    in
    k: given: others:
    merge.evalModuleTree { prefix = loc; } (
      baseOf type loc ++ map type.nests.entry (given ++ map (d: leavesOf (withoutKey k d)) others)
    );

  # `{ entry; rankOf; lifted; }`: the aspect as its modules and the definitions `defs` (`{ file; value; }`, as written)
  # make it. `rankOf k` is the priority at which `k` is defined, null where nobody defines it; `lifted` the class key of
  # each element of the list that a function at a class key fired to. `beside`: for each entity below the scope, the
  # definitions of this aspect that hold there and not here, as written (`{ file; value; }`). The modules see none of
  # them, and where a module would write something else with them the read is refused.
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
      plain = merge.evalModuleTree { prefix = loc; } (baseOf type loc ++ map type.nests.entry given);
      inherit (plain) options;

      # ── what the definitions below would change ──
      # The aspect as the modules have it here, and as they would have it with what the definitions below say, all but the
      # key that is read. Where the two differ in what is read, the read is refused; what is not read is not compared.
      # The definitions of one entity meet those held here as they were written, so nixpkgs' own resolution decides
      # between them; those of two entities never meet. Of a class and of the list the modules see whether there is
      # content, and one that opens it sees this scope's alone.
      # the entities whose definitions write a key other than `k`, where a module may write `k` at all
      askedOf =
        k:
        if beside == [ ] || !(modules.writes k) then
          [ ]
        else
          builtins.filter (builtins.any (d: removeAttrs d.value [ k ] != { })) beside;
      reading = readingOf { inherit type kind loc; };
      withBelow =
        k:
        reading k (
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
        );
      at =
        k:
        if askedOf k == [ ] then
          plain.config.${k}
        else
          agreed (refusal loc k) plain.config.${k} (map (below: (withBelow k below).config.${k}) (askedOf k));

      rankOf =
        k:
        if (options.${k}._type or null) == "option" && stated plain k then
          options.${k}.highestPrio
        else
          null;
      # Elements of functions at a class key do not lose with a list (lib/class-functions.nix): where a module's list is
      # the stronger one they follow it. One yields where its class key is forced, and leaves an empty element, so that the
      # others keep their places.
      lost =
        lists.loose != [ ]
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
        map (
          e:
          let
            k = if isHeld e then classFunctions.classOf e.fired else null;
          in
          if k != null && classFunctions.isForced (rankOf k) then { } else e
        ) (if lost then l ++ map held lists.loose else l);
      # A key whose option the reader declares, or that is read by importing it, keeps the form the firing publishes
      # (README, "Consume a typed channel or facet at its option"). What a module sets beside it may not differ for the
      # definitions below either.
      option =
        k:
        let
          o = options.${k};
          others = map (withBelow k) (askedOf k);
        in
        if askedOf k == [ ] then
          o // { stated = stated plain k; }
        else
          o
          // {
            stated = agreed (refusal loc k) (stated plain k) (map (w: stated w k) others);
            definitionsWithLocations = agreed (refusal loc k) o.definitionsWithLocations (
              map (w: w.options.${k}.definitionsWithLocations) others
            );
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
  # WHAT THE MODULES WRITE INTO AN ASPECT THAT STANDS FOR SEVERAL ENTITIES AND NOT FOR THE READER ITSELF: once, whoever
  # it is for. `each`: the definitions of each entity as written. The modules are asked with one entity's definitions
  # at a time, and where they would write something else for the next the read is refused. What the definitions write is
  # not in it: they stand in the entities' own instances.
  place =
    {
      modules,
      vocab,
      loc,
    }:
    each:
    let
      kind = modules.kindAt vocab;
      type = modules.typeAt vocab;
      reading = readingOf { inherit type kind loc; };
      # a module that asks for nothing, or does not write `k`, writes the same for all
      worlds =
        k:
        map (reading k [ ]) (
          if modules.listens && modules.writes k then each else [ (builtins.head each) ]
        );
      refused = eachRefusal loc;
      whole = reading "includes" [ ] (builtins.head each);
      valueOf =
        k:
        let
          ws = worlds k;
        in
        agreed (refused k) (builtins.head ws).config.${k} (map (w: w.config.${k}) (builtins.tail ws));
      publishedOf =
        k:
        let
          ws = worlds k;
          w = builtins.head ws;
          rest = builtins.tail ws;
          ds = agreed (refused k) (if stated w k then w.options.${k}.definitionsWithLocations else [ ]) (
            map (w: if stated w k then w.options.${k}.definitionsWithLocations else [ ]) rest
          );
          ranked = ranks w.options.${k}.highestPrio;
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
              map release (valueOf k)
            else if kind k == "typed" || kind k == "module" then
              publishedOf k
            else
              valueOf k
          )
          (
            removeAttrs whole.config [
              "_module"
              "key"
              "id_hash"
              "name"
              "description"
              "meta"
            ]
          );
      rankOf =
        k:
        let
          w = builtins.head (worlds k);
        in
        if stated w k then w.options.${k}.highestPrio else null;
    };
in
{
  inherit fold place children;
}
