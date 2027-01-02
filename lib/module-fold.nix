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
  applied,
}:
let
  classFunctions = import ./class-functions.nix { inherit prelude merge; };
  path = import ./path.nix;
  walker = (import ./walk.nix).walkWith {
    isTypedAspect = isTyped;
    # asked of undeclared keys alone, and below one of whatever stands there
    plain = [ ];
  };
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
  # Whoever reads the list in the fold (`config.includes`) reads the element as it is.
  held =
    e:
    e
    // {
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
    # an aspect that a module function read and put into its list
    if builtins.isAttrs e && e ? __unmasked then
      release at e.__unmasked
    else if isHeld e then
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
    type: loc: k:
    throw "gen-aspects: aspect `${prelude.concatStringsSep "." loc}`: a module ${
      if type ? __withFunctions then "function of this aspect, or a module " else ""
    }mounted into every aspect would write one thing at `${k}' for one entity below this scope and another for the next. The module writes into the aspect once for whoever reads it. What it writes depends on a definition that is a function for those entities, or is outranked by one for some of them alone. Make that definition say the same for all of them, or list the aspect at each entity.";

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

  # ── the module functions of a guarded aspect ──
  # The aspect's type at its place. The module functions among its definitions (`meta.moduleFunctions`, lib/types.nix
  # `mkGuardCarrier`) are mounted beside its modules, for this aspect alone: none of those in its list has them.
  # `given`: the other definitions that are held, as written.
  mounting =
    modules: vocab: meta: given:
    if meta ? moduleFunctions then
      (
        let
          type = modules.typeAt vocab;
          reading = reader false vocab meta given;
        in
        type
        // {
          __withFunctions = true;
          getSubModules =
            type.getSubModules
            ++ [
              {
                options.__lifted = merge.mkOption {
                  inherit (((modules.typeAt vocab).getSubOptions (meta.loc or [ "<guard>" ])).includes) type;
                  default = [ ];
                };
              }
            ]
            ++ map (d: {
              _file = d.file or "<unknown-file>";
              imports = [ (reading d.value) ];
            }) meta.moduleFunctions;
        }
      )
    else
      modules.typeAt vocab;
  # A module function as it is mounted. What it returns is a definition as any other, so a function at a class key is kept
  # apart from its list (`__lifted`, as `taken` does for what is written). In `config` an aspect with a guard of its own is a
  # record that says none of its content, which `or` would read as absent: its keys are there, and refuse.
  reader =
    telling: vocab: meta: given:
    let
      loc = meta.loc or [ "<guard>" ];
      at = prelude.concatStringsSep "." loc;
      nested =
        v:
        builtins.attrNames (
          if builtins.isAttrs v then removeAttrs v (vocab.declared ++ [ "_module" ]) else { }
        );
      # read from what is written, since the names of `config` are not known before the function is applied
      names = builtins.concatMap (d: nested d.value) given;
      bodyOf =
        g:
        if (g.body.__bodyTerm or null) == "Attrs" then
          g.body.attrs
        else if g ? kind && g.kind == "unconditional" then
          g.body
        else
          { };
      saidIn =
        g:
        if g ? fragments then
          builtins.concatMap (f: nested (bodyOf (if f.kind == "record" then f.guard else f))) g.fragments
        else
          nested (bodyOf g);
      masked =
        path: e:
        if !(builtins.isAttrs e) then
          e
        else if isGuard e then
          e
          // prelude.genAttrs (builtins.filter (k: !(builtins.elem k unmasked)) vocab.declared ++ saidIn e) (
            _:
            throw "gen-aspects: aspect `${at}`: a module function of this aspect reads the content of `${prelude.concatStringsSep "." path}`, an aspect that carries a guard of its own. That guard fires on its own, so its content is not known where the function is applied. Read it from a context function, or give `${prelude.concatStringsSep "." path}` a definition without a guard."
          )
          // {
            __unmasked = e;
          }
        else if isTyped e then
          e
          // builtins.mapAttrs (k: masked (path ++ [ k ])) (removeAttrs e (vocab.declared ++ [ "_module" ]))
          // {
            __unmasked = e;
          }
        else
          e;
      # what a guard record says itself
      unmasked = [
        "name"
        "key"
        "id_hash"
        "meta"
      ];
      visible =
        config:
        config
        // prelude.genAttrs names (k: masked [ k ] config.${k})
        // {
          includes = prelude.imap0 (
            i:
            masked [
              "includes"
              (toString i)
            ]
          ) config.includes;
        };
      returned =
        v:
        let
          t = typeOf v;
        in
        if t == "merge" then
          v // { contents = map returned v.contents; }
        # an order around a whole set comes apart into the order's own fields, and what it holds would reach nobody
        else if t == "order" then
          throw "gen-aspects: aspect `${at}`: a module function of this aspect puts mkOrder, mkBefore or mkAfter around a whole set of definitions. An order places the elements of a list: write it around the list, as in `includes = mkBefore [ … ]`."
        else if t == "if" || t == "override" then
          v // { content = returned v.content; }
        else if builtins.isAttrs v && v ? includes then
          v
          // {
            includes =
              let
                list = classFunctions.listAlone v.includes;
              in
              if list == null then merge.mkMerge [ ] else list;
            __lifted = classFunctions.liftedIn v.includes;
          }
        else
          v;
    in
    if telling then
      applied {
        inherit visible loc;
        returned = v: { __said = [ { says = v; } ]; };
      }
    else
      applied { inherit visible returned loc; };
  # What each module function of an aspect said, whole, one `{ says; }` for a set of definitions: it is applied once more, to the
  # arguments it has in the evaluated aspect `plain`. So it is paid by who asks (`stands`), not by every aspect with a
  # function. Whoever comes to record in the fold itself what a function said, keeps that one record and drops this.
  saidIn =
    vocab: meta: given: plain:
    let
      args = plain._module.args // {
        inherit (plain) config options;
      };
      told =
        m:
        if builtins.isFunction m || m ? __functor then
          told (
            m (
              args
              // builtins.mapAttrs (k: _: args.${k} or (throw "gen-aspects: unread")) (prelude.functionArgs m)
            )
          )
        else if builtins.isAttrs m then
          (
            let
              # A file, and keys written beside `imports`, come as they are.
              own = m.config.__said or m.__said or [ { says = m.config or m; } ];
            in
            own
            ++ builtins.concatMap told (
              m.imports or [ ] ++ m.require or [ ] ++ builtins.concatMap (d: d.says.require or [ ]) own
            )
          )
        else
          told (import m);
    in
    builtins.concatMap (d: told (reader true vocab meta given d.value)) meta.moduleFunctions;
  # WHETHER WHAT THE MODULE FUNCTIONS OF AN ASPECT SAY AT THE UNDECLARED KEY `k` STANDS: true, or the refusal. A plain definition is judged where it is written
  # (lib/types.nix `judgePlain`), and a function's here, where it is applied. Nobody reads a misspelt key, so each undeclared
  # one is opened as the walk over the tree opens it in a plain aspect (lib/walk.nix), and the aspect's own type refuses.
  # `config` is the aspect as all of them make it. One with no undeclared key is not asked (`fold`), and a key that holds
  # nothing but sets down to declared keys is right as it is written.
  #
  # Where a key doesn't open, and only there, what the functions wrote decides (`saidIn`):
  # - a value that throws by itself is no mistake of a name, and nobody reads it: it stays unread, if no leaf beside it is wrong;
  # - so does a key that is said under a false condition alone;
  # - what a guard that fired says there is not asked here: the functions are asked alone (`without k`).
  # A closed gate refuses the name, whatever the value does.
  stands =
    loc: vocab: defs: config: said: without: k:
    let
      opened =
        v:
        builtins.all (n: (n.value.__judged or null) == null) (
          walker.walkWhole (k: builtins.elem k vocab.declared) { ${k} = v; }
        );
      # `test` of each value in `v` whose condition holds; `odd` for a condition that is no boolean, which the type refuses
      each =
        odd: test: v:
        let
          t = typeOf v;
        in
        if t == "merge" then
          builtins.all (each odd test) v.contents
        else if t == "if" then
          if builtins.isBool v.condition then !v.condition || each odd test v.content else odd
        else if t == "override" || t == "order" then
          each odd test v.content
        else
          test v;
      inner = v: builtins.attrValues (removeAttrs v vocab.declared);
      isSet = v: plainSet v && !(v ? outPath) && !(v ? __bodyTerm) && !(v ? left);
      right =
        depth:
        each false (
          v:
          isSet v
          && depth != 0
          && builtins.intersectAttrs ownFields v == { }
          && builtins.all (right (depth - 1)) (inner v)
        );
      # A module function under the key is asked for what it says without its arguments. `recursiveClosed` refuses one that stands
      # beside no set.
      beside = builtins.any (some false isSet) at;
      said' =
        v:
        if builtins.isFunction v && (!vocab.recursiveClosed || beside) then
          vocab.modules.saidBy v
        else
          null;
      # opens a value as far as `opened` does, so that what it throws is its own
      written = each true (
        v: if isSet v then builtins.all written (inner v) else said' v == null || written (said' v)
      );
      # Whether `test` holds of something in `v` that opens, whatever throws beside it; `odd` as in `each`.
      some =
        odd: test: v:
        is (
          let
            t = typeOf v;
          in
          if t == "merge" then
            builtins.any (some odd test) v.contents
          else if t == "if" then
            if builtins.isBool v.condition then v.condition && some odd test v.content else odd
          else if t == "override" || t == "order" then
            some odd test v.content
          else
            test v
        );
      # a leaf that is no aspect, below an undeclared key
      wrong = some true (
        v:
        if isSet v then
          builtins.any wrong (inner v)
        else if said' v != null then
          wrong (said' v)
        else
          v != null && !(isGuard v) && !(isTyped v)
      );
      # a value that holds itself has no end to open
      endless =
        depth: some false (v: isSet v && (depth == 0 || builtins.any (endless (depth - 1)) (inner v)));
      # the sets of definitions in what a function returned, those under a condition that `holds`
      setsIn =
        holds: v:
        let
          t = typeOf v;
        in
        if t == "merge" then
          builtins.concatMap (setsIn holds) v.contents
        else if t == "if" then
          # a condition that is no boolean is the type's to refuse
          if !(builtins.isBool v.condition) then
            throw "gen-aspects: unread"
          else if holds v.condition then
            setsIn holds v.content
          else
            [ ]
        else if t == "override" || t == "order" then
          setsIn holds v.content
        else if builtins.isAttrs v && t == null then
          [ v ]
        else
          [ ];
      says = holds: builtins.filter (v: v ? ${k}) (builtins.concatMap (d: setsIn holds d.says) said);
      here = says (c: c);
      at = map (v: v.${k}) here;
      given = builtins.filter (d: d.value ? ${k}) defs;
      byName = vocab.closedKeys && !vocab.recursiveClosed && !(builtins.elem k vocab.freeformKeys);
      is =
        test:
        (builtins.tryEval test) == {
          success = true;
          value = true;
        };
    in
    given != [ ] && !(vocab.modules.writes k)
    ||
      !byName
      && is (
        here != [ ] && builtins.all (right vocab.modules.identityDepth) (at ++ map (d: d.value.${k}) given)
      )
    || (
      if !byName && is (builtins.any (endless vocab.modules.identityDepth) at) then
        throw "gen-aspects: aspect `${loc}`: what a module function of this aspect writes at `${k}` nests deeper than ${toString vocab.modules.identityDepth} levels; a value that deep almost always holds itself. Write a value that ends, or put it under a declared key."
      else
        is (opened config.${k})
    )
    || is (
      here == [ ] && says (_: true) != [ ]
      || !byName && !(is (builtins.all written at)) && !(builtins.any wrong at)
    )
    || opened (if given == [ ] then config.${k} else (without k).${k} or null);
  # fields that the type of an aspect decides about whoever reads them
  ownFields = {
    id_hash = null;
    key = null;
    meta = null;
    name = null;
  };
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
  isOption = o: builtins.isAttrs o && (o._type or null) == "option";
  statedOpt = opt: prov: opt.isDefined && !(prov.defaulted or false);
  statedNode =
    opt: prov:
    if isOption opt then
      statedOpt opt prov
    else if builtins.isAttrs opt then
      builtins.any (sub: statedNode opt.${sub} (prov.${sub} or { })) (builtins.attrNames opt)
    else
      false;
  # Whether anybody defines `k`; an option's own default is no definition.
  stated = r: k: statedNode r.options.${k} (r.provenance.${k} or { });
  groupImports =
    path: optNode: provNode:
    if isOption optNode then
      if statedOpt optNode provNode then
        let
          rank = optNode.highestPrio;
          ranked = v: if rank == 100 then v else merge.mkOverride rank v;
        in
        map (d: {
          _file = d.file;
          config = prelude.setAttrByPath path (ranked d.value);
        }) optNode.definitionsWithLocations
      else
        [ ]
    else if builtins.isAttrs optNode then
      builtins.concatMap (sub: groupImports (path ++ [ sub ]) optNode.${sub} (provNode.${sub} or { })) (
        builtins.attrNames optNode
      )
    else
      [ ];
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

  # The values that a definition comes to at one priority (`raised`). A property within an override is a value.
  settledIn =
    v:
    let
      t = typeOf v;
    in
    if t == "merge" then
      builtins.concatMap settledIn v.contents
    else if t == "if" then
      if v.condition then settledIn v.content else [ ]
    else if t == "override" then
      [ (if typeOf v.content == "order" then v.content.content else v.content) ]
    else
      [ v ];
  isNothing = v: v == [ ] || builtins.isAttrs v && builtins.attrNames v == [ ];
  # WHAT DEFINITIONS OF ONE KEY ADD, each thing for itself: the elements of a list, `address` the id of one that refers to an
  # aspect; of a class a value that says something. Whether it does is seen at its head: no key of it is opened, and no
  # element beyond what it refers to.
  thingsIn =
    modules: k:
    builtins.concatMap (
      d:
      if k == "includes" && builtins.isList d.value then
        map (
          e:
          let
            address = addressIn modules e;
          in
          d
          // {
            value = [ e ];
          }
          // (if address == null then { } else { inherit address; })
        ) d.value
      else if isNothing d.value then
        [ ]
      else
        [ d ]
    );
  # The id of the aspect that an element refers to, as the relation resolves it (lib/facts.nix `resolve`), null where it is
  # content written there. An aspect or a guard that was written in a list is content wherever it is copied to.
  addressIn =
    modules: e:
    let
      atTop =
        trail: builtins.isList trail && trail != [ ] && !(builtins.elem "includes" (builtins.tail trail));
    in
    if builtins.isString e then
      modules.addressOf { path = path.parse e; }
    else if !(builtins.isAttrs e) then
      null
    else if isHeld e then
      addressIn modules e.fired
    else if isGuard e then
      if !(e ? fragments) && atTop (e.meta.loc or [ ]) then
        modules.addressOf { path = e.meta.loc; }
      else
        null
    else if isTyped e then
      if (e.meta.aspect-chain or [ ]) == [ ] || atTop e.meta.aspect-chain then e.id_hash else null
    else if (e.__keyRef or false) == true then
      modules.addressOf e
    else
      null;

  # WHAT THE MODULES WRITE WHERE DEFINITIONS OF THE ASPECT STAND BELOW IT (`below`: for each entity there, those that hold
  # for it and not here, as written; `given`: those held here). For each entity everything is folded, nixpkgs' own
  # resolution decides, and what survives of the modules' content is kept. It stands here once for all of them, so where no
  # one thing gives each entity what its own fold gives it, the read is refused (`oneForAll`). Two entities' definitions
  # never meet. What the definitions write is in no answer but where they are held.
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
          refused = refusal type loc k;
          first = builtins.head kept;
          others = builtins.tail kept;
          content = map (d: removeAttrs d [ "file" ]);
          said = agreed refused (map (e: if e.defs == [ ] then null else e.rank) [ first ]) (
            map (e: [ (if e.defs == [ ] then null else e.rank) ]) others
          );
          same = agreed refused (content first.defs) (map (e: content e.defs) others);
          asWritten = {
            rank = builtins.head said;
            defs =
              if others == [ ] then
                first.defs
              else
                prelude.imap0 (i: d: d // { inherit (builtins.elemAt first.defs i) file; }) same;
          };
          rankIn = e: if e.defs == [ ] then null else e.rank;
          oneRank = builtins.all (e: rankIn e == rankIn first) others;
          counted = kind k == "class" || k == "includes";
          readers = prelude.imap0 (i: readerOf k (builtins.elemAt belowHere i)) each;
          alike =
            oneRank
            && (
              let
                # a string is compared as it is written: who names an aspect otherwise is asked for its id (`oneForAll`)
                shape =
                  e:
                  map (
                    d:
                    if k == "includes" && builtins.isList d.value then
                      map (x: if builtins.isString x then x else addressIn modules x) d.value
                    else
                      isNothing d.value
                  ) e.defs;
              in
              builtins.all (e: shape e == shape first) others
            );
          # A list that is held here stands beside the entities' own, whatever those outrank: who takes nothing from an entity
          # does not take it either.
          overHeld =
            k == "includes"
            && (
              let
                held = heldAt k;
              in
              overrides { rank = held; } { rank = rankIn first; }
              && builtins.any (v: v != [ ]) (valuesAt k held given)
            );
          served =
            if alike && !overHeld then
              asWritten
            else
              let
                one = oneForAll k refused readers;
              in
              if one == null || alike && one.rank != null then asWritten else one;
        in
        if !counted || others == [ ] && !overHeld then asWritten else served;
      # WHAT COMES OF WHAT THE MODULES WRITE, for one entity: a definition that adds nothing and takes nothing away is as good as
      # none. `own`: what the entity has at `k` by its own definitions, `modules`: what the modules say there, each as
      # `{ rank; things; }`. What another entity's definitions outrank in a class is there for none.
      overrides = own: c: own.rank != null && c.rank != null && c.rank < own.rank;
      yields = own: c: c.rank == null || own.rank != null && own.rank < c.rank;
      # what definitions say of `k` at the priority `rank`
      valuesAt =
        k: rank: builtins.concatMap (d: settledIn (raised rank d.value.${k} or (merge.mkMerge [ ])));
      readerOf =
        k: ds: e:
        let
          defs = classed (given ++ ds);
          rank = belowAt k defs;
        in
        {
          own = {
            inherit rank;
            things =
              if rank == null then
                [ ]
              else
                thingsIn modules k (map (value: { inherit value; }) (valuesAt k rank defs))
                # a function written at a class key is content of it
                ++ builtins.filter (d: rank == 100 && builtins.elem k d.classes) defs;
          };
          modules = {
            rank = if e.defs == [ ] then null else e.rank;
            things = thingsIn modules k e.defs;
            inherit (e) defs;
          };
        };
      # The list or class of an entity if the modules say `c`.
      outcome =
        own: c:
        let
          from = if overrides own c then [ ] else own.things;
          added = if yields own c then [ ] else c.things;
          written = builtins.filter (t: !(t ? address));
        in
        {
          refers = builtins.attrNames (
            builtins.listToAttrs (
              map (t: {
                name = t.address;
                value = null;
              }) (builtins.filter (t: t ? address) (from ++ added))
            )
          );
          own = builtins.length (written from);
          added = builtins.length (written added);
        };
      # What the modules can say once so that each entity has what its own fold gives it: nothing, or what they say for one of
      # them, or that without what this one lists already. null where there is no such thing.
      oneForAll =
        k: refused: readers:
        let
          floor = if kind k == "class" then least (map (r: r.own.rank) readers) else null;
          none = {
            rank = null;
            things = [ ];
            defs = [ ];
          };
          each = map (
            r:
            let
              says = if floor != null && yields { rank = floor; } r.modules then none else r.modules;
            in
            {
              inherit (r) own;
              inherit says;
              has = outcome r.own says;
            }
          ) readers;
          without =
            r:
            r.says
            // {
              things = builtins.filter (
                t: !(t ? address) || builtins.all (o: (o.address or null) != t.address) r.own.things
              ) r.says.things;
            };
          candidates = [
            none
          ]
          ++ builtins.attrValues (
            builtins.listToAttrs (
              map
                (c: {
                  name = builtins.toJSON [
                    c.rank
                    (map (t: t.address or null) c.things)
                  ];
                  value = c;
                })
                (
                  builtins.filter (c: c.rank != null) (
                    map (r: r.says) each ++ map without (builtins.filter (r: !(overrides r.own r.says)) each)
                  )
                )
            )
          );
          right = builtins.filter (c: builtins.all (r: outcome r.own c == r.has) each) candidates;
          c = builtins.head right;
          written = builtins.filter (t: !(t ? address));
          content = map (t: removeAttrs t [ "file" ]);
          all = written c.things;
          said = agreed refused (content all) (
            map (r: content (written r.says.things)) (builtins.filter (r: r.has.added != 0) each)
          );
        in
        if right == [ ] then
          null
        else
          {
            inherit (c) rank;
            defs =
              if c.things == [ ] && c.rank != null then
                [ (builtins.head c.defs // { value = if k == "includes" then [ ] else { }; }) ]
              else
                builtins.filter (t: t ? address) c.things
                ++ prelude.imap0 (i: t: t // { inherit (builtins.elemAt all i) file; }) said;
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
                "__lifted"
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
        agreed (refusal type loc k) (builtins.head values) (builtins.tail values);
    in
    k:
    if settledAt ? ${k} then
      {
        value = whole.config.${k};
        option = whole.options.${k};
        provenance = whole.provenance.${k} or { };
        inherit (settledAt.${k}) rank;
        stated = settledAt.${k}.rank != null;
      }
    else if !(isOption (plain.options.${k} or null)) && (kind k == "module" || kind k == "typed") then
      {
        value = here.config.${k};
        option = here.options.${k};
        provenance = here.provenance.${k} or { };
        rank = null;
        stated = stated here k;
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
      type = mounting modules vocab meta defs;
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
      # What a module function returned was placed in this fold, as what a module writes, so it is no element to hold.
      listed =
        if meta ? moduleFunctions then
          includes
          ++ map (
            e: if classFunctions.isForced (ranksSafely kind rankOf (classFunctions.classOf e)) then { } else e
          ) plain.config.__lifted
        else
          includes;
      # A key whose option the reader declares, or that is read by importing it, keeps the form the firing publishes
      # (README, "Consume a typed channel or facet at its option").
      published =
        k:
        let
          b = if alone then null else besides k;
          opt = if b == null then options.${k} else b.option;
        in
        if !(isOption opt) then
          if asModules then
            let
              cfg = if b == null then plain.config.${k} else b.value;
              extra = builtins.attrNames (removeAttrs cfg (builtins.attrNames opt));
              checked = builtins.foldl' (acc: u: builtins.seq (builtins.deepSeq cfg.${u} null) acc) true extra;
            in
            builtins.seq checked {
              imports = groupImports [ k ] opt (
                (if b == null then plain.provenance.${k} or { } else b.provenance or { })
              );
            }
          else
            at k
        else
          let
            o =
              if b == null then
                opt // { stated = statedOpt opt (plain.provenance.${k} or { }); }
              else
                opt // { inherit (b) stated; };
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
              map (release { inherit modules vocab; }) listed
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
              "__lifted"
              "key"
              "id_hash"
            ]
          );
    in
    {
      # The names alone say that there is nothing to judge.
      entry =
        if meta ? moduleFunctions && removeAttrs entry vocab.declared != { } then
          assert builtins.all (stands (prelude.concatStringsSep "." loc) vocab defs plain.config
            (saidIn vocab meta defs plain)
            (
              k:
              (merge.evalModuleTree { prefix = loc; } (
                baseOf type loc name
                ++ map (d: type.nests.entry (d // { value = removeAttrs d.value [ k ]; })) given
              )).config
            )
          ) (builtins.attrNames (removeAttrs entry vocab.declared));
          entry
        else
          entry;
      rankOf = ranksSafely kind rankOf;
      lifted = map (e: classFunctions.classOf (if isHeld e then e.fired else e)) listed;
    };
  # WHAT THE MODULES WRITE INTO AN ASPECT THAT STANDS FOR SEVERAL ENTITIES AND NOT FOR THE READER ITSELF: once, whoever
  # it is for. `each`: the definitions of each entity as written (`together`, with none held here). What the definitions
  # write is not in it: they stand in the entities' own instances.
  place =
    {
      modules,
      vocab,
      loc,
      meta,
    }:
    each:
    let
      name = prelude.last loc;
      kind = modules.kindAt vocab;
      type = mounting modules vocab meta [ ];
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
        in
        if !(isOption b.option) then
          let
            cfg = alone.config.${k};
            extra = builtins.attrNames (removeAttrs cfg (builtins.attrNames b.option));
            checked = builtins.foldl' (acc: u: builtins.seq (builtins.deepSeq cfg.${u} null) acc) true extra;
          in
          builtins.seq checked {
            imports = groupImports [ k ] b.option (alone.provenance.${k} or { });
          }
        else
          let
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
              "__lifted"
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
