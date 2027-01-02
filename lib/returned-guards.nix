# A MODULE FUNCTION THAT RETURNS A GUARD. What a module function returns is a definition of its aspect, so a guard among it is
# a definition with a condition, as one written beside the function is. Loaded only where a function may return one.
#
# It is read twice. Where the aspect is DECLARED, with no entity to read it, the functions are applied once for the guards
# that they return, and each stands among the definitions (`standing`). Where an instance FOLDS the aspect, the functions are mounted in
# that fold (lib/module-fold.nix), and the same application tells the bodies again with what the fold hands it: its `config`, its
# `options`, its arguments (`telling`). So a function is evaluated once for a fold however many guards it returns, and a
# module that is there once in the fold tells its guards once.
{
  prelude,
  merge,
  isFunctionModule,
}:
let
  typeOf = v: if builtins.isAttrs v then v._type or null else null;
  isGuard = v: builtins.isAttrs v && (v.__guard or false) == true;
  aspectAt = loc: "aspect `${prelude.concatStringsSep "." loc}`";
  # a guard as it is written: no carrier, and not one that was placed and checked elsewhere
  isWritten = g: !(g ? fragments) && !(g.__checked or false);

  # ── the form of a result ──
  # The key under which a result is told, and the one of a guard within it.
  # A tag begins with the number of its function among all functions of the aspect, which `standing` gives and the fold counts
  # again: whatever newly makes a carrier of definitions must go through `standing`, or a tag names another function.
  tagOf = tag: i: "${tag}.${toString i}";
  # `way`: the steps to it, a number into `mkMerge`, null into the content of another property
  idOf = tag: way: "${tag}:${builtins.concatStringsSep "." (map toString way)}";
  # A definition as what it says beside its guards. Nothing else is opened, and no content under a condition is before the
  # condition holds.
  withoutGuards =
    let
      go =
        v:
        let
          t = typeOf v;
        in
        if isGuard v then
          merge.mkMerge [ ]
        else if t == "merge" then
          v // { contents = map go v.contents; }
        else if t == "if" || t == "override" then
          v // { content = go v.content; }
        else if t == "order" then
          ordering v (go v.content)
        else
          v;
      # An order is one of what stands at each key. Around a whole definition it has nothing to order, and would be read as its keys.
      ordering =
        o: v:
        let
          t = typeOf v;
        in
        if t == "merge" then
          v // { contents = map (ordering o) v.contents; }
        else if t == "if" || t == "override" then
          v // { content = ordering o v.content; }
        else if t == null && builtins.isAttrs v then
          builtins.mapAttrs (_: x: o // { content = x; }) v
        else
          v;
    in
    go;
  # Whether a definition told at `tag` holds a guard, its conditions as they are now, that is not one of `declared`.
  holdsOther =
    declared: tag:
    let
      go =
        way: v:
        let
          t = typeOf v;
        in
        if isGuard v then
          !(declared ? ${idOf tag way})
        else if t == "merge" then
          builtins.any (x: x) (prelude.imap0 (i: go (way ++ [ i ])) v.contents)
        else if t == "if" then
          # a condition is asked only where the guard is not known
          go (way ++ [ null ]) v.content && v.condition
        else if t == "override" || t == "order" then
          go (way ++ [ null ]) v.content
        else
          false;
    in
    go [ ];
  # the keys of a module that are none of its configuration
  moduleKeys = {
    _file = null;
    key = null;
    imports = null;
    require = null;
    disabledModules = null;
    freeformType = null;
  };
  # A module function told at `tag`: `args` is what becomes of its arguments, `said tag v` of each set of definitions it
  # returns, `kept` of a module's own keys and options. What it imports is taken alike, each at a tag of its own, and a file is read here.
  through =
    {
      args,
      said,
      kept,
    }:
    let
      result =
        tag: m:
        if isFunctionModule m then
          reading tag m
        else if builtins.isPath m || builtins.isString m then
          {
            key = toString m;
            _file = toString m;
            imports = [ (result (tagOf tag 0) (import m)) ];
          }
        else if !(builtins.isAttrs m) then
          m
        else
          let
            explicit = m ? config || m ? options;
            # `require` is another name of `imports`, which a module with a `config` of its own has not
            own =
              if explicit then
                removeAttrs m [ "config" ]
              else
                removeAttrs (builtins.intersectAttrs moduleKeys m) [ "require" ];
            imports = m.imports or [ ] ++ (if explicit then [ ] else m.require or [ ]);
          in
          kept own
          // {
            imports = prelude.imap0 (i: result (tagOf tag i)) imports;
            config = said tag (
              if explicit then m.config or { } else removeAttrs m (builtins.attrNames moduleKeys)
            );
          };
      reading = tag: f: {
        __functionArgs = prelude.functionArgs f;
        __functor = _: given: result tag (f (given // args given));
      };
    in
    reading;

  # where the functions tell their results
  option = merge.mkOption {
    type = merge.types.listOf merge.types.raw;
    default = [ ];
  };

  # ── a guard under properties ──
  # A property around a guard is one of each key of its body, as the module system hands it down. So is an `mkIf` around the
  # whole body whose condition reads the aspect; one that is known stays, and the check of the guard folds it (lib/guard-term.nix
  # `collapseChain`).
  pushed =
    # whether the conditions are read in a fold, where each is known, and none of them makes the guard one that is off
    live: loc: props: g:
    let
      into =
        props: b:
        if isGuard b && isWritten b then
          b // { body = into props b.body; }
        else if typeOf b == "if" then
          (
            let
              c = builtins.tryEval b.condition;
            in
            if c.success && c.value == true then
              into props b.content
            else if c.success && !live then
              b
            else
              into (v: (if props == null then v: v else props) (b // { content = v; })) b.content
          )
        else if props == null then
          b
        else if !(builtins.isAttrs b) || isGuard b || b ? __bodyTerm || b ? _type then
          throw "gen-aspects: ${aspectAt loc}: a module function of this aspect returns a guard under `mkIf`, `mkForce` or another property, and the body of the guard is no plain set, so the property has no key to stand at. Write the property inside the guard."
        else
          builtins.mapAttrs (_: props) b;
    in
    if isWritten g then
      g // { body = into props g.body; }
    else if props == null then
      g
    else
      throw "gen-aspects: ${aspectAt loc}: a module function of this aspect returns an aspect that is guarded already under `mkIf`, `mkForce` or another property. Write a guard there, with the property inside it.";
  within =
    props: v: x:
    (if props == null then x: x else props) (v // { content = x; });
  # THE GUARDS OF A RESULT, `{ way; guard; }` each: under `mkMerge` each part, under any other property its content. One that
  # a known condition switches off is none.
  guardsIn =
    loc:
    let
      go =
        way: props: v:
        let
          t = typeOf v;
          c = builtins.tryEval v.condition;
        in
        if isGuard v then
          [
            {
              inherit way;
              guard = pushed false loc props v;
            }
          ]
        else if t == "merge" then
          builtins.concatLists (prelude.imap0 (i: go (way ++ [ i ]) props) v.contents)
        else if t == "if" && c.success && c.value == true then
          go (way ++ [ null ]) props v.content
        else if t == "if" && c.success && c.value == false then
          [ ]
        else if t == "if" || t == "override" || t == "order" then
          go (way ++ [ null ]) (within props v) v.content
        else
          [ ];
    in
    go [ ] null;
  # The guard at `way` of a result, whatever the conditions on the way say: each stands at the keys of the body.
  guardAt =
    loc: way: v0:
    let
      r =
        builtins.foldl'
          (
            acc: s:
            if s == null then
              {
                props = within acc.props acc.v;
                v = acc.v.content;
              }
            else
              acc // { v = builtins.elemAt acc.v.contents s; }
          )
          {
            props = null;
            v = v0;
          }
          way;
    in
    pushed true loc r.props r.v;
  # the last body of a chain of guards, and the chain with another one there
  bodyOf =
    g:
    if isGuard g.body && isWritten g.body then
      bodyOf g.body
    else if isGuard g.body && !(g.body ? fragments) && g.body.__served != null then
      g.body.__served.value
    else
      g.body;
  withBody =
    body: g:
    let
      # a body that can't be read here is the last one
      chain = builtins.tryEval (isGuard g.body && !(g.body ? fragments));
    in
    g
    // {
      body =
        if !(chain.success && chain.value) then
          body
        else if isWritten g.body then
          withBody body g.body
        else
          {
            __guard = true;
            inherit (g.body) condition;
            inherit body;
          };
    };
in
{
  # THE FUNCTIONS OF A FOLD, for which the aspect was declared with the guards `declared`. Each says what it says beside its
  # guards, and tells its results whole (`__returned`). One that is on now, and was none or off where the aspect was declared,
  # would be left out without a word: then something is `lost` (`complete`).
  telling =
    {
      loc,
      declared,
      visible,
      returned,
    }:
    through {
      kept = own: own;
      args =
        given:
        builtins.mapAttrs (_: visible) (
          builtins.intersectAttrs {
            config = null;
            aspect = null;
          } given
        );
      said =
        tag: v:
        merge.mkMerge [
          (returned (withoutGuards v))
          {
            __returned = [
              {
                inherit tag;
                says = v;
                lost = holdsOther declared tag v;
              }
            ];
          }
        ];
    };
  inherit option;
  # `value` of a fold that told `told`, if no guard is lost in it and nothing that a function returned is a mistake: its guards, on or
  # off, and what stands beside them. A misspelt key is read by nobody, so it is judged here, with the `config` that the fold has.
  # One whose value throws is not told from it, and stays unread.
  complete =
    loc: vocab: told: value:
    let
      # the sets of definitions in a result; what throws when it is looked at holds none
      holds =
        c:
        (builtins.tryEval (c == true)) == {
          success = true;
          value = true;
        };
      setsIn =
        v:
        let
          t = typeOf v;
        in
        if !(holds (builtins.isAttrs v)) then
          [ ]
        else if isGuard v then
          if isWritten v then setsIn v.body else [ ]
        else if t == "merge" then
          builtins.concatMap setsIn v.contents
        else if t == "if" then
          if holds v.condition then setsIn v.content else [ ]
        else if t == "override" || t == "order" then
          setsIn v.content
        else if t == null && !(v ? __bodyTerm) then
          [ v ]
        else
          [ ];
      wrong = builtins.filter (r: r.success && r.value != null) (
        builtins.concatMap (
          t:
          builtins.concatMap (
            s:
            map (k: builtins.tryEval (vocab.modules.refusalAt loc k s.${k})) (
              builtins.attrNames (removeAttrs s vocab.declared)
            )
          ) (setsIn t.says)
        ) told
      );
    in
    if builtins.any (t: t.lost) told then
      throw "gen-aspects: ${aspectAt loc}: a module function of this aspect returns a guard to who reads it that it did not return where the aspect was declared. Write the guard as a definition of its own."
    else if wrong != [ ] then
      throw (builtins.head wrong).value
    else
      value;
  # What a fold told, by tag.
  toldIn =
    told:
    builtins.listToAttrs (
      map (t: {
        name = t.tag;
        value = t.says;
      }) told
    );

  # ── where the aspect is declared ──
  declaring =
    {
      GT,
      applied,
      mkUnion,
      entryCoerced,
      undeclaredRefusal,
      refusalShapeOf,
      refusalReachedText,
      # one position of the aspect type
      cnf,
      keyLaws,
      guardVocab,
      alternatives,
      # the type of an aspect with a guard among its definitions, and its fold
      carrierType,
      mkGuardCarrier,
    }:
    let
      sub = builtins.elemAt alternatives 0;
      # that type where the definitions as they stand are `known` (`standing`)
      carrierKnowing =
        known:
        merge.types.defineType (
          carrierType
          // {
            mergeDefs = {
              __functor =
                _: loc: defs:
                mkGuardCarrier {
                  returned = known;
                  fold = m: m.mergeDefs loc;
                } loc defs;
              threaded =
                ev: loc: defs:
                mkGuardCarrier {
                  returned = known;
                  fold = m: m.mergeDefs.threaded ev loc;
                } loc defs;
            };
          }
        );
      isClass = k: (cnf.keySemantics.${k}.category or null) == "class";
      canTake = (import ./can-take.nix { inherit prelude; }).atLeast cnf.moduleArgs;
      # THE BODY OF A GUARD THAT NO CHECK HAS READ, since it can't be read where the aspect is declared. Each rule of the
      # check is asked of a value where that value is read: reading more would read the `config` that is being made.
      judged =
        loc:
        let
          whose = "gen-aspects: ${aspectAt loc}: a module function of this aspect returns a guard whose body";
          data =
            v:
            if builtins.isList v then
              map data v
            else if !(builtins.isAttrs v) || (v.type or null) == "derivation" || isGuard v then
              v
            else if v ? __bodyTerm then
              throw "${whose} reads the aspect and holds a term that reads the context. Write a context function, `{ host, ... }: { … }`, or read only one of the two."
            else if refusalShapeOf v != null then
              throw "gen-aspects.guard: ${aspectAt loc}: ${refusalReachedText (refusalShapeOf v)}"
            else
              builtins.mapAttrs (_: data) v;
          # a function of the context at a class key crosses no door in the body of a guard
          class =
            k: v:
            if builtins.isFunction v && !(canTake v) then
              throw "${whose} holds a context function at the class key `${k}`, which the rules of a framework lower only where they meet it. Write the condition of the guard into that function, `{ host, ... }: …`, beside the guard."
            else if typeOf v == "merge" then
              v // { contents = map (class k) v.contents; }
            else if typeOf v != null && v ? content then
              v // { content = class k v.content; }
            else if builtins.isAttrs v && v ? __bodyTerm then
              data v
            else
              v;
        in
        k: v:
        if isClass k then
          class k v
        else if builtins.elem k guardVocab.declared then
          data v
        else
          let
            r = undeclaredRefusal true guardVocab loc { ${k} = v; };
          in
          if r == null then data v else throw r;

      # A module of the aspect type where no entity reads the aspect: what it asks of the aspect is refused.
      unasked =
        refused: m:
        if isFunctionModule m then
          {
            __functionArgs = prelude.functionArgs m;
            __functor = _: given: unasked refused (m (given // refused given));
          }
        else if builtins.isAttrs m && m ? imports then
          m // { imports = map (unasked refused) m.imports; }
        else
          m;
    in
    rec {
      # THE DEFINITIONS `defs` WITH THE GUARDS THAT THEIR MODULE FUNCTIONS RETURN, each after its function.
      #
      # All functions are applied in one evaluation, those of a carrier carried by value with them, as a fold mounts them. They have
      # the arguments that the aspect's modules give, and `name`. What hangs on the aspect itself is refused, by the name of the
      # argument: in the condition of a guard, and in what decides whether there is one. In a body it is not read here. A body
      # that holds without it is checked as any other, and one that does not is judged where an instance reads it (`judged`).
      standing =
        _: loc: defs:
        let
          functionsOf = d: if builtins.isFunction d.value then [ d ] else d.value.meta.moduleFunctions or [ ];
          refusedArg =
            n: _:
            throw "gen-aspects: ${aspectAt loc}: a module function of this aspect returns a guard and reads `${n}` where the guard has to be known before any entity reads the aspect: in its condition, or in what decides its keys or whether there is a guard. Read `${n}` in a value of its body or in `mkIf` around the guard, or write a context function, `{ host, ... }: { … }`.";
          refused =
            given:
            builtins.mapAttrs refusedArg (
              builtins.intersectAttrs {
                config = null;
                options = null;
                aspect = null;
              } given
            );
          together = "gen-aspects: ${aspectAt loc}: a module function of this aspect returns a guard whose body reads the aspect, and the aspect is read for the entities below a scope, which have definitions of their own. Its content is told once for all of them, so there is no one `config` for it. Read it in what the function returns beside the guard, or write a context function, `{ host, ... }: { … }`.";
          asking = through {
            kept =
              own:
              removeAttrs own [
                "options"
                "freeformType"
              ];
            args =
              given:
              builtins.mapAttrs (
                n: v: if n == "name" || (builtins.tryEval v).success then v else refusedArg n null
              ) given
              // refused given;
            said = tag: v: {
              __returned = [
                {
                  inherit tag;
                  says = v;
                }
              ];
            };
          };
          told =
            (merge.evalModuleTree { prefix = loc; } (
              map (unasked refused) sub.getSubModules
              ++ prelude.imap0 (i: d: {
                _file = d.file or "<unknown-file>";
                imports = [ (asking (toString i) d.value) ];
              }) (builtins.concatMap functionsOf defs)
              ++ [
                {
                  options.__returned = option;
                  config._module.args.name = prelude.last loc;
                }
              ]
            )).config.__returned;
          here = aspectAt loc;
          # A checked guard whose check is not asked for: who reads the graph reads no condition and no body.
          unforced = g: {
            __guard = true;
            __checked = true;
            inherit (g)
              condition
              body
              __tests
              __checkedUnder
              __keys
              __nested
              __served
              ;
          };
          stands =
            tag:
            { way, guard }:
            let
              id = idOf tag way;
              body = bodyOf guard;
              checked = GT.checkGuardIn guardVocab loc cnf here guard;
              # the head of the body: a plain set, or something that only the check can say a word about
              head = builtins.tryEval (
                builtins.isAttrs body && !(body ? _type) && !(body ? __bodyTerm) && !(isGuard body)
              );
              whole = builtins.tryEval (builtins.seq checked.body true);
              # undeclared names are judged with the guard, if the names are known
              names = builtins.tryEval (undeclaredRefusal false guardVocab loc body);
              hollow = GT.checkGuardIn guardVocab loc cnf here (
                withBody (if names.success && names.value != null then throw names.value else { }) guard
              );
              # `fired`: the body as it fires here, null for one that was not read; `fire`: the firing of a guard
              live =
                fired: fire: told:
                let
                  known = if fired == null then body else fired;
                  keys = builtins.attrNames known;
                  again = guardAt loc way told.${tag};
                  # a term is resolved for the reader
                  now =
                    if fired != null && checked.__served == null then
                      fire (GT.checkGuardIn guardVocab loc cnf here again)
                    else
                      bodyOf again;
                  same =
                    if builtins.attrNames now == keys then
                      now
                    else
                      throw "gen-aspects: ${here}: a module function of this aspect returns a guard whose body has other keys for who reads it than where the aspect was declared. Write each key always, with `mkIf` at its value.";
                in
                if !(builtins.isAttrs known) then
                  known
                else
                  # The keys are there before the fold is: what it told is made of them.
                  builtins.mapAttrs (
                    k: _:
                    if !(told ? ${tag}) then
                      # its module is no part of this fold, which has another one with its `key`, or disables it
                      merge.mkMerge [ ]
                    else if fired == null then
                      judged loc k same.${k}
                    else
                      same.${k}
                  ) known;
            in
            if !(isWritten guard) && (import ./edited-copy.nix).lost guard != [ ] then
              # an edited copy that the function returned: nobody places it, so it is asked here
              throw (
                (import ./edited-copy.nix).editedText (prelude.concatStringsSep "." loc) guard (
                  (import ./edited-copy.nix).lost guard
                )
              )
            else if guard.meta.moduleFunctions or [ ] != [ ] then
              throw "gen-aspects: ${here}: a module function of this aspect returns an aspect that has a guard and module functions of its own, which are mounted only where they are definitions. Write that aspect as a definition of its own."
            else if !(isWritten guard) then
              # known as it is
              guard
              // (
                if guard ? fragments then
                  { fragments = map (f: f // { returnedAs = id; }) guard.fragments; }
                else
                  {
                    __returned = {
                      inherit id;
                      live =
                        fired: _: _:
                        fired;
                    };
                  }
              )
            else if whole.success then
              checked // { __returned = { inherit id live; }; }
            else if head.success && !head.value then
              unforced checked
              // {
                inherit (checked) __mint;
                __returned = {
                  inherit id;
                  live =
                    fired: _: _:
                    fired;
                };
              }
            else
              unforced hollow
              // {
                __mint.unmintable = "gen-aspects.guard: ${here}: the guard has no identity: a module function returns it, and its body is known only to who reads the aspect";
                __returned = {
                  inherit id;
                  live = _: live null;
                };
                __apart = throw together;
              };
          listed = map (
            t:
            t
            // {
              of = builtins.head (builtins.split "[.]" t.tag);
              guards = guardsIn loc t.says;
            }
          ) told;
          # A function that says nothing where nobody reads the aspect, since it throws or asks for what is not there yet, is known to
          # return no guard here. Who folds the aspect applies it with all others, and is refused by it, or by a guard that is
          # there then (`complete`). The graph, and who reads another definition alone, are not.
          spine = builtins.foldl' (acc: t: builtins.seq (builtins.length t.guards) acc) null listed;
          tellable = (builtins.tryEval spine).success;
          guards = if tellable then listed else [ ];
          by = builtins.groupBy (t: t.of) guards;
          # a carrier without the guards that its own functions returned: they are returned again here
          bare =
            d:
            let
              fs = prelude.imap0 (i: f: {
                inherit f;
                file = builtins.elemAt (d.value.meta.files or (map (_: d.file or null) d.value.fragments)) i;
              }) d.value.fragments;
              kept = builtins.filter (x: !(x.f ? returnedAs || x.f ? guard.__returned)) fs;
            in
            d
            // {
              value = d.value // {
                fragments = map (x: x.f) kept;
                meta = d.value.meta // {
                  files = map (x: x.file) kept;
                };
              };
            };
        in
        {
          # the functions as they are numbered here
          functions = builtins.concatMap functionsOf defs;
          # throws what hides the guards, if anything does
          inherit spine;
          # whether one returned a guard
          found = builtins.any (t: t.guards != [ ]) guards;
          defs = builtins.concatLists (
            (builtins.foldl'
              (
                acc: d:
                let
                  n = builtins.length (functionsOf d);
                in
                {
                  at = acc.at + n;
                  out =
                    acc.out
                    ++ [
                      (if n == 0 || builtins.isFunction d.value then [ d ] else [ (bare d) ])
                    ]
                    ++ builtins.genList (
                      i:
                      builtins.concatMap (t: map (g: d // { value = stands t.tag g; }) t.guards) (
                        by.${toString (acc.at + i)} or [ ]
                      )
                    ) n;
                }
              )
              {
                at = 0;
                out = [ ];
              }
              defs
            ).out
          );
        };
      # COPIES OF ASPECTS, carried by value and edited (lib/edited-copy.nix), `judged` what is judged of them otherwise. An edit of one
      # that `lostIn` tells is refused by name: it is no definition, and nobody would read it. An empty list
      # or set says nothing.
      copied =
        { copies, judged, ... }:
        loc: _:
        let
          lost = (import ./edited-copy.nix).lostIn;
          first = builtins.head (builtins.filter (v: lost v != [ ]) copies);
        in
        if builtins.all (v: lost v == [ ]) copies then
          judged
        else
          throw ((import ./edited-copy.nix).editedText (prelude.concatStringsSep "." loc) first (lost first));
      # THE ASPECT OF DEFINITIONS WITHOUT A GUARD AMONG THEM, one of whose module functions returned one: `merged` is what they
      # make as they are, in which the guard has left its tag. It is the aspect that the definitions as they stand make.
      # An evaluation holds one tree at a place, and that of `merged` is taken, so this one has an evaluation of its own.
      settle =
        { merged, ... }:
        loc: defs:
        let
          inherit (import ./class-functions.nix { inherit prelude merge; }) keeping classOf;
          # as each definition beside a function keeps a function at a class key (lib/types.nix)
          among = builtins.length defs != 1;
          name = prelude.last loc;
          known = standing null loc defs;
          unguarded = f: {
            imports = [
              (applied {
                visible =
                  if among then
                    config: config // { includes = builtins.filter (e: classOf e == null) config.includes; }
                  else
                    config: config;
                returned = if among then keeping else v: v;
                guarded = _: merge.mkMerge [ ];
              } f)
            ];
          };
          type = mkUnion "aspect" keyLaws cnf {
            inherit alternatives;
            dispatch = _: _: {
              member =
                if known.found then
                  carrierKnowing known
                else
                  entryCoerced sub (
                    d:
                    d
                    // {
                      value =
                        if builtins.isFunction d.value then
                          { ... }: unguarded d.value
                        else if among then
                          keeping d.value
                        else
                          d.value;
                    }
                  );
            };
            recarry = _: type;
            rebuild = _: _: type;
          };
        in
        if !known.found && !(merged ? __guard) then
          merged
        else if known.found && builtins.length loc > 2 && prelude.last (prelude.init loc) == "includes" then
          throw "gen-aspects: ${aspectAt (prelude.init (prelude.init loc))}: a module function that stands in this list returns a guard. Define the function as an aspect of its own and write its name into the list. A function that returns the guard alone can be replaced by the guard itself, if no module mounted into every aspect writes into that element."
        else
          # a guard is there: either it is known, or the reason why it is not is the answer
          builtins.seq (if known.found then null else known.spine)
            (merge.evalModuleTree { prefix = prelude.init loc; } (
              [ { options.${name} = merge.mkOption { inherit type; }; } ]
              ++ map (d: {
                _file = d.file or "<unknown-file>";
                config.${name} = d.value;
              }) defs
            )).config.${name};
    };
}
