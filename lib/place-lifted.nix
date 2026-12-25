# THE LIFTED NODES OF AN ASPECT, placed in its `includes`. A framework's loader that lowers a function written at a class
# key hands the node over beside the aspect's `includes`, never inside it: a priority there ranks what the author listed,
# and class content belongs to the aspect whatever that priority is. Each entry holds one definition's nodes and that
# definition's own `includes` as written, so the place is read off the entries: every node stands after the elements of
# its own definition, at default order. Where nothing that definition lists is left, it stands before every element, a
# module's too: it is the aspect's own content, which nixpkgs reads before what the aspect includes. One copied from
# another aspect whose list is dropped (`broughtBy`) stands after every element: nixpkgs reads it one import deeper.
{ prelude, merge }:
let
  isList = builtins.isList;
  propertyOf =
    v:
    let
      ty = if builtins.isAttrs v then v._type or null else null;
    in
    if ty == "if" || ty == "override" || ty == "order" || ty == "merge" then ty else null;
  # the value with `leaf <address> <content>` at every place no property stands; `ranked` keeps the priorities
  mapLeaves =
    ranked: leaf: at: v:
    let
      ty = propertyOf v;
    in
    if ty == null then
      leaf at v
    else if ty == "merge" then
      v // { contents = prelude.imap0 (i: mapLeaves ranked leaf (at ++ [ i ])) v.contents; }
    else if ty == "override" && !ranked then
      mapLeaves ranked leaf at v.content
    # a list refuses an order that holds another property, but only in a definition that counts: this one was outranked
    else if ty == "order" && !ranked && propertyOf v.content != null then
      [ ]
    else
      v // { content = mapLeaves ranked leaf at v.content; };
  # the leaves themselves
  leavesOf =
    leaf: at: v:
    let
      ty = propertyOf v;
    in
    if ty == null then
      leaf at v
    else if ty == "merge" then
      builtins.concatLists (prelude.imap0 (i: leavesOf leaf (at ++ [ i ])) v.contents)
    else
      leavesOf leaf at v.content;
  # an element without the properties around it, as far as one is left
  settledIn =
    v:
    let
      ty = propertyOf v;
    in
    if ty == null then
      v
    else if ty == "merge" then
      (if v.contents == [ ] then v else settledIn (builtins.head v.contents))
    else
      settledIn v.content;
  first = merge.types.defineType {
    name = "firstDefinition";
    mergeDefs = _: defs: (builtins.head defs).value;
  };
  listOfFirst = merge.types.listOf first;
  mergeLists =
    values:
    merge.mergeDefs [ "includes" ] listOfFirst (
      map (value: {
        file = "<lifted>";
        inherit value;
      }) (values ++ [ (merge.mkOptionDefault [ ]) ])
    );
in
rec {
  inherit leavesOf mapLeaves;
  # on a fired element until it is labelled (lib/types.nix `labelEntry`): the class keys the content law has folded,
  # "none" where the element's whole body is switched off, or "finished" on a finished aspect a function fired in place gave
  foldedMark = "gen-aspects:folded";
  # on a list a finished guard brings: the class keys of its aspect, and whether anything in it survives (`lowered`)
  loweredTag = "gen-aspects:lowered";
  # THE TABLE a framework's loader mounts inside the aspect: the one option of the `cnf.aspectModules` entry keyed
  # `tableMount`, under a name of the framework's choosing. Its fields are fixed, so reading one reads nothing of another:
  # `handed`, the entries below; `records`, the loader's own registrations, which nothing here reads; `mark`, on a
  # node that fired inside the result that held it.
  tableMount = "gen-rules.lambdasMount";
  tableOf =
    cnf:
    let
      ms = builtins.filter (m: builtins.isAttrs m && (m.key or null) == tableMount) cnf.aspectModules;
    in
    if ms == [ ] then null else builtins.head (builtins.attrNames (builtins.head ms).options);
  # What a position's table holds beside its handed entries, `null` where that is nothing.
  recordsIn =
    v:
    let
      ty = propertyOf v;
    in
    if ty == "merge" then
      (
        let
          vs = builtins.filter (x: x != null) (map recordsIn v.contents);
        in
        if vs == [ ] then null else v // { contents = vs; }
      )
    else if ty != null then
      (
        let
          c = recordsIn v.content;
        in
        if c == null then null else v // { content = c; }
      )
    else if !(builtins.isAttrs v) then
      v
    else
      (
        let
          r = removeAttrs v [
            "handed"
            "mark"
            "taken"
          ];
        in
        if r == { } then null else r
      );
  # Whether a definition's table hands entries over. Told by its fields' names.
  hands =
    v:
    let
      ty = propertyOf v;
    in
    if ty == "merge" then
      builtins.any hands v.contents
    else if ty != null then
      hands v.content
    else
      builtins.isAttrs v && v ? handed;

  # Whether anything was lifted: what most aspects answer, asked before an entry is read further. A definition under a
  # condition is asked only where the condition holds: its class values may not be readable where it does not.
  hasNodes =
    t:
    if isList t then
      builtins.any hasNodes t
    else if t ? _type then
      if t._type == "merge" then
        builtins.any hasNodes t.contents
      else
        (t._type != "if" || t.condition) && hasNodes t.content
    else
      t.nodes != [ ];

  # A list a finished guard brings to the aspect that takes it, under its properties: everything in a taken value lies one
  # import lower, the content of its unnamed elements too, and that of theirs. An element given by value counts it
  # (`types.nix` `listedValue`). An element with a name of its own is told by its value, one listed by name is delivered
  # where it stands, and a guard fires for itself: they stay as they are. A chain of such guards
  # only notes it, once per link and around the whole list (`lowered`); each element is given its depth once, where the list
  # is folded (`brought`).
  # a class value as deep as a class key folded `n` times more (gen-merge `deferredModule`)
  below = n: v: if n == 0 then v else below (n - 1) { imports = [ { imports = [ v ]; } ]; };
  lowered = survives: classKeys: v: {
    _type = "merge";
    contents = [ v ];
    ${loweredTag} = {
      inherit classKeys;
      # asked at every link, and answered once
      alive = survives v;
    };
  };
  # Whether a finished aspect stands in a list where it was written, by its key: `includes` past the first segment (`facts.nix`
  # `isIncludeContent`). Not by `meta`, which may ask a listed value for its content.
  # Content with a name its author set is identified by its value (facts.nix `appliedNamed`), so where it is laid it takes that value along.
  asWritten =
    e: v:
    if (e ? name || e ? key) && !(e ? id_hash) && !(builtins.isAttrs (e.meta or null) && e.meta ? written) then
      # an author may have written anything at `meta`
      v // { meta = (if builtins.isAttrs (e.meta or null) then e.meta else { }) // { written = e; }; }
    else
      v;
  isContentKey = key: builtins.match "[^/]+/(.*/)?includes/.*" key != null;
  inherit (deepened) brought elementsLower resultLower bodyLower noteLaid insideLower;
  deepened =
    let
      class =
        n: v:
        if v == null then
          v
        else if propertyOf v == "merge" then
          v // { contents = map (class n) v.contents; }
        else if propertyOf v != null then
          v // { content = class n v.content; }
        else
          below n v;
      isValue =
        x:
        builtins.isAttrs x
        && !(x ? _type || x ? outPath || x ? __functor)
        # a term, unless it is an aspect that holds one named so
        && !(x ? __bodyTerm && !(x ? id_hash && builtins.isAttrs x.__bodyTerm))
        && !((x.__guard or false) == true || (x.__keyRef or false) == true);
      # content written where it stands, whether it has a name or not; a finished one says so itself
      isWritten = x: if x ? id_hash then unnamed x else isValue x;
      unnamed =
        x:
        isValue x
        && (
          if x ? id_hash then
            let
              loc = x.meta.loc or [ ];
            in
            builtins.length loc > 1
            && builtins.elem "includes" (builtins.tail loc)
            && builtins.match "\\[[^@]*" (prelude.last loc) != null
          else
            # one that got what the aspect modules define is no longer told by its value (`labelEntry`)
            x ? ${foldedMark} || !(x ? key || x ? name)
        );
      # an aspect or a guard given by value, and a guard that stands in the list, in a fired body too, where it has no place
      # of its own; but for a class function (its slot has it)
      isGiven =
        x:
        builtins.isAttrs x
        && (
          if (x.__guard or false) == true then
            !((x.meta or { }) ? holds)
          else
            x ? id_hash && x ? key && !(isContentKey x.key)
        );
      element =
        n: classKeys: x:
        if isGiven x then
          x
          // {
            meta = (x.meta or { }) // {
              importsLower = (x.meta or { }).importsLower or 0 + n;
            };
          }
        else if !(isWritten x) then
          x
        else
          (if x ? ${foldedMark} then (v: v) else asWritten x) (
            x
            // builtins.mapAttrs (_: class n) (builtins.intersectAttrs (prelude.genAttrs classKeys (_: null)) x)
            // prelude.optionalAttrs (x ? includes) { includes = list n classKeys x.includes; }
          );
      list = n: classKeys: mapLeaves true (_: l: if isList l then map (element n classKeys) l else l) [ ];
      go =
        n: classKeys: v:
        let
          ty = propertyOf v;
        in
        if ty == null then
          if n == 0 || !(isList v) then v else map (element n classKeys) v
        else if ty != "merge" then
          v // { content = go n classKeys v.content; }
        else if v ? ${loweredTag} then
          go (n + 1) v.${loweredTag}.classKeys (builtins.head v.contents)
        else
          v
          // {
            contents = builtins.concatMap (
              x:
              let
                r = go n classKeys x;
              in
              if propertyOf r == "merge" then r.contents else [ r ]
            ) v.contents;
          };
    in
    rec {
      brought = v: if propertyOf v == null then v else go 0 null v;
      # What an aspect given by value gives where it is the whole result of a function, `n` imports deeper than it was written: its own
      # content and all that stands in it. A finished aspect is told by its value, so it only notes it, and gen-delivery lays it.
      resultLower =
        n: classKeys: v:
        if n != 0 && builtins.isAttrs v && v ? id_hash && (v.__guard or false) != true then
          v
          // {
            meta = v.meta or { } // {
              importsLower = v.meta.importsLower or 0 + n;
            };
          }
        else
          bodyLower n classKeys v;
      # A finished aspect that says it lies deeper, where it is no reference any more: laid, and no longer said.
      noteLaid =
        classKeys: v:
        if builtins.isAttrs v && v ? id_hash && (v.__guard or false) != true && (v.meta or { }) ? importsLower then
          bodyLower v.meta.importsLower classKeys v // { meta = removeAttrs v.meta [ "importsLower" ]; }
        else
          v;
      # the same for what one definition of an aspect gives: it is no aspect of its own, whatever it was taken from
      bodyLower =
        n: classKeys: v:
        if n == 0 || !(builtins.isAttrs v) || (v.__guard or false) == true then
          v
        else if propertyOf v == "merge" then
          v // { contents = map (bodyLower n classKeys) v.contents; }
        else if propertyOf v != null then
          v // { content = bodyLower n classKeys v.content; }
        else
          v
          // builtins.mapAttrs (_: class n) (builtins.intersectAttrs (prelude.genAttrs classKeys (_: null)) v)
          // prelude.optionalAttrs (v ? includes) { includes = list n classKeys v.includes; };
      # What stands written in the list of a finished aspect, one import deeper: the merge that aspect becomes a definition in goes through it
      # too. What the list gives by value is counted at its site.
      insideLower =
        classKeys:
        mapLeaves true (
          _: l:
          if isList l then
            map (
              x:
              if builtins.isAttrs x && x ? id_hash && x ? key && (x.__guard or false) != true && isContentKey x.key then
                x
                // builtins.mapAttrs (_: class 1) (builtins.intersectAttrs (prelude.genAttrs classKeys (_: null)) x)
                // prelude.optionalAttrs (x ? includes) { includes = insideLower classKeys x.includes; }
              else
                x
            ) l
          else
            l
        ) [ ];
      # The elements of a finished list, `n` imports deeper than they lie. Its values are counted already, and one without
      # a count brings no content (`types.nix` `listedValue`).
      elementsLower =
        n: classKeys:
        mapLeaves true (
          _: l:
          if isList l then
            map (
              x:
              if isGiven x && (x.__guard or false) != true then
                x
                // {
                  meta =
                    if x.meta ? importsLower then x.meta // { importsLower = x.meta.importsLower + n; } else x.meta;
                }
              else
                element n classKeys x
            ) l
          else
            l
        ) [ ];
    };

  # What an aspect gave, with what a copy of it wrote over that. A class function is said by the slot in the class value: one whose slot was
  # written over goes, and one whose slot stands comes along although the list was written anew.
  writtenOver =
    classKeys: written: v:
    let
      new = v // written;
      # the class and slot of a class function, declared or given by a function that fired
      functionOf =
        e:
        if isPlacedFunction e then
          { inherit (e.meta.holds) class slot; }
        else if builtins.isAttrs e && !(e ? id_hash) && (e.__guard or false) != true then
          let
            ks = builtins.filter (k: builtins.isAttrs (e.${k} or null) && e.${k} ? __lift) classKeys;
          in
          if ks == [ ] then
            null
          else
            {
              class = builtins.head ks;
              slot = e.${builtins.head ks}.__lift;
            }
        else
          null;
      isFunction = e: functionOf e != null;
      stands = e: !(isFunction e) || (let f = functionOf e; in holdsSlot f.slot (new.${f.class} or null));
      old = v.includes or [ ];
    in
    if !(isList old && isList (new.includes or [ ])) then
      new
    else
      new
      // {
        includes =
          if written ? includes then
            written.includes ++ builtins.filter (e: isFunction e && stands e) old
          else
            builtins.filter stands old;
      };

  # The entries of a table, or of its `handed` field: `{ when; nodes; includes ? }`. A property over the definition
  # stands over its `includes`; its condition holds for its nodes too, its priority does not.
  entriesOf =
    let
      go =
        under: when: t:
        let
          ty = propertyOf t;
        in
        if isList t then
          builtins.concatMap (go under when) t
        else if ty == "merge" then
          builtins.concatMap (go under when) t.contents
        else if ty != null then
          go (x: under (t // { content = x; })) (
            if ty == "if" then when ++ [ t.condition ] else when
          ) t.content
        else if !(t ? nodes) then
          go under when (t.handed or [ ])
        else
          [
            (
              {
                inherit when;
                at = under;
                inherit (t) nodes;
              }
              // prelude.optionalAttrs (t ? includes) { includes = under t.includes; }
            )
          ];
    in
    go (x: x) [ ];

  # The priority that wins among some definitions of a list.
  winningPriority =
    let
      least =
        v:
        let
          ty = propertyOf v;
        in
        if ty == "if" then
          if v.condition then least v.content else none
        else if ty == "merge" then
          builtins.foldl' (a: x: min a (least x)) none v.contents
        else if ty == "override" then
          v.priority
        else if ty == "order" then
          least v.content
        else
          (merge.mkOverride 100 null).priority;
      none = (merge.mkOptionDefault null).priority;
      min = a: b: if a < b then a else b;
    in
    lists: builtins.foldl' (a: v: min a (least v)) none lists;
  # The entries, each node's `holds` told whether a priority on `includes` drops the node were it listed there, as it
  # once was: whether `winning` outranks the priority its definition gives it. Lazy, one comparison.
  ranked =
    winning: entries:
    # no entry's nodes are opened here: its condition is asked first (`place`)
    map (
      e:
      e
      // {
        nodes = builtins.concatMap (
          n:
          if n ? brought then
            (if winning < winningPriority [ e.includes ] then broughtBy winning entries e n.at else [ ])
          else
            [
              (
                if n ? holds then
                  n
                  // {
                    holds = n.holds // {
                      outranked = winning < winningPriority [ (e.at [ ]) ];
                    };
                  }
                else
                  n
              )
            ]
        ) e.nodes;
      }
    ) entries;

  # A CLASS FUNCTION TAKEN FROM ANOTHER ASPECT WITH ITS SLOT (`inherit (other) nixos includes`, `other // { .. }`). It
  # stands in the copied list, but it is content of the class key beside it, where its slot is: a priority on `includes`
  # that drops the list does not drop it. In its definition's entry a node `{ brought = <the definition>; at = <what tells
  # it from another>; }` stands for those functions. It is read only where the list is dropped: any other list is as
  # written. An element whose slot the definition did not copy is an element of the list, and goes with it.
  # `broughtBy`: those of entry `e`. One that a standing list holds without its slot is not brought again.
  broughtBy =
    winning: entries: e: at:
    let
      functions =
        e:
        builtins.filter isPlacedFunction (
          leavesOf (_: l: if isList l then l else [ ]) [ ] (e.includes or [ ])
        );
      withSlot =
        e: x:
        builtins.any (
          n: n ? brought && holdsSlot x.meta.holds.slot (n.brought.${x.meta.holds.class} or null)
        ) e.nodes;
      same = x: builtins.filter (y: y.meta.holds.slot == x.meta.holds.slot);
      loose = builtins.concatMap (
        e:
        if builtins.all (c: c) e.when && winning >= winningPriority [ (e.includes or [ ]) ] then
          builtins.filter (x: !(withSlot e x)) (functions e)
        else
          [ ]
      ) entries;
    in
    prelude.imap0 (
      i: x:
      x
      // {
        # the function's own identifier, the definition that copied it, and which copy of that definition it is
        slot = "${x.meta.holds.slot} at ${at}, ${toString i}";
        holds = x.meta.holds // {
          outranked = true;
        };
      }
    ) (builtins.filter (x: withSlot e x && same x loose == [ ]) (functions e));
  # an element a loader lifted from a class key and the type placed, in the aspect that wrote it or in a copy
  isPlacedFunction = x: builtins.isAttrs x && (x.__guard or false) == true && (x.meta or { }) ? holds;
  holdsSlot =
    slot: m:
    if !(builtins.isAttrs m) then
      false
    else if propertyOf m == "merge" then
      builtins.any (holdsSlot slot) m.contents
    else if propertyOf m != null then
      holdsSlot slot m.content
    else
      m.key or null == slot || isList (m.imports or null) && builtins.any (holdsSlot slot) m.imports;
  # A list in a context function's result, `def`. An element that a priority had outranked in the aspect it was copied from
  # stands there for its slot alone. Where `def` copied no slot it is nothing. Where it did, it is refused there like a
  # function written there, so it leaves the position it was taken from: the relation would mint it by that position.
  arriving =
    def:
    builtins.concatMap (
      x:
      if !(isPlacedFunction x && x.meta.holds.outranked or false) then
        [ x ]
      else if holdsSlot x.meta.holds.slot (def.${x.meta.holds.class} or null) then
        [ (x // { meta = removeAttrs x.meta [ "loc" ]; }) ]
      else
        [ ]
    );
  # The same for a guard's body `def`, which passes no loader: its `includes`, under any property, and those of the unnamed
  # parts written in it. A finished aspect in the list is a reference and stays as it is.
  arrivingIn =
    def:
    if !(def ? includes) then
      def
    else
      def
      // {
        includes = mapLeaves true (
          _: l:
          if isList l then
            map (x: if builtins.isAttrs x && (x.__guard or false) != true && !(x ? id_hash) then arrivingIn x else x) (
              arriving def l
            )
          else
            l
        ) [ ] def.includes;
      };
  # whether a class value has the shape of a finished one; it reads nothing inside
  mayHoldSlot =
    m:
    builtins.isAttrs m
    && (
      if m ? _type then
        if m._type == "merge" then builtins.any mayHoldSlot m.contents else mayHoldSlot (m.content or null)
      else
        m ? imports || m ? key
    );

  # A FINISHED ASPECT GIVEN AGAIN (`other // { .. }`) passes its type as it is, so nothing places what a loader lifted from
  # the keys written beside it. Its nodes go into its list as they are, where delivery refuses them by name: they were
  # never typed, and must not be lost. So do those of the parts written in such a list. `taken` is in the table of a value
  # a loader found finished; a part it lowered there has entries and no registrations yet. Any other value is as it was.
  listedBack =
    table: v:
    let
      go =
        x:
        let
          t = x.${table};
        in
        if !(builtins.isAttrs x) || (x.__guard or false) == true || !(x ? ${table}) || !(builtins.isAttrs t) then
          x
        else if !(t ? taken) && (t ? records || !(t ? handed)) then
          x
        else
          (
            let
              nodes = builtins.filter (n: !(n ? brought)) (
                builtins.concatMap (e: if builtins.all (c: c) e.when then e.nodes else [ ]) (
                  entriesOf (t.handed or [ ])
                )
              );
              listed = x.includes or [ ];
            in
            asItself x
            // {
              includes = if isList listed then map go listed ++ map (unmarked table) nodes else listed;
            }
          );
      # `taken` is read here, and is no part of what the aspect is, nor of one nested in it. Where no node was handed over,
      # now or before, the table is the aspect's own again: the loader wrote what several definitions handed over, or none,
      # as one, and the two values would differ.
      asItself = builtins.mapAttrs (
        k: x:
        if !(builtins.isAttrs x) then
          x
        else if k == table then
          removeAttrs x [ "taken" ]
          // (
            if x ? taken && !(hasNodes (x.handed or [ ]) || hasNodes x.taken) then
              { handed = x.taken; }
            else
              { }
          )
        else if x ? id_hash && x ? key && (x.__guard or false) != true then
          asItself x
        else
          x
      );
    in
    if table == null then v else go v;

  # `includes`, merged from the definitions, with the entries' nodes in place. Which elements survived the merge is told
  # by merging, in the elements' stead, their addresses; the survivors are then merged once more without the priorities
  # that chose them, each entry's nodes after its own list. With no node it is the list as merged.
  # The list may also hold elements no entry wrote: those of a module that did not pass the loader, an aspect module of
  # the framework. They keep their places, and the entries' own elements are found among them (`among`).
  place =
    nodeAt: entries: v:
    if !(builtins.any (e: builtins.all (c: c) e.when && e.nodes != [ ]) entries) then
      v
    else
      let
        nodesIn =
          copied: e:
          if builtins.all (c: c) e.when then
            map nodeAt (builtins.filter (n: isPlacedFunction n == copied) e.nodes)
          else
            [ ];
        nodesOf = nodesIn false;
        name = at: i: builtins.toJSON (at ++ [ i ]);
        written = f: builtins.concatLists (prelude.imap0 f entries);
        names = mergeLists (
          written (
            i: e:
            prelude.optional (e ? includes) (
              mapLeaves true (
                at: l: if isList l then prelude.imap0 (j: mapLeaves true (_: _: name at j) [ ]) l else l
              ) [ i ] e.includes
            )
          )
        );
        foreign = builtins.length v != builtins.length names;
        # each survivor's place in `v`; null where they are not found there
        alive =
          if foreign then
            among
          else
            builtins.listToAttrs (
              prelude.imap0 (i: name: {
                inherit name;
                value = i;
              }) names
            );
        written' = builtins.listToAttrs (
          builtins.concatLists (
            written (
              i: e:
              prelude.optional (e ? includes) (
                leavesOf (
                  at: l:
                  if isList l then
                    prelude.imap0 (j: value: {
                      name = name at j;
                      inherit value;
                    }) l
                  else
                    [ ]
                ) [ i ] e.includes
              )
            )
          )
        );
        # The names in their order, each at the last element of `v` it can be: a module of the type stands before the
        # aspect's definitions, so of two alike the earlier is its. Only the nodes' places hang on it, never an element.
        among =
          let
            n = builtins.length names;
            fits =
              raw: x: if builtins.isString raw then builtins.isString x && x == raw else !(builtins.isString x);
            steps = builtins.genericClosure {
              startSet = [
                {
                  key = builtins.length v;
                  left = n;
                  hit = null;
                }
              ];
              operator =
                s:
                if s.key == 0 || s.left == 0 then
                  [ ]
                else
                  let
                    key = s.key - 1;
                    nm = builtins.elemAt names (s.left - 1);
                    hits = fits (settledIn written'.${nm}) (builtins.elemAt v key);
                  in
                  [
                    (builtins.seq hits {
                      inherit key;
                      left = if hits then s.left - 1 else s.left;
                      hit = if hits then nm else null;
                    })
                  ];
            };
          in
          if (prelude.last steps).left != 0 then
            null
          else
            builtins.listToAttrs (
              map (s: {
                name = s.hit;
                value = s.key;
              }) (builtins.filter (s: s.hit != null) steps)
            );
        # the nodes of the definitions of which no element is left, in their order; where the elements are not found, of
        # those that list none
        leading = written (i: e: if leads i e then nodesOf e else [ ]);
        leads =
          i: e:
          !(e ? includes)
          || (
            alive != null
            && !(builtins.any (x: x) (
              leavesOf (
                at: l: if isList l then builtins.genList (j: alive ? ${name at j}) (builtins.length l) else [ ]
              ) [ i ] e.includes
            ))
          );
        # the nodes by the element they stand after, and those before every known element
        after =
          builtins.foldl'
            (
              acc: x:
              if x ? node then
                (
                  if acc.at == null then
                    acc // { ahead = acc.ahead ++ [ x.node ]; }
                  else
                    acc
                    // {
                      nodes = acc.nodes // {
                        ${acc.at} = acc.nodes.${acc.at} or [ ] ++ [ x.node ];
                      };
                    }
                )
              else
                acc
                // {
                  at = toString alive.${x.name};
                  first = if acc.first == null then alive.${x.name} else acc.first;
                }
            )
            {
              at = null;
              first = null;
              ahead = [ ];
              nodes = { };
            }
            placed;
        placed = mergeLists (
          written (
            i: e: [
              (merge.mkMerge (
                prelude.optional (e ? includes) (
                  mapLeaves false (
                    at: l:
                    if isList l then
                      builtins.filter (x: x != null) (
                        builtins.genList (j: if alive ? ${name at j} then { name = name at j; } else null) (
                          builtins.length l
                        )
                      )
                    else
                      [ ]
                  ) [ i ] e.includes
                )
                ++ [ (if leads i e then [ ] else map (node: { inherit node; }) (nodesOf e)) ]
              ))
            ]
          )
        );
        others =
          if foreign && (alive == null || names == [ ]) then
            v ++ written (i: e: if leads i e then [ ] else nodesOf e)
          else if foreign then
            builtins.concatLists (
              prelude.imap0 (
                i: x: (if i == after.first then after.ahead else [ ]) ++ [ x ] ++ after.nodes.${toString i} or [ ]
              ) v
            )
          else
            map (x: if x ? node then x.node else builtins.elemAt v alive.${x.name}) placed;
      in
      leading ++ others ++ builtins.concatMap (nodesIn true) entries;

  # A fired function's own lifted nodes stand in the `includes` it returned, marked, for the door addresses them there.
  # One definition's `includes` split into what its author listed and an entry for the nodes.
  # A mark is `<alone | beside> <JSON of the coordinates read>`: on a node still unfired beside its condition, on one that
  # fired in place in the table.
  markOf =
    table: x:
    if !(builtins.isAttrs x) then
      null
    else if (x.__guard or false) == true then
      x.lifted or null
    else if table != null && x ? ${table} && builtins.isAttrs x.${table} then
      x.${table}.mark or null
    else
      null;
  isMarked = table: x: markOf table x != null;
  # Whether an element of a folded `includes` is a lifted node, for a reader that shows the list as its author wrote it. A
  # node still unfired says so in its `meta` (`holds`, on a copy of it too), or by its mark; a fired one is its one class
  # value, which the loader gave its `__lift`. An element that throws when asked is the author's.
  isLiftedNode =
    table: x:
    let
      keys = builtins.filter (k: k != "includes" && k != table) (builtins.attrNames x);
      asked = builtins.tryEval (
        isMarked table x
        ||
          builtins.isAttrs x
          && (
            if (x.__guard or false) == true then
              (x.meta or { }) ? holds
            else
              builtins.length keys == 1
              && builtins.any (v: builtins.isAttrs v && v ? __lift) (
                leavesOf (_: v: [ v ]) [ ] x.${builtins.head keys}
              )
          )
      );
    in
    asked.success && asked.value;
  # the mark says whether the author of the definition wrote an `includes` beside the function; where not, the list the
  # nodes stood in is no definition of `includes`, and outranks nobody's default
  isAlone = table: x: isMarked table x && prelude.hasPrefix "alone" (markOf table x);
  # Whether a marked node reads a coordinate the instance around it does not carry (`taken`): one still unfired waits for
  # one, one that fired in place says what it read.
  readsBeyond =
    table: taken: x:
    isMarked table x
    && (
      (x.__guard or false) == true
      || builtins.any (k: !(builtins.elem k taken)) (
        builtins.fromJSON (builtins.head (builtins.match "[a-z]+ (.*)" (markOf table x)))
      )
    );
  # A property a module function's result carries. A loader marks it (`returnedMark`), at the aspect's own positions.
  returnedMark = "gen-aspects:returned-property";
  withoutReturned =
    v:
    if propertyOf v == null then
      v
    else if v ? ${returnedMark} then
      merge.mkMerge [ ]
    else if v._type == "merge" then
      v // { contents = map withoutReturned v.contents; }
    else
      v // { content = withoutReturned v.content; };
  # The addresses that survive the ordinary merge of several `includes`, each list as it stands, nodes among the elements.
  # What a module function returned does not take part.
  survivors =
    lists:
    prelude.genAttrs (mergeLists (
      prelude.imap0 (
        i: v:
        mapLeaves true (
          at: l: if isList l then prelude.imap0 (j: _: builtins.toJSON (at ++ [ j ])) l else l
        ) [ i ] (withoutReturned v)
      ) lists
    )) (_: null);
  unmarked =
    table: x:
    removeAttrs x (
      [
        "slot"
        "holds"
        "lifted"
      ]
      ++ prelude.optional ((x.__guard or false) != true && isMarked table x) table
    );
  # `serves <address> <node>` says whether a node is handed on.
  splitMarked =
    table: serves: i: written: v:
    let
      nodesIn =
        when: at: x:
        let
          ty = propertyOf x;
        in
        if isList x then
          [
            {
              inherit when;
              nodes = builtins.concatLists (
                prelude.imap0 (j: n: prelude.optional (isMarked table n && serves (at ++ [ j ]) n) n) x
              );
            }
          ]
        else if ty == "merge" then
          builtins.concatLists (prelude.imap0 (j: nodesIn when (at ++ [ j ])) x.contents)
        else if ty != null then
          nodesIn (if ty == "if" then when ++ [ x.condition ] else when) at x.content
        else
          [ ];
      own = mapLeaves true (
        _: l:
        if !(isList l) then
          l
        else if l != [ ] && builtins.all (isAlone table) l then
          merge.mkMerge [ ]
        else
          builtins.filter (x: !(isMarked table x)) l
      ) [ ] v;
    in
    {
      includes = own;
      entries = [
        {
          when = [ ];
          # the definition is a fired body: its list may hold such functions too (`broughtBy`)
          nodes =
            if builtins.any isPlacedFunction (leavesOf (_: l: if isList l then l else [ ]) [ ] own) then
              [
                {
                  brought = written;
                  at = toString i;
                }
              ]
            else
              [ ];
          includes = own;
        }
      ]
      ++ nodesIn [ ] [ i ] v;
    };
}
