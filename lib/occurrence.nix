# FOR WHOM AN INCLUDED ASPECT IS. The walk is `expanded` in lib/instance.nix, one for every tree; this file holds what
# it asks about occurrences: for whom an instance stands where it was included, whether that matters below it, and how
# the occurrences of one instance are read side by side at the end.
#
# A name is looked up in the scope that holds it. What the aspect brings belongs to the occurrence that includes it.
#
# AN OCCURRENCE is an instance (an aspect and what it received) and the entities it stands for: those it received and
# those of the occurrence that includes it. It is made of ids alone, never of the way that led there, so two ways to
# one occurrence are one. The instance is one vertex for all who include it, applied once. `carry` are the entities
# of an occurrence that its instance did not receive and the scope does not hold. Where there are any, `at` is its
# key; where there are none, its key is the instance's id, as if nobody had been asked about.
#
# FOR WHOM A WAY IS CLOSED. Where a definition of an entity below forces an aspect's list away, what that list brings is
# for the others, through any number of aspects. `lost`, of an arrival, are the entities for whom its own list is
# lost: they follow from the occurrence and are no part of its key. `gone` are those for whom the way that led to it is
# closed, as far as they are below the entity that it is for: they are part of the key, beside `carry`, so an aspect that
# a closed way and an open one lead to is two occurrences, and the scope has both. No id of an instance depends on them.
#
# THE WALK ENDS. Containment is a forest and an argument is read at the scope, so an instance has at most one
# occurrence for each set of innermost entities that ways can hold.
#
# SEVERAL DEFINITIONS. Each definition of an aspect is a part of its own, for the entities that it takes. Within one
# occurrence its parts count as one aspect: their lists compete, and what one of them cuts is cut below all. A part
# whose list lost is `barred` for this occurrence alone: nothing is led on from it here, and another occurrence of the
# same instance keeps its list.
#
# WHO ASKED MATTERS only where something below reads it. Where nothing does, one occurrence stands for all who ask, so
# a chain that many share is walked once (`lookAhead`).
{
  prelude,
  core,
  cnf,
  GT,
  sc,
  cut,
  cutting,
  suppliedNames,
  set,
  unique,
  once,
  mintable,
  guardValue,
  readsFor,
  defsOf,
  declinedOf,
  canOpen,
  rdoor,
}:
let
  ids = map (m: m.id);
  by = f: xs: builtins.listToAttrs (map f xs);

  # ── what an occurrence is ──
  # Of what an occurrence received, what the scope `n` does not hold from the same source.
  openAt =
    n: received:
    let
      held = builtins.intersectAttrs received sc.${n}.sources;
    in
    if held == received then
      { }
    else if builtins.intersectAttrs held received == held then
      removeAttrs received (builtins.attrNames held)
    else
      prelude.filterAttrs (k: src: (sc.${n}.sources.${k} or null) != src) received;
  # What is minted at the meet `s` stands for those of the meet that it did not receive itself.
  standing =
    s: ms:
    if s ? gone then
      map (
        m:
        let
          carry = removeAttrs (s.open or { }) (builtins.attrNames m.tuple.sources);
          gone =
            if m.fired.t ? levels then
              s.goneBelow.${m.fired.t.sources.${builtins.head m.fired.t.levels}} or [ ]
            else
              s.gone;
        in
        if carry == { } && gone == [ ] then
          m
        else
          m
          // {
            inherit carry;
            at = builtins.toJSON (
              [
                m.id
                carry
              ]
              ++ (if gone == [ ] then [ ] else [ gone ])
            );
            ${if gone == [ ] then null else "gone"} = gone;
          }
      ) ms
    else if s.open or { } == { } then
      ms
    else
      map (
        m:
        let
          carry = removeAttrs s.open (builtins.attrNames m.tuple.sources);
        in
        if carry == { } then
          m
        else
          m
          // {
            inherit carry;
            at = builtins.toJSON [
              m.id
              carry
            ];
          }
      ) ms;
  # An arrival of an instance that holds functions, with the tuple it was fired in: what its parts are read at.
  partKey =
    m:
    builtins.toJSON (
      [
        m.id
        m.fired.t.sources
        (m.carry or { })
      ]
      ++ (if m ? gone then [ m.gone ] else [ ])
    );
  # The vertex of an arrival: the instance, whoever includes it.
  instanceOf =
    m:
    if m ? at || m ? lost || m ? also || m ? barred || m ? wider then
      removeAttrs m [
        "at"
        "carry"
        "gone"
        "lost"
        "also"
        "barred"
        "bare"
        "wider"
      ]
    else
      m;
  leadsOn = v: v.walked != [ ] || v.plain != [ ] || v.parts != [ ];
  # The key of an arrival. One that leads to nothing has nobody to hand it to, and where nothing below asks for
  # whom it is, one stands for all (`alike`, of `lookAhead`).
  occurrenceIn =
    alike: seen: m:
    let
      same = alike.${m.id} or "";
    in
    if !(m ? at) || !(leadsOn (seen.${m.id} or m)) then
      m.id
    else if same == "" then
      m.at
    else
      same;
  # Only an aspect with several definitions has a part that loses its list.
  several = defsOf != { };
  listed = if several then builtins.filter (m: !(m ? barred)) else (ms: ms);

  # ── what a walk knows of them, per scope ──
  # `far`: what each key that is no id stands for. `under`: under which keys an occurrence arrived, where a cut is in
  # force. `split`: the parts that lost their list or say less than another. `closed`: of each key, for whom its own list
  # is lost. The rest is what `lookAhead` found.
  noOccurrence = {
    far = { };
    closed = { };
    under = { };
    split = [ ];
    alike = { };
    once = { };
    made = { };
    first = { };
    shared = { };
  };
  occAt = st: n: st.occ.${n} or noOccurrence;
  idIn =
    st: n: key:
    (st.occ.${n}.far.${key} or { id = key; }).id;
  keyIn = st: n: occurrenceIn (occAt st n).alike st.seen;
  # The vertex as the occurrence `key` of the scope `n` stands.
  standingAt =
    st: n: key:
    if st.occ ? ${n} && st.occ.${n}.far ? ${key} then
      let
        o = st.occ.${n}.far.${key};
      in
      st.seen.${o.id}
      // {
        at = key;
        inherit (o) carry;
        ${if o ? gone then "gone" else null} = o.gone;
        ${if st.occ.${n}.closed ? ${key} then "lost" else null} = st.occ.${n}.closed.${key};
      }
    else if st.occ ? ${n} && st.occ.${n}.closed ? ${key} then
      st.seen.${key} // { lost = st.occ.${n}.closed.${key}; }
    else
      st.seen.${key};
  # For whom the own list of each arrival is lost, by its key.
  closedOf =
    ms:
    by (m: {
      name = m.at or m.id;
      value = m.lost;
    }) (builtins.filter (m: m ? lost) ms);
  # Each arrival that stands for somebody, by its key.
  keyed =
    alike: seen: ms:
    map (m: {
      name = occurrenceIn alike seen m;
      value = {
        inherit (m) id carry;
        ${if m ? gone then "gone" else null} = m.gone;
      };
    }) (builtins.filter (m: m ? at) ms);
  farOf = ks: builtins.listToAttrs (builtins.filter (k: k.name != k.value.id) ks);
  keysOf =
    ks: ms: if ks == [ ] then ids ms else map (k: k.name) ks ++ ids (builtins.filter (m: !(m ? at)) ms);
  # What the scope knows once `came` arrived. `told`: what was asked of them (`askedOf`); `visits`: their keys under a
  # cut.
  knownWith =
    before: told: visits: came:
    (if told == null then before else told.below)
    // {
      far = farOf (if visits != null then visits else told.keys or [ ]) // before.far;
      under =
        if visits == null then
          before.under
        else
          builtins.zipAttrsWith (_: builtins.concatLists) (
            [ before.under ] ++ map (k: { ${k.value.from} = [ k.name ]; }) visits
          );
      split = before.split ++ builtins.filter (m: m ? barred || m ? wider) came;
      ${if builtins.catAttrs "lost" came != [ ] then "closed" else null} = before.closed // closedOf came;
    };

  # ── several definitions ──
  # The parts of an aspect at a meet, as one occurrence holds them (`q.held`). `bare`: the part without its list.
  inOccurrence =
    bare: against: minted:
    let
      parts = builtins.filter (x: x.q ? held) minted;
      first = builtins.foldl' (
        acc: x: if acc == null || x.p != null && x.p < acc then x.p else acc
      ) null parts;
      also =
        if !cutting || parts == [ ] || builtins.tail parts == [ ] then
          { }
        else
          builtins.foldl' (acc: x: acc // core.cutsOf x.m.aspect x.m.entry) { } parts;
    in
    x:
    let
      loses = x.q ? held && x.p != null && first < x.p && x.m.entry.includes != [ ];
    in
    x.m
    // {
      inherit against;
      ${if x.q ? wider then "wider" else null} = x.wider // {
        inherit against;
      };
      ${if x.q ? held && also != { } then "also" else null} = also;
      ${if loses then "barred" else null} = true;
      ${if loses then "bare" else null} = bare x.q;
    };

  # ── whether who asked matters below ──
  # what an aspect can read of its context, asked of the aspect alone
  readsAt = builtins.mapAttrs (
    a: v:
    if v ? fragments then
      readsFor v
    else
      GT.derivedReads cnf (if cnf.nodeKinds == null then suppliedNames.names else { }) (guardValue a)
  ) (prelude.filterAttrs (_: mintable) core.walkNodeData);
  mattersAt =
    n: x:
    builtins.any (k: !(sc.${n}.sources ? ${k})) (
      if x ? guard then
        GT.derivedReads cnf (if cnf.nodeKinds == null then suppliedNames.names else { }) x.guard
      else
        readsAt.${x} or [ "" ]
    );
  # One look-ahead for both walks. `qs` are arrivals `{ m; … }` that stand for somebody; `keyOf` names what is asked
  # about (the instance, or the instance and the set of its visit). It is asked once such a one has a second
  # occurrence: from the first on through what it leads to, up to the first aspect that can read a name the scope
  # does not hold or to an inner part, and back from there, so that a cycle is asked once.
  # `onward q v` is what the walk itself does at the vertex `v`: `{ ends; next; }`, and its record `holder` where the
  # walk can use it again. `alike.<key>` is the key of the occurrence that stands for all, `""` where none does. What
  # was made on the way is kept for the walk (`made`, `first`, `shared`), so that nothing is applied twice.
  lookAhead =
    {
      seen,
      known,
      keyOf,
      onward,
    }:
    qs:
    let
      open = builtins.groupBy keyOf (builtins.filter (q: !(known.alike ? ${keyOf q})) qs);
      firstOnes = builtins.mapAttrs (key: qs: known.once.${key} or (builtins.head qs)) open;
      twice = builtins.filter (key: builtins.any (q: q.m.at != firstOnes.${key}.m.at) open.${key}) (
        builtins.attrNames open
      );
      nodeOf =
        q:
        let
          inherit (q) m;
          v = (seen.${m.id} or m) // {
            inherit (m) at carry;
            ${if m ? gone then "gone" else null} = m.gone;
            ${if m ? lost then "lost" else null} = m.lost;
          };
          key = keyOf q;
          told = known.alike.${key} or null;
          on = onward q v;
          ends = if told != null then told == "" else v.parts != [ ] || on.ends;
        in
        {
          inherit
            key
            m
            told
            ends
            on
            ;
          next =
            if told != null || ends then
              [ ]
            else
              map nodeOf (builtins.filter (c: c.m ? at && leadsOn (seen.${c.m.id} or c.m)) on.next);
        };
      region = builtins.genericClosure {
        startSet = map (key: nodeOf firstOnes.${key}) twice;
        operator = x: x.next;
      };
      # back from those that end
      into = builtins.groupBy (e: e.to) (
        builtins.concatMap (
          x:
          map (c: {
            to = c.key;
            inherit (x) key;
          }) x.next
        ) region
      );
      matter = set (
        map (x: x.key) (
          builtins.genericClosure {
            startSet = map (x: { inherit (x) key; }) (builtins.filter (x: x.ends) region);
            operator = x: into.${x.key} or [ ];
          }
        )
      );
      asked = builtins.filter (x: x.told == null) region;
      reached = builtins.concatMap (x: map (c: c.m) x.next) region;
    in
    if open == { } then
      known
    else if twice == [ ] then
      known // { once = known.once // firstOnes; }
    else
      known
      // {
        once = known.once // firstOnes;
        alike =
          known.alike
          // by (x: {
            name = x.key;
            value = if matter ? ${x.key} then "" else x.m.at;
          }) asked;
        made =
          known.made
          // by (x: {
            name = x.m.at;
            value = x.on.holder;
          }) (builtins.filter (x: x.on ? holder) asked);
        first =
          known.first
          // by (m: {
            name = m.id;
            value = m;
          }) reached;
        # by aspect: all of them read only what the scope holds
        shared =
          known.shared
          //
            by
              (m: {
                name = m.aspect;
                value = m;
              })
              (
                builtins.filter (
                  m: !(defsOf ? ${m.aspect}) && !(m ? gone) && !((guardValue m.aspect) ? writtenAtClassKey)
                ) reached
              );
      };
  # The look-ahead of a pass without a cut: what it found, and the keys of what came. `holderOf known key v`: what the
  # walk makes of the vertex `v`. Asked where something that came stands for somebody.
  askedOf =
    n: known: seen: holderOf: came:
    let
      on = listed came;
      below = lookAhead {
        inherit seen known;
        keyOf = q: q.m.id;
        onward =
          q: v:
          let
            holder = holderOf known q.m.at v;
          in
          {
            inherit holder;
            ends = !(v.clear or true) || builtins.any (mattersAt n) (v.params ++ v.statics);
            next = map (m: { inherit m; }) (
              listed (holder.direct ++ builtins.concatMap (r: r.value.mints) holder.exits)
            );
          };
      } (map (m: { inherit m; }) (builtins.filter (m: m ? at && leadsOn seen.${m.id}) on));
    in
    {
      inherit below;
      keys = keyed below.alike seen on;
    };

  # ── read side by side ──
  # the aspects that an occurrence of the vertex `v` asked for: all that it lists, unless a cut took some away
  asksOf = v: k: k.asked or (if v.statics == [ ] then v.walked else once (v.walked ++ v.statics));
  # Asked where a scope met an occurrence. The edges of an instance are those of any of its occurrences. `all`: each of them, where there are several.
  joined =
    st:
    let
      # UNDER WHICH INSTANCE A PART IS LISTED, where not its own: the one the scope has anyway that says more at the
      # same entities, or, where every occurrence of it here lost its list, the one without a list.
      instead = builtins.mapAttrs (
        n: _:
        let
          kept = set (map (idIn st n) (builtins.attrNames st.reached.${n}));
          other =
            m:
            if m ? wider && kept ? ${m.wider.id} then
              m.wider
            else if m ? barred && !(kept ? ${m.id}) then
              m.bare
            else
              null;
          inherit (occAt st n) split;
        in
        if split == [ ] then
          { }
        else
          by (m: {
            name = m.id;
            value = other m;
          }) (builtins.filter (m: other m != null) split)
      ) st.kids;
      listedAs = n: if instead.${n} == { } then (ms: ms) else map (m: instead.${n}.${m.id} or m);
      swapped = builtins.concatMap builtins.attrValues (builtins.attrValues instead);
      # What some occurrence asked for and nothing decided there: the edges of the others do not stand for it.
      nameOf = a: a.key or a;
      undecidedIn =
        v: k:
        let
          got = builtins.groupBy (m: m.aspect) k.children;
        in
        map nameOf (
          builtins.filter (a: !(got ? ${nameOf a}) && declinedOf { } k.meet [ a ] == [ ]) (asksOf v k)
        );
      # Only the rows of an instance with a second occurrence, or listed elsewhere, are touched.
      kids = builtins.mapAttrs (
        n: ks:
        let
          moved = instead.${n};
          keys = builtins.filter (key: ks ? ${key}) (builtins.attrNames ((occAt st n).far // moved));
          rows = builtins.mapAttrs (
            id: keys:
            let
              v = st.seen.${id};
              all =
                prelude.optional (ks ? ${id} && !(moved ? ${id})) ks.${id}
                ++ map (
                  key:
                  let
                    of = idIn st n key;
                  in
                  if moved ? ${of} then ks.${key} // { asked = asksOf st.seen.${of} ks.${key}; } else ks.${key}
                ) keys;
              open =
                if builtins.any (a: canOpen.${nameOf a} or true) (asksOf v (builtins.head all) ++ v.walked) then
                  set (builtins.concatMap (undecidedIn v) all)
                else
                  { };
              children = builtins.concatMap (k: k.children) all;
            in
            if builtins.tail all == [ ] then
              builtins.head all
            else
              builtins.head all
              // {
                inherit all;
                children = if open == { } then children else builtins.filter (m: !(open ? ${m.aspect})) children;
              }
          ) (builtins.groupBy (key: (moved.${idIn st n key} or { id = idIn st n key; }).id) keys);
          joined = removeAttrs ks keys // rows;
        in
        if moved == { } then
          joined
        else
          builtins.mapAttrs (_: k: k // { children = listedAs n k.children; }) (
            by (m: {
              name = m.id;
              value = {
                meet = sc.${n};
                children = [ ];
                asked = [ ];
              };
            }) (builtins.attrValues moved)
            // joined
          )
      ) st.kids;
    in
    st
    // {
      inherit kids instead;
    }
    // (
      if swapped == [ ] then
        { }
      else
        rec {
          edges = builtins.mapAttrs listedAs st.edges;
          inner = builtins.mapAttrs (
            n:
            map (
              h:
              h
              // {
                holder = (instead.${n}.${h.holder} or { id = h.holder; }).id;
                made = map (x: x // { m = builtins.head (listedAs n [ x.m ]); }) h.made;
              }
            )
          ) st.inner;
          # what is listed nowhere is no vertex
          seen =
            let
              listing = set (
                ids (
                  builtins.concatLists (builtins.attrValues edges)
                  ++ builtins.concatMap (ks: builtins.concatMap (k: k.children) (builtins.attrValues ks)) (
                    builtins.attrValues kids
                  )
                  ++ builtins.concatMap (builtins.concatMap (h: map (x: x.m) h.made)) (builtins.attrValues inner)
                )
              );
            in
            builtins.intersectAttrs listing (
              st.seen
              // by (m: {
                name = m.id;
                value = st.seen.${m.id} or m;
              }) swapped
            );
        }
    );

  # ── the occurrences of a scope, unjoined ──
  # `<key> = { instance; leads.<aspect> = [ key ]; parts.<place> = [ key ]; follows.<place> = [ target ]; }`, and under
  # `""` what the scope asked for itself. An occurrence that stands for nobody the scope does not hold has its
  # instance's id for a key. `parts`: the functions written in the body, by where they stand in it. `follows`: the
  # targets that the occurrence follows at each place, `null` where it follows all of them, and `{ }` where its list was
  # lost. Ids and keys alone. `st`: the finished walk before `joined`; `instead`: under which instance a part is listed.
  occurrencesOf =
    n: st: instead:
    let
      occ = occAt st n;
      rows = st.kids.${n};
      inner = builtins.groupBy (h: h.by) (st.inner.${n} or [ ]);
      # One that stands for all who ask under a set of cuts is asked first below another such.
      isShared = key: occ.far.${key}.shared or false;
      sharedOf = builtins.groupBy (idIn st n) (
        builtins.filter (key: rows ? ${key} && isShared key) (builtins.attrNames occ.far)
      );
      keysTo =
        of: m:
        let
          key = keyIn st n m;
        in
        if m ? barred then
          [ "${m.id}/barred" ]
        else if m ? at && isShared of && sharedOf ? ${m.id} then
          sharedOf.${m.id}
        else if m ? at && occ.under ? ${m.at} then
          builtins.filter (key: rows ? ${key}) (unique ([ key ] ++ occ.under.${m.at}))
        else
          [ key ];
      leads =
        of: ms:
        builtins.mapAttrs (_: ms: unique (builtins.concatMap (keysTo of) ms)) (
          builtins.groupBy (m: m.aspect) ms
        );
      instance = id: instead.${id}.id or id;
      followed = if cutting then cut.followedBy n st else { };
      # What the scope asked for itself.
      own = builtins.concatMap (r: r.mints) (
        builtins.filter (r: r.meet.sources == sc.${n}.sources && !(r.meet ? gone)) (
          builtins.attrValues st.handled.${n}
        )
      );
      placeIn =
        holder: m:
        let
          above = builtins.length st.seen.${holder}.fired.loc;
          inherit (m.fired) loc;
        in
        builtins.concatStringsSep "/" (
          builtins.genList (i: builtins.elemAt loc (above + i)) (builtins.length loc - above)
        );
      partsIn =
        of: hs:
        builtins.mapAttrs (_: xs: unique (builtins.concatMap (x: keysTo of x.m) xs)) (
          builtins.groupBy (x: x.place) (
            builtins.concatMap (
              h:
              map (m: {
                place = placeIn h.holder m;
                inherit m;
              }) (h.led or (map (x: x.m) h.made))
            ) hs
          )
        );
      # An occurrence that kept of its list only what was written at a class key, listed under the whole instance, follows
      # no target of that one. What is written in place there is followed by whoever leads to the instance, so beside
      # such content it cannot be said of this one.
      followsAt =
        key:
        let
          v = st.seen.${idIn st n key};
        in
        if instead == { } || !(instead ? ${v.id} && v.minted ? partsOf) then
          followed.${key} or null
        else if v.minted.besideOthers then
          throw "${rdoor} (`byNode.${n}.occurrences`): aspect `${v.aspect}` is included for some of the entities of scope '${n}' with its list forced away by another definition, and keeps what was written at a class key. That content stands in one instance with content written in the same list, and which of it is meant for those entities alone cannot be told apart. Write the content of that list as an aspect of its own and include it by name."
        else
          { ${instance v.id} = [ ]; };
      empty = {
        leads = { };
        parts = { };
      };
    in
    builtins.mapAttrs (key: k: {
      instance = instance (idIn st n key);
      leads = leads key k.children;
      parts = partsIn key (inner.${key} or [ ]);
      follows = followsAt key;
    }) rows
    // by (m: {
      name = "${m.id}/barred";
      value = empty // {
        instance = instance m.id;
        follows = { };
      };
    }) (builtins.filter (m: m ? barred) occ.split)
    // {
      "" = empty // {
        instance = null;
        follows = followed."" or null;
        leads = leads "" own;
      };
    };
in
{
  inherit
    askedOf
    asksOf
    closedOf
    farOf
    idIn
    inOccurrence
    instanceOf
    joined
    keyIn
    keyed
    keysOf
    knownWith
    leadsOn
    listed
    lookAhead
    mattersAt
    noOccurrence
    occAt
    occurrenceIn
    occurrencesOf
    openAt
    partKey
    several
    standing
    standingAt
    ;
}
