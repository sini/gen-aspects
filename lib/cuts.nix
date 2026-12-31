# WHAT THE WALK DOES WITH A CUT (ADR-0041). The walk is `expanded` in lib/instance.nix, one for every tree;
# this file holds what it asks where something can be cut: the sets, the places, the static part under a
# set, which visits are needless, and what is published at the end.
#
# An aspect that cuts `x` says: below me, `x` is not visited. Whether `x` is there therefore depends on
# the way to it, so under a cut the walk is over VISITS, not over elements: a visit is an element, the
# tuple it is read at, and the set of the cuts in force there.
#
#   - a scope's members are visited with the scope's own cuts;
#   - a visit goes on to each target of its element with its set and what the element cuts itself,
#     unless the target is in that set;
#   - an inner part is its holder's own content: it takes the set of the place it is written at and is
#     never tested against it, though its edge names the holder's aspect.
#
# The test reads data the visit carries, never an answer of the walk, so the visits have one least
# solution, finite and the same in every list order. A mint is one per id and tuple, as without cuts:
# the visits decide which edges there are, never how often a function is applied.
#
# WHERE VISITS BEGIN. A scope has a state here (`cuts.<node>` of the walk) from the pass that meets its first
# cut, and `null` until then: up to there every element was reached with nothing cut, and the walk is the
# plain one. An instance is asked one question, whether it or its static includes cut (`clear`).
#
# WHAT IS DROPPED. A visit is not made again beside one of the same element and the same tuple that
# reaches all it would: one whose set is contained in its own, or (a static element) one that differs in
# cuts that nothing below it tests (`testedBelow`). Neither changes an answer.
#
# WHAT IS KEPT FOR THE READERS. Every place that was visited, with each target that was stopped there and
# each that was asked for. `declined` and `undecided` read the second list, so the guard of a target that
# is stopped everywhere is never asked. A PLACE is an element's id, with `/includes/<i>` for each level of
# inline content below it; the scope itself is the place `""`.
{
  prelude,
  core,
  rdoor,
  cuts,
  sc,
  nodeData,
  set,
  unique,
  mintable,
  isGuardLeaf,
  missingTarget,
  placedRequests,
  paramsFrom,
  names,
  byIdentity,
  readsOf,
  nodeNames,
  byNode,
  walkOf,
}:
let
  # ── sets of ids ──
  within = c: d: removeAttrs c (builtins.attrNames d) == { };
  join =
    c: d:
    if d == { } then
      c
    else if c == { } then
      d
    else
      c // d;
  concat = f: xs: builtins.concatLists (map f xs);

  # ── a scope's own cuts ──
  strayScopes = builtins.filter (k: !(sc ? ${k})) (builtins.attrNames cuts);
  rootCutsOf =
    n:
    let
      door = "${rdoor} (`cuts.${n}`)";
      list = cuts.${n} or [ ];
      unknown = builtins.filter (
        m: !(builtins.isString m && (core.walkNodeData ? ${m} || nodeData ? ${m}))
      ) list;
      m = builtins.head unknown;
    in
    if !(builtins.isAttrs cuts) then
      throw "${rdoor}: `cuts` must be an attrset `<scope> = [ <aspect id> ]` of what each scope does not visit, `{ }` when nothing is cut, not a ${builtins.typeOf cuts}."
    else if strayScopes != [ ] then
      throw "${rdoor}: `cuts` names ${
        names (map (k: "'${k}'") strayScopes)
      }, which `scopes` does not hand; what a scope cuts is written under that scope's own name."
    else if !(builtins.isList list) then
      throw "${door}: must be a list of facts ids, not a ${builtins.typeOf list}."
    else if unknown != [ ] then
      throw "${door}: ${
        if builtins.isString m then "'${m}'" else "a value of type ${builtins.typeOf m}"
      } is not a node of this tree; a cut is a `graphFacts` node id, as a member is (resolve a local key through `nodeIdOf`)."
    else
      set list;

  # ── what an element says at each of its places ──
  # `places`: each place with all that is cut there by the element itself; reading it opens the lists.
  # `entries`: each include that leaves the element, with its place and that same set.
  planOf =
    who:
    let
      go =
        place: above: elem: sites:
        let
          own = core.cutsOf who elem;
          here = join above own;
          elems = elem.includes or [ ];
          size = builtins.length elems;
          inside = builtins.concatLists (
            prelude.imap0 (
              i: s:
              if s.kind == "local" then
                if s.part or false then
                  [ ]
                else
                  [
                    {
                      entry = {
                        inherit place;
                        inherit (s) target;
                        cuts = here;
                      };
                    }
                  ]
              else if s.kind == "content" then
                go "${place}/includes/${toString i}" here (
                  if i < size then builtins.elemAt elems i else { }
                ) s.sites
              else
                [ ]
            ) sites
          );
        in
        builtins.seq own (
          [
            {
              name = place;
              value = here;
            }
          ]
          ++ inside
        );
    in
    place: elem: sites:
    let
      all = go place { } elem sites;
      places = builtins.filter (x: x ? name) all;
    in
    builtins.seq (builtins.length all) {
      cutAt = builtins.listToAttrs places;
      # one union over all the places: joining them one by one copies the set once for each place that cuts
      cuts = builtins.zipAttrsWith (_: _: null) (builtins.catAttrs "value" places);
      entries = concat (x: if x ? entry then [ x.entry ] else [ ]) all;
    };
  # An include of a static declaration carries the request `lib/facts.nix` made of it (a placed guard's
  # own value), by position.
  staticPlan = builtins.mapAttrs (
    a: v:
    let
      p = planOf a a v core.localSites.${a};
    in
    p
    // {
      entries = prelude.imap0 (i: e: e // { x = builtins.elemAt placedRequests.${a} i; }) p.entries;
    }
  ) core.walkNodeData;
  valueAt = id: core.walkNodeData.${id} or (nodeData.${id} or (missingTarget id));
  isParam = x: x ? guard || mintable (valueAt x.key);
  planAt = id: staticPlan.${id} or (missingTarget id);
  # Whether nothing below a declaration cuts, as far as a visit with no cut goes: the walk stops where a
  # cut is written. One fact per declaration, shared by every scope.
  cutless = builtins.mapAttrs (
    a: _:
    builtins.all (x: isParam x || (planAt x.key).cuts == { }) (
      builtins.genericClosure {
        startSet = [ { key = a; } ];
        operator = x: if isParam x || (planAt x.key).cuts != { } then [ ] else placedRequests.${x.key};
      }
    )
  ) core.walkNodeData;
  cutlessAt = id: cutless.${id} or (missingTarget id);

  # ── the static part of the walk, at one tuple ──
  # Whether a kept visit makes one with the cuts `d` needless.
  covers =
    d: k:
    within k.cuts d
    || (k ? tested && k.tested != null && within (builtins.intersectAttrs k.tested k.cuts) d);
  # The targets tested below the static `id` when it is visited with `c`, or null where that cannot be
  # seen: at a guard or a function, whose content is not there yet, decided or not. It gives up as well at
  # a target that a cut found on the way names, so it opens nothing that the visit does not.
  testedBelow =
    id: c:
    let
      go =
        st:
        let
          plans = map planAt st.ids;
          own = builtins.foldl' (acc: p: join acc p.cuts) st.own plans;
          entries = concat (p: p.entries) plans;
          open = builtins.filter (e: !(c ? ${e.target})) entries;
          seen = st.seen // set st.ids;
          ids = builtins.attrNames (removeAttrs (set (map (e: e.target) open)) (builtins.attrNames seen));
          tested = st.tested // set (map (e: e.target) entries);
        in
        if builtins.any (e: own ? ${e.target} || isParam e.x) open then
          null
        else if ids == [ ] then
          tested
        else
          go {
            inherit
              ids
              own
              seen
              tested
              ;
          };
    in
    go {
      ids = [ id ];
      own = { };
      seen = { };
      tested = { };
    };
  # Visits `[ { key; cuts; } ]` added to the kept ones of their element: the kept lists, and what is new.
  admit =
    record: keptBefore: visits:
    let
      lists = builtins.mapAttrs (
        id:
        builtins.foldl' (ks: q: if builtins.any (covers q.cuts) ks then ks else ks ++ [ (record id q) ]) (
          keptBefore.${id} or [ ]
        )
      ) (builtins.groupBy (q: q.key) visits);
    in
    rec {
      kept = keptBefore // lists;
      # per element, the sets that are new
      now = builtins.mapAttrs (_: map (q: q.cuts)) (builtins.groupBy (q: q.key) fresh);
      fresh = concat (
        id:
        let
          old = builtins.length (keptBefore.${id} or [ ]);
        in
        map (k: {
          key = id;
          inherit (k) cuts;
        }) (prelude.genList (i: builtins.elemAt lists.${id} (old + i)) (builtins.length lists.${id} - old))
      ) (builtins.attrNames lists);
    };
  staticVisit = id: q: {
    inherit (q) cuts;
    tested = testedBelow id q.cuts;
  };
  # What a visit does with each include of its element.
  moves =
    at: c: entries:
    map (
      e:
      let
        d = join c e.cuts;
      in
      e
      // {
        inherit at;
        cuts = d;
        stopped = d ? ${e.target};
      }
    ) entries;
  staticWalk =
    visits:
    let
      go =
        st:
        if st.queue == [ ] then
          st
        else
          let
            a = admit staticVisit st.kept st.queue;
            ms = concat (q: moves q.key q.cuts (planAt q.key).entries) a.fresh;
            on = builtins.partition (m: isParam m.x) (builtins.filter (m: !m.stopped) ms);
          in
          go {
            inherit (a) kept;
            queue = map (m: {
              key = m.target;
              inherit (m) cuts;
            }) on.wrong;
            exits = st.exits ++ on.right;
            moves = st.moves ++ ms;
          };
    in
    go {
      kept = { };
      queue = visits;
      exits = [ ];
      moves = [ ];
    };

  # ── an instance ──
  # A body's places are those of the list it fired.
  bodyOf =
    v:
    planOf v.aspect v.id v.entry (
      if builtins.any (s: s.kind == "content") (v.sites or [ ]) then
        core.partSites v.aspect v.entry
      else
        v.sites or [ ]
    );
  # Whether neither the instance nor a static include of it cuts: the one question an instance is asked
  # before a cut is met. What an include leads to is one fact per declaration (`plainTarget`); inline
  # content can cut for itself, so its elements are asked too.
  plainTarget = builtins.mapAttrs (a: v: isGuardLeaf v || cutless.${a}) core.walkNodeData;
  # The plan walks every inline value, so it is made once for the instance and read by each content site.
  # Only an instance with inline content binds it.
  clear =
    entry: sites:
    builtins.all (k: (entry.${k} or [ ]) == [ ]) core.cutKeys
    && (
      if builtins.any (s: s.kind == "content") sites then
        let
          plan = bodyPlan entry sites;
        in
        builtins.all (
          s:
          if s.kind == "local" then
            plainTarget.${s.target} or (isGuardLeaf (valueAt s.target) || cutlessAt s.target)
          else
            s.kind != "content" || plan.cuts == { }
        ) sites
        && builtins.all (
          e: plainTarget.${e.target} or (isGuardLeaf (valueAt e.target) || cutlessAt e.target)
        ) plan.entries
      else
        builtins.all (
          s:
          s.kind != "local"
          || plainTarget.${s.target} or (isGuardLeaf (valueAt s.target) || cutlessAt s.target)
        ) sites
    );
  bodyPlan =
    entry: sites:
    planOf "" "" entry (
      if builtins.any (s: s.kind == "content") sites then core.partSites "" entry else sites
    );
  # The aspects no two scopes can share an instance of: one that reads a coordinate which every scope binds
  # to an entity of its own. A tuple of a scope's walk carries that entity, so an instance of the aspect is
  # that scope's alone. Decided where the aspect is minted: an unreached one is not opened.
  isOwn =
    let
      first = sc.${builtins.head nodeNames}.sources;
      apart = builtins.filter (
        k:
        let
          srcs = map (n: sc.${n}.sources.${k} or null) nodeNames;
        in
        builtins.all (src: src != null && byIdentity ? ${src}) srcs
        && builtins.length (builtins.attrNames (set srcs)) == builtins.length nodeNames
      ) (if nodeNames == [ ] then [ ] else builtins.attrNames first);
    in
    builtins.mapAttrs (_: reads: builtins.any (k: builtins.elem k apart) reads) readsOf;

  # Whether an instance reached at a scope with this state has to be walked by visits.
  isLoud = state: v: state != null && state.now.${v.id} != [ { } ] || !(v.clear or true);
  # The instance under each set it is visited with: the parametric aspects its own places ask for, those its
  # static includes lead to, and what happened at each place. A placed guard is not minted on a vertex's
  # account (lib/instance.nix `vertexAt`).
  holder =
    {
      state,
      v,
      mint,
      requestOf,
    }:
    let
      plan = bodyOf v;
      sets = if state == null then [ { } ] else state.now.${v.id};
      before = if state == null then { } else state.asked.${v.id} or { };
      ms = concat (c: moves v.id c plan.entries) sets;
      on = builtins.filter (m: !m.stopped) ms;
      direct = builtins.filter (m: mintable (valueAt m.target)) on;
      below = map (
        m:
        staticWalk [
          {
            key = m.target;
            inherit (m) cuts;
          }
        ]
      ) (builtins.filter (m: !(isGuardLeaf (valueAt m.target))) on);
      exits = builtins.filter (e: !(e.x ? guard)) (concat (w: w.exits) below);
      asked = {
        direct = unique ((before.direct or [ ]) ++ map (m: m.target) direct);
        exits = unique ((before.exits or [ ]) ++ map (m: m.target) exits);
      };
      mints = prelude.genAttrs asked.direct mint;
    in
    {
      name = v.id;
      direct = concat (r: mints.${r}) asked.direct;
      exits = map requestOf asked.exits;
      inherit asked;
      under = {
        moves = ms ++ concat (w: w.moves) below;
        tried =
          map (m: {
            holder = v.id;
            inherit (m) cuts;
            x.key = m.target;
          }) direct
          ++ map (m: {
            holder = null;
            inherit (m) cuts x;
          }) exits;
        # what each include brings, once the pass's requests are minted
        arrivals =
          handled:
          concat (m: under m.cuts mints.${m.target}) direct
          ++ concat (m: under m.cuts handled.${(requestOf m.target).name}.mints) exits;
      };
    };
  under =
    c:
    map (m: {
      inherit m;
      cuts = c;
    });

  # ── a scope's members ──
  # `null` where the scope cuts nothing and nothing static below its members does.
  rootsOf = builtins.mapAttrs (
    n: s:
    let
      c = rootCutsOf n;
      ms = moves "" c (
        map (target: {
          place = "";
          inherit target;
          cuts = { };
          x.key = target;
        }) s.members
      );
      on = builtins.partition (m: isParam m.x) (builtins.filter (m: !m.stopped) ms);
      below = staticWalk (
        map (m: {
          key = m.target;
          inherit (m) cuts;
        }) on.wrong
      );
    in
    if c == { } && builtins.all (m: cutlessAt m.target) on.wrong then
      null
    else
      {
        exits = on.right ++ below.exits;
        moves = ms ++ below.moves;
      }
  ) sc;
  # The parametric aspects a scope asks for under its cuts, each once.
  membersUnder =
    roots:
    map (x: if x ? guard then x else x.key) (
      builtins.genericClosure {
        startSet = map (e: e.x) roots.exits;
        operator = _: [ ];
      }
    );

  # ── arrivals ──
  # `[ { m; cuts; } ]`: every one that no kept visit covers is walked in the next pass, and every one with
  # parts is read for them at the tuple it came with, whichever visit of the id is kept.
  visit = _: q: { inherit (q) cuts; };
  admitted =
    state: seen: arrivals:
    let
      a = admit visit state.kept (
        map (q: {
          key = q.m.id;
          inherit (q) cuts;
        }) arrivals
      );
    in
    {
      ids = builtins.attrNames a.now;
      inherit arrivals;
      state = state // {
        inherit (a) kept now;
        holding = builtins.filter (q: (seen.${q.m.id} or q.m).parts != [ ]) arrivals;
      };
    };
  begin =
    roots: seen: arrivals:
    (admitted {
      kept = { };
      held = { };
      asked = { };
      inherit (roots) moves;
      tried = map (e: {
        holder = null;
        inherit (e) x cuts;
      }) roots.exits;
    } seen arrivals).state;
  # The state of a scope in the pass that meets its first cut: all it reached, it reached with nothing cut.
  met = reached: inner: holding: {
    kept = builtins.mapAttrs (_: _: [ { cuts = { }; } ]) reached;
    held = builtins.listToAttrs (
      map (h: {
        name = h.key;
        value = [ { cuts = { }; } ];
      }) inner
    );
    asked = { };
    moves = [ ];
    tried = [ ];
    holding = under { } holding;
  };
  partKey =
    m:
    builtins.toJSON [
      m.id
      m.fired.t.sources
    ];
  # `cutAt` is the holder's body's, made once for all its parts: it walks every inline value.
  cutsAtPart = cutAt: part: cutAt.${builtins.head (builtins.match "(.*)/includes/[0-9]+" part)};
  # The parts of the holders that arrived, led on from under every set the holder is kept with at that tuple,
  # in this pass or a later one. `inner`: what was read of them, once per holder and tuple.
  partsUnder =
    state: seen: inner:
    let
      a = admit visit state.held (
        map (q: {
          key = partKey q.m;
          inherit (q) cuts;
        }) state.holding
      );
      read = builtins.listToAttrs (
        map (h: {
          name = h.key;
          value = h;
        }) inner
      );
      # one per holder, however many sets it is kept with
      cutAtOf = builtins.listToAttrs (
        map (h: {
          name = h.holder;
          value = (bodyOf seen.${h.holder}).cutAt;
        }) inner
      );
    in
    {
      held = a.kept;
      arrivals = concat (
        q:
        let
          h = read.${q.key};
          cutAt = cutAtOf.${h.holder};
        in
        concat (p: under (join q.cuts (cutsAtPart cutAt p.id)) p.mints) h.parts
      ) a.fresh;
    };
  arrive =
    {
      state,
      reached,
      inner,
      new,
      holding,
      holders,
      handled,
      seen,
    }:
    let
      now = if state != null then state else met reached inner holding;
      parts = partsUnder now seen (inner ++ new);
      loud = builtins.filter (h: h ? under) holders;
    in
    admitted
      (
        now
        // {
          inherit (parts) held;
          asked =
            now.asked
            // builtins.listToAttrs (
              map (h: {
                inherit (h) name;
                value = h.asked;
              }) loud
            );
          moves = now.moves ++ concat (h: h.under.moves) loud;
          tried = now.tried ++ concat (h: h.under.tried) loud;
        }
      )
      seen
      (
        concat (
          h:
          if h ? under then
            h.under.arrivals handled
          else
            under { } (h.direct ++ concat (r: handled.${r.name}.mints) h.exits)
        ) holders
        ++ parts.arrivals
      );
  # The parts minted last take the sets of the ways that owe them.
  late =
    state: seen: made:
    let
      # one per holder, however many of its parts are owed
      cutAtOf = builtins.listToAttrs (
        map (x: {
          name = x.holder;
          value = (bodyOf seen.${x.holder}).cutAt;
        }) made
      );
    in
    admitted state seen (
      concat (
        x:
        concat (
          k: under (join k.cuts (cutsAtPart cutAtOf.${x.holder} x.way.part)) [ x.m ]
        ) state.held.${x.way.key}
      ) made
    );
  # What the walk admitted: a list where the scope has met no cut.
  idsOf = f: if builtins.isList f then f else f.ids;
  stateOf = f: if builtins.isList f then null else f.state;

  # Several definitions of one aspect that are functions of different things stand in an instance each, so
  # no position holds both lists: a cut written there under another priority than its sibling's would be
  # dropped, or would count, with nobody to say which.
  agreed =
    a: ms:
    let
      apart = builtins.filter (
        k:
        let
          ps = builtins.filter (p: p != null) (map (m: if m ? ranks then m.ranks k else null) ms);
        in
        ps != [ ] && builtins.any (p: p != builtins.head ps) ps
      ) core.cutKeys;
    in
    if core.cutKeys == [ ] || ms == [ ] || builtins.tail ms == [ ] || apart == [ ] then
      ms
    else
      throw "${rdoor}: aspect `${a}` writes `${builtins.head apart}` under different priorities in definitions that are functions of different things. Each of them is applied on its own, so no place holds both lists to rank them; write the lists under one priority, or in one definition.";

  # ── what is published ──
  # Per place, the targets that every visit of it stopped. `free`: the elements visited with nothing cut.
  stoppedIn =
    free: moves:
    let
      keyOf =
        m:
        builtins.toJSON [
          m.place
          m.target
        ];
      asked = set (map keyOf (builtins.filter (m: !m.stopped) moves));
    in
    builtins.mapAttrs (_: ms: unique (map (m: m.target) ms)) (
      builtins.groupBy (m: m.place) (
        builtins.filter (m: m.stopped && !(asked ? ${keyOf m}) && !(free ? ${m.at})) moves
      )
    );
  # `walk`: the finished walk of one scope; `row`: what the relation says of it.
  cutOf =
    n: walk: row:
    let
      state = walk.cuts.${n};
      # visited with nothing cut, and nothing cut below: asked for everything there
      isQuiet =
        id:
        (walk.seen.${id}.clear or true)
        && (state == null || builtins.any (k: k.cuts == { }) (state.kept.${id} or [ ]));
      quiet = builtins.filter isQuiet (builtins.attrNames walk.reached.${n});
      # the static members of a scope that neither cuts nor lists what does
      plainMembers =
        if rootsOf.${n} != null then
          [ ]
        else
          builtins.filter (m: !(isGuardLeaf (valueAt m))) sc.${n}.members;
      staticsOf =
        id: builtins.filter (r: !(isGuardLeaf (valueAt r))) (targetsIn (walk.seen.${id}.sites or [ ]));
      free =
        set quiet
        // set (
          map (x: x.key) (
            builtins.genericClosure {
              startSet = map (key: { inherit key; }) (unique (plainMembers ++ concat staticsOf quiet));
              operator = x: if isParam x then [ ] else placedRequests.${x.key};
            }
          )
        );
      targetsIn = concat (
        s:
        if s.kind == "local" then
          if s.part or false then [ ] else [ s.target ]
        else if s.kind == "content" then
          targetsIn s.sites
        else
          [ ]
      );
      # The same behind what nothing decided, as if every function there ran: a guard leads on to what its
      # declaration names, with the cuts in force at it and never its own, since those come only with it.
      isOpen =
        t:
        if t.holder == null then
          !(row.reaches ? ${t.x.key}) && !(builtins.elem t.x.key row.declined.reaches)
        else
          !(row.nestedAt.${t.holder} ? ${t.x.key})
          && !(builtins.elem t.x.key row.declined.nestedAt.${t.holder});
      tried =
        (if state == null then [ ] else state.tried)
        ++ (
          if rootsOf.${n} != null then
            [ ]
          else
            map (x: {
              holder = null;
              x = if x ? guard then x else { key = x; };
              cuts = { };
            }) (paramsFrom true sc.${n}.members)
        )
        ++ concat (
          id:
          let
            v = walk.seen.${id};
            plain = holder: key: {
              inherit holder;
              x = { inherit key; };
              cuts = { };
            };
          in
          map (plain id) v.walked ++ map (plain null) v.statics
        ) quiet;
      entriesOf =
        x:
        if isParam x then
          map
            (target: {
              place = x.key;
              inherit target;
              x.key = target;
              cuts = { };
            })
            (
              targetsIn (if x ? guard then core.sitesOfEntry x.key x.guard else core.walkSitesOf.${x.key} or [ ])
            )
        else
          (planAt x.key).entries;
      go =
        st:
        if st.queue == [ ] then
          st.moves
        else
          let
            xs = builtins.listToAttrs (
              map (q: {
                name = q.x.key;
                value = q.x;
              }) st.queue
            );
            a = admit visit st.kept (
              map (q: {
                inherit (q.x) key;
                inherit (q) cuts;
              }) st.queue
            );
            ms = concat (q: moves "" q.cuts (entriesOf xs.${q.key})) a.fresh;
          in
          go {
            inherit (a) kept;
            queue = builtins.filter (m: !m.stopped) ms;
            moves = st.moves ++ ms;
          };
    in
    {
      decided = if state == null then { } else stoppedIn free state.moves;
      pending = stoppedIn { } (go {
        kept = { };
        queue = builtins.filter isOpen tried;
        moves = [ ];
      });
    };
  # ── every scope ──
  # Each scope is walked alone, so what was cut there is read without the others; the walk of all of them is
  # their states side by side.
  walks = prelude.genAttrs nodeNames walkOf;
  sideBySide = {
    seen = builtins.listToAttrs (
      concat (
        n:
        map (name: {
          inherit name;
          value = walks.${n}.seen.${name};
        }) (builtins.attrNames walks.${n}.seen)
      ) nodeNames
    );
    inner = builtins.listToAttrs (
      concat (n: prelude.mapAttrsToList (name: value: { inherit name value; }) walks.${n}.inner) nodeNames
    );
  }
  // prelude.genAttrs [ "edges" "handled" "kids" ] (f: builtins.mapAttrs (n: w: w.${f}.${n}) walks);
in
{
  inherit
    agreed
    arrive
    begin
    clear
    holder
    idsOf
    isOwn
    isLoud
    late
    membersUnder
    rootsOf
    sideBySide
    stateOf
    walks
    ;
  published = builtins.mapAttrs (n: walk: cutOf n walk byNode.${n}) walks;
}
