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
# A scope can cut at a PLACE inside an aspect as well (`cuts.<scope>.<place>`). That is one more list at that
# place, for this scope alone: every reader here takes an element's places from one plan, and `planOn` and
# `planIn` are that plan with the scope's lists joined in.
#
# The test reads data the visit carries, never an answer of the walk, so the visits have one least
# solution, finite and the same in every list order. A mint is one per id and tuple, as without cuts:
# the visits decide which edges there are, never how often a function is applied.
#
# WHERE VISITS BEGIN. A scope has a state here (`cuts.<node>` of the walk) from the pass that meets its first
# cut, and `null` until then: up to there every element was reached with nothing cut, and the walk is the
# plain one. An instance is asked one question, whether it or its static includes cut (`clear`).
#
# WHOSE A WAY IS. Below an instance that received a coordinate the scope does not hold from the same source, a
# function written in a static aspect's list is for nobody the scope can name. The set of a visit says so by one
# more name in it, `""`, which is no aspect's id: it stops nothing, and like a cut it stays on the whole way
# below. A visit without it asks for such a function at the scope; one with it hands the function on, and
# `coveredIn` asks at the end whether the scope's own way brought all that this one would.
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
  isOwnAt,
  leads,
  occurrence,
}:
let
  inherit (occurrence) idIn listed;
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
  # the mark of a way that is not the scope's own
  foreign."" = null;

  # ── what a scope cuts, by place ──
  strayScopes = builtins.filter (k: !(sc ? ${k})) (builtins.attrNames cuts);
  # What the scope `n` cuts at one place: `""` is the scope itself, and a list is that place alone.
  cutsAt =
    n: place:
    let
      said = cuts.${n} or [ ];
      door = "${rdoor} (`cuts.${n}`${if builtins.isAttrs said then ", at '${place}'" else ""})";
      list = if builtins.isAttrs said then said.${place} or [ ] else said;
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
  isInstanceId = id: builtins.match "aspect-instance:[0-9a-f]{64}" id != null;
  # The element a place stands in. Names are all that is read here and in `placeRefusal`, so the check of a
  # scope's map opens nothing. The levels are taken off in one step; one by one only where that names no
  # element, since under an origin `<origin>/includes/0` can be an aspect.
  ownerOf =
    place:
    let
      first = builtins.head (builtins.split "/includes/[0-9]+" place);
      below = builtins.substring (builtins.stringLength first) (-1) place;
    in
    if
      core.walkNodeData ? ${place} || below == "" || builtins.match "(/includes/[0-9]+)*" below == null
    then
      place
    else if core.walkNodeData ? ${first} || isInstanceId first then
      first
    else
      ownerOf (around place);
  # THE SPELLINGS OF A PLACE, a closed list: `""`, a declaration that is no function and no guard, and an instance id, the
  # last two with `/includes/<i>` for each level of inline content below them.
  placeRefusal =
    n:
    { place, owner }:
    let
      aspect = core.walkNodeData.${owner} or null;
      # the node id of inline content is `<aspect>/includes/[…]`, one string `"includes"` in it for each level
      inline = builtins.match "(.*)/includes/(\\[.*)" owner;
    in
    if isInstanceId owner || aspect != null && !(mintable aspect) then
      null
    else if aspect != null then
      "'${place}' is the declaration of a function or a guard. A cut stands at its instances, each by its own id (`byNode.${n}.instantiates`)"
    else if inline != null then
      "'${place}' is the node id of inline content. Write its place by position: `${builtins.head inline}${
        builtins.concatStringsSep "" (
          map (_: "/includes/<i>") (
            builtins.filter builtins.isList (builtins.split "\"includes\"" (builtins.elemAt inline 1))
          )
        )
      }`, `<i>` counted from 0 in the merged list"
    else
      "'${place}' is no place of this tree. A place is `\"\"` for the scope itself, an aspect's id or an instance's id, with `/includes/<i>` for each level of inline content below it";
  # The places a scope names, by the element they stand in.
  placesOf = builtins.mapAttrs (
    n: _:
    if !(cuts ? ${n} && builtins.isAttrs cuts.${n}) then
      { }
    else
      let
        places = map (place: {
          inherit place;
          owner = ownerOf place;
        }) (builtins.attrNames (removeAttrs cuts.${n} [ "" ]));
        wrong = builtins.filter (x: x != null) (map (placeRefusal n) places);
      in
      if wrong != [ ] then
        throw "${rdoor} (`cuts.${n}`): ${builtins.head wrong}."
      else
        builtins.groupBy (x: x.owner) places
  ) sc;
  hasPlaces = n: placesOf.${n} != { };
  # THE PLAN OF AN ELEMENT AS THE SCOPE `n` HAS IT, joined once and read by every visit: each place takes what
  # the scope cuts at the places around it and adds its own. A list is opened with the element it stands in.
  planIn =
    n: owner: plan:
    if !(placesOf.${n} ? ${owner}) then
      plan
    else
      let
        named = set (map (x: x.place) placesOf.${n}.${owner});
        unknown = builtins.filter (p: !(plan.cutAt ? ${p})) (builtins.attrNames named);
        by = builtins.mapAttrs (
          place: _:
          join (if place == owner then { } else by.${around place}) (
            if named ? ${place} then cutsAt n place else { }
          )
        ) plan.cutAt;
        cutAt = builtins.mapAttrs (place: join by.${place}) plan.cutAt;
      in
      if unknown != [ ] then
        throw "${rdoor} (`cuts.${n}`): '${builtins.head unknown}' is no place of '${owner}': no inline content stands there."
      else
        {
          inherit cutAt;
          cuts = unionOf (builtins.attrValues cutAt);
          entries = map (e: e // { cuts = cutAt.${e.place}; }) plan.entries;
        };
  around = place: builtins.head (builtins.match "(.*)/includes/[0-9]+" place);
  # one union over all the places: joining them one by one copies the set once for each place that cuts
  unionOf = builtins.zipAttrsWith (_: _: null);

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
      cuts = unionOf (builtins.catAttrs "value" places);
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
  # as a scope has it: only the declarations it names stand in the table
  joinedPlan = builtins.mapAttrs (
    n: places:
    builtins.mapAttrs (a: _: planIn n a staticPlan.${a}) (builtins.intersectAttrs staticPlan places)
  ) placesOf;
  planOn =
    n:
    let
      joined = joinedPlan.${n};
    in
    id: joined.${id} or (staticPlan.${id} or (missingTarget id));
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
  # `planAt` in what follows is `planOn` of the scope that walks, taken once for a walk.
  # The targets tested below the static `id` when it is visited with `c`, or null where that cannot be
  # seen: at a guard or a function, whose content is not there yet, decided or not. It gives up as well at
  # a target that a cut found on the way names, so it opens nothing that the visit does not.
  testedBelow =
    planAt: id: c:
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
  staticVisit =
    planAt:
    let
      below = testedBelow planAt;
    in
    id: q: {
      inherit (q) cuts;
      tested = below id q.cuts;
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
  # `has`: `null`, or the only targets the walk goes on to.
  staticWalk =
    n: has: visits:
    let
      planAt = planOn n;
      record = staticVisit planAt;
      go =
        st:
        if st.queue == [ ] then
          st
        else
          let
            a = admit record st.kept st.queue;
            ms = concat (q: moves q.key q.cuts (planAt q.key).entries) a.fresh;
            on = builtins.partition (m: isParam m.x) (builtins.filter (m: !m.stopped) ms);
          in
          go {
            inherit (a) kept;
            queue = map (m: {
              key = m.target;
              inherit (m) cuts;
            }) (if has == null then on.wrong else builtins.filter (m: has ? ${m.target}) on.wrong);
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

  # Whether an instance reached at a scope with this state has to be walked by visits: something is cut there or
  # below, or it leads to a function in a static list, which the way decides. In a scope that cuts at
  # places all are, and none is asked for `clear`, which walks what it holds.
  isLoud =
    n: state: v:
    state != null && !(builtins.all bare state.now.${v.at or v.id})
    || placesOf.${n} != { }
    || !(v.clear or true)
    || state != null && leads v;
  bare = c: c == { } || c == foreign;
  # What a holder leads to under each of `sets`: the parametric aspects its own places ask for, and what the walk
  # of its static includes comes to.
  ledTo =
    n: has: at: entries: sets:
    let
      ms = concat (c: moves at c entries) sets;
      on = builtins.partition (m: mintable (valueAt m.target)) (builtins.filter (m: !m.stopped) ms);
      below = map (
        m:
        staticWalk n has [
          {
            key = m.target;
            inherit (m) cuts;
          }
        ]
      ) (if has == null then on.wrong else builtins.filter (m: has ? ${m.target}) on.wrong);
    in
    {
      inherit ms on below;
      exits = builtins.partition (e: e.x ? guard) (concat (w: w.exits) below);
    };
  # The instance under each set it is visited with: the parametric aspects its own places ask for, those its
  # static includes lead to, and what happened at each place. A placed guard is asked for at the scope, by a way
  # that is the scope's own, and is no include of the holder (lib/instance.nix `vertexAt`).
  holder =
    n:
    {
      state,
      v,
      mint,
      requestOf,
      atScope,
    }:
    let
      key = v.at or v.id;
      plan = before.plan or (planIn n v.id (bodyOf v));
      # Where nothing was cut it asked for all, and that is read off the instance (`isLoud`).
      before =
        state.asked.${key} or (
          # the ways first, as in `quietIn`
          if placesOf.${n} == { } && builtins.any (k: bare k.cuts) state.kept.${key} && v.clear or true then
            {
              direct = v.walked;
              exits = v.statics;
            }
          else
            { }
        );
      led = ledTo n null v.id plan.entries state.now.${key};
      direct = led.on.right;
      exits = led.exits.wrong;
      # the functions in static lists, on a foreign way and on one of the scope's own
      placed =
        if led.exits.right == [ ] then null else builtins.partition (e: e.cuts ? "") led.exits.right;
      asked = {
        # made once for the scope and the instance, whichever pass reads it again
        inherit plan;
        direct = unique ((before.direct or [ ]) ++ map (m: m.target) direct);
        exits = unique ((before.exits or [ ]) ++ map (m: m.target) exits);
      };
      mints = prelude.genAttrs asked.direct mint;
    in
    {
      name = key;
      direct = concat (r: mints.${r}) asked.direct;
      exits = map requestOf asked.exits;
      ${if placed == null then null else "placed"} = map (e: atScope e.x) placed.wrong;
      inherit asked;
      under = {
        moves = led.ms ++ concat (w: w.moves) led.below;
        ${if placed == null then null else "foreign"} = placed.right;
        tried =
          map (m: {
            holder = v.id;
            inherit (m) cuts;
            x.key = m.target;
          }) direct
          ++ map (m: {
            holder = null;
            inherit (m) cuts x;
          }) (if placed == null then exits else exits ++ placed.wrong);
        # what each include brings, once the pass's requests are minted
        arrivals =
          handled:
          concat (m: under m.cuts mints.${m.target}) direct
          ++ concat (m: under m.cuts handled.${(requestOf m.target).name}.mints) exits
          ++ (
            if placed == null then
              [ ]
            else
              concat (m: under m.cuts handled.${(atScope m.x).name}.mints) placed.wrong
          );
      };
    };
  # `also`: what the other parts of the same occurrence cut
  under =
    c:
    map (m: {
      inherit m;
      cuts = if m ? also then join c m.also else c;
    });

  # ── a scope's members ──
  # `null` where the scope cuts nothing and nothing static below its members does. Every walk of a scope begins
  # here, so a wrong place is refused before a list is opened.
  rootsOf = builtins.mapAttrs (
    n: s:
    let
      c = cutsAt n "";
      ms = moves "" c (
        map (target: {
          place = "";
          inherit target;
          cuts = { };
          x.key = target;
        }) s.members
      );
      on = builtins.partition (m: isParam m.x) (builtins.filter (m: !m.stopped) ms);
      below = staticWalk n null (
        map (m: {
          key = m.target;
          inherit (m) cuts;
        }) on.wrong
      );
    in
    if !(hasPlaces n) && c == { } && builtins.all (m: cutlessAt m.target) on.wrong then
      null
    else
      {
        exits = on.right ++ below.exits;
        moves = map (m: m // { by = ""; }) (ms ++ below.moves);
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
  # What is itself for one the scope does not hold is marked here, and all below it is by its set.
  setKey =
    key: cuts:
    builtins.toJSON [
      key
      (builtins.attrNames cuts)
    ];
  # The key of an arrival: as before any cut, and beyond that by what was found for its instance under its set.
  arrivalKey =
    state: alike: seen: q:
    let
      key = state.keyOf seen q.m;
      same = alike.${setKey q.m.id q.cuts} or "";
    in
    if alike == { } || !(q.m ? at) || key != q.m.at || same == "" then key else setKey q.m.id q.cuts;
  admitted =
    n: state: seen: bring: came:
    let
      isOwn = m: !(m ? carry) && isOwnAt n m;
      arrivals = map (q: if q.cuts ? "" || isOwn q.m then q else q // { cuts = q.cuts // foreign; }) (
        builtins.filter (q: !(q.m ? barred)) came
      );
      # The look-ahead over visits: an instance and a set, on through what is not stopped.
      known =
        if bring == null then
          state
        else
          occurrence.lookAhead {
            inherit seen;
            known = state;
            keyOf = q: setKey q.m.id q.cuts;
            onward =
              q: v:
              let
                led = ledTo n null v.id (planIn n v.id (bodyOf v)).entries [ q.cuts ];
                to = led.on.right ++ led.exits.wrong;
              in
              {
                ends = led.exits.right != [ ] || builtins.any (e: occurrence.mattersAt n e.target) to;
                next = concat (e: under e.cuts (listed (bring q.m e.target))) to;
              };
          } (builtins.filter (q: q.m ? at && state.keyOf seen q.m == q.m.at) arrivals);
      keyed = map (q: q // { key = arrivalKey state known.alike seen q; }) arrivals;
      a = admit visit state.kept (
        map (q: {
          inherit (q) key cuts;
        }) keyed
      );
    in
    {
      ids = builtins.attrNames a.now;
      inherit arrivals;
      keyed = map (q: {
        name = q.key;
        value = {
          inherit (q.m) id carry;
          from = q.m.at;
          ${if q.key != q.m.at && q.key != q.m.id then "shared" else null} = true;
        };
      }) (builtins.filter (q: q.m ? at) keyed);
      state = known // {
        inherit (a) kept now;
        holding = builtins.filter (q: (seen.${q.m.id} or q.m).parts != [ ]) arrivals;
      };
    };
  begin =
    n: roots: seen: arrivals:
    (admitted n (
      occurrence.noOccurrence
      // {
        kept = { };
        held = { };
        asked = { };
        foreign = [ ];
        keyOf = occurrence.occurrenceIn { };
        inherit (roots) moves;
        tried = map (e: {
          holder = null;
          inherit (e) x cuts;
        }) roots.exits;
      }
    ) seen null arrivals).state;
  # The state of a scope in the pass that meets its first cut: all it reached, it reached with nothing cut.
  # `own`: what it reached on ways of its own.
  met =
    {
      reached,
      inner,
      holding,
      own,
      seen,
      vertex,
      keyOf,
      known,
    }:
    let
      reachedWith = id: if own ? ${id} then { } else foreign;
      visited = id: [ { cuts = reachedWith id; } ];
    in
    known
    // {
      kept = builtins.mapAttrs (id: _: visited id) reached;
      now = builtins.mapAttrs (id: _: [ (reachedWith id) ]) reached;
      held = builtins.listToAttrs (
        map (h: {
          name = h.key;
          value = visited h.by;
        }) inner
      );
      asked = { };
      inherit keyOf;
      moves = [ ];
      tried = [ ];
      foreign = [ ];
      holding = map (m: {
        inherit m;
        cuts = reachedWith (keyOf seen m);
      }) holding;
      # Walked before by a walk that asks for no function in a static list: these are visited once more. One that
      # cuts is not among them: it is walked by visits in this pass, and what it cuts is not opened.
      again = builtins.filter (id: (vertex id).clear or true && leads (vertex id)) (
        builtins.attrNames reached
      );
    };
  partKey =
    m:
    builtins.toJSON [
      m.id
      m.fired.t.sources
      (m.carry or { })
    ];
  # `cutAt` is the holder's body's, made once for all its parts: it walks every inline value.
  cutsAtPart = cutAt: part: cutAt.${around part};
  # The places of a holder: of the plan it was walked with, or of its body's where no visit had to read it. A
  # scope that cuts at places reads every plan.
  cutAtFor =
    n: asked: seen: id:
    (asked.${id}.plan or (planIn n id (bodyOf seen.${id}))).cutAt;
  # The parts of the holders that arrived, led on from under every set the holder is kept with at that tuple,
  # in this pass or a later one. `inner`: what was read of them, once per holder and tuple.
  partsUnder =
    n: state: asked: seen: inner:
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
          value = cutAtFor n asked seen h.holder;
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
    n:
    {
      state,
      inner,
      holders,
      handled,
      seen,
      vertex,
      bring,
    }:
    let
      parts = partsUnder n state asked seen inner;
      loud = builtins.filter (h: h ? under) holders;
      again = removeAttrs (set state.again or [ ]) (map (h: h.name) loud);
      asked =
        state.asked
        // builtins.listToAttrs (
          map (h: {
            inherit (h) name;
            value = h.asked;
          }) loud
        );
    in
    admitted n
      (
        state
        // {
          inherit (parts) held;
          inherit asked;
          kept = removeAttrs state.kept (builtins.attrNames again);
          again = [ ];
          moves = state.moves ++ concat (h: map (m: m // { by = h.name; }) h.under.moves) loud;
          tried = state.tried ++ concat (h: h.under.tried) loud;
          foreign = state.foreign ++ concat (h: h.under.foreign or [ ]) loud;
        }
      )
      seen
      bring
      (
        concat (
          h:
          if h ? under then
            h.under.arrivals handled
          else
            # nothing was cut, on a way of the scope's own if there is one
            under (if builtins.any (k: k.cuts == { }) state.kept.${h.name} then { } else foreign) (
              h.direct ++ concat (r: handled.${r.name}.mints) h.exits
            )
        ) holders
        ++ parts.arrivals
        ++ concat (id: under (builtins.head state.kept.${id}).cuts [ (vertex id) ]) (
          builtins.attrNames again
        )
      );
  # The parts minted last take the sets of the ways that owe them.
  late =
    n: state: seen: made:
    let
      # one per holder, however many of its parts are owed
      cutAtOf = builtins.listToAttrs (
        map (x: {
          name = x.holder;
          value = cutAtFor n state.asked seen x.holder;
        }) made
      );
    in
    admitted n state seen null (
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
  # Per occurrence and place, the targets that some way of it followed there; `null` where a way met no cut, and so
  # followed them all.
  followedBy =
    n: walk:
    let
      state = walk.cuts.${n};
      quiet =
        key:
        builtins.any (k: bare k.cuts) (state.kept.${key} or [ ])
        && walk.seen.${idIn walk n key}.clear or true;
    in
    if state == null then
      { }
    else
      builtins.mapAttrs (
        key: ms:
        if key != "" && quiet key then
          null
        else
          builtins.mapAttrs (_: ms: unique (map (m: m.target) (builtins.filter (m: !m.stopped) ms))) (
            builtins.groupBy (m: m.place) ms
          )
      ) (builtins.groupBy (m: m.by) state.moves);
  # What the scope reached with nothing cut, and nothing cut below: it asked for everything there. `quiet` are the
  # instances, `free` holds the static aspects too. `targets`: the names a list of sites holds.
  quietIn =
    n: walk:
    let
      state = walk.cuts.${n};
      # visited with nothing cut, and nothing cut below: asked for everything there
      isQuiet =
        id:
        # the ways first: `clear` opens the cuts of what stands below, stopped or not
        (state == null || builtins.any (k: bare k.cuts) (state.kept.${id} or [ ]))
        && walk.seen.${idIn walk n id}.clear or true;
      quiet =
        if hasPlaces n then
          [ ]
        else
          unique (map (idIn walk n) (builtins.filter isQuiet (builtins.attrNames walk.reached.${n})));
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
    in
    {
      inherit quiet free targetsIn;
    };
  # `walk`: the finished walk of one scope; `row`: what the relation says of it.
  cutOf =
    n: walk: row:
    let
      state = walk.cuts.${n};
      inherit (quietIn n walk) quiet free targetsIn;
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
        (
          if state == null then
            [ ]
          else
            state.tried
            ++ map (e: {
              holder = null;
              inherit (e) x cuts;
            }) (builtins.filter (e: walk.uncovered.${n} ? ${e.x.key}) state.foreign)
        )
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
          (planOn n x.key).entries;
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
  # ── is every way covered ──
  # A function in a static list that a way of the scope's own decided is there with the cuts of that way. A foreign
  # way with other cuts may bring more below it, and what the scope has nowhere would be missing without a word:
  # then the function leaves what the relation lists, and the reason is kept. Asked of the finished walk, once for
  # each function and set. The question follows the set through what the scope has, so it opens no list that the
  # walk did not open. `mint` and `isOff`: what a holder's request for an aspect gives, and whether its condition
  # is false, the scope's own where the holder is `null`; `partsOf`: the inner parts of an instance for whom it was
  # reached, as the walk reads them.
  coveredIn =
    n:
    {
      mint,
      isOff,
      partsOf,
      isHere,
    }:
    st:
    let
      state = st.cuts.${n};
      edges = builtins.groupBy (m: m.aspect) st.edges.${n};
      has = set (map (m: m.target) (builtins.filter (m: !m.stopped) state.moves)) // (quietIn n st).free;
      isWalked = cuts: builtins.any (k: within k.cuts cuts);
      arrive = cuts: ms: map (m: visitOf (if m ? also then join cuts m.also else cuts) m) (listed ms);
      # One visit below the function: what it goes on to (`on`), and what the scope does not have (`gone`). A visit
      # the walk made with these cuts or fewer brought all that this one would.
      visitOf =
        cuts: m:
        let
          inherit (m) id;
          # which parts it has depends on whom it was reached for, too
          at = arrivalKey state state.alike st.seen { inherit m cuts; };
          key = if st.seen.${id}.parts == [ ] then at else partKey m;
          plan = state.asked.${id}.plan or (planIn n id (bodyOf st.seen.${id}));
          led = ledTo n has id plan.entries [ cuts ];
          # A function in a static list is asked for at the scope, any other by the holder.
          ask =
            holder: a: mints: m:
            m
            // {
              inherit mints;
              isGone = if mints == [ ] then !(isOff holder a) else !(builtins.all isHere mints);
            };
          asks =
            map (e: ask m e.target (mint m e.target) e) (led.on.right ++ led.exits.wrong)
            ++ map (e: ask null e.x (edges.${e.x.key} or (mint null e.x)) e) led.exits.right;
          parts = partsOf m;
        in
        {
          key = setKey key cuts;
        }
        // (
          if
            isWalked cuts (state.kept.${at} or [ ]) && (key == at || isWalked cuts (state.held.${key} or [ ]))
          then
            {
              on = [ ];
              gone = [ ];
            }
          else
            {
              on =
                concat (m: arrive m.cuts (builtins.filter isHere m.mints)) asks
                ++ concat (
                  p: arrive (join cuts (cutsAtPart plan.cutAt p.id)) (builtins.filter isHere p.mints)
                ) parts;
              gone =
                builtins.filter (m: m.isGone) asks
                ++ builtins.filter (m: !(m.stopped || has ? ${m.target} || isParam (m.x or { key = m.target; }))) (
                  led.ms ++ concat (w: w.moves) led.below
                )
                ++ concat (
                  p:
                  if p.isOpen || !(builtins.all isHere p.mints) then
                    [
                      {
                        target = m.aspect;
                        inside = p.id;
                      }
                    ]
                  else
                    [ ]
                ) parts;
            }
        );
      uncovered = builtins.listToAttrs (
        concat
          (
            f:
            map
              (m: {
                name = f.x.key;
                value = whyUncovered n f.x.key m;
              })
              (
                concat (q: q.gone) (
                  builtins.genericClosure {
                    startSet = arrive f.cuts edges.${f.x.key};
                    operator = q: q.on;
                  }
                )
              )
          )
          (
            builtins.genericClosure {
              startSet = map (e: e // { key = setKey e.x.key e.cuts; }) (
                builtins.filter (e: edges ? ${e.x.key}) state.foreign
              );
              operator = _: [ ];
            }
          )
      );
    in
    if state == null || state.foreign == [ ] then
      st // { uncovered.${n} = { }; }
    else
      st
      // {
        uncovered.${n} = uncovered;
        edges.${n} = builtins.filter (m: !(uncovered ? ${m.aspect})) st.edges.${n};
      };
  whyUncovered =
    n: id: m:
    "${rdoor} (node '${n}'): function-uncovered: the function at '${id}' is reached on a way of this node's own, and also below an instance that received what the node does not hold, where other aspects are cut. It is decided for the node, and ${
      if m ? inside then
        "the function at '${m.inside}', inside '${m.target}',"
      else
        "'${m.target}', included at '${m.place}',"
    } ${
      if m.mints or null == [ ] then
        "is reached on the other way alone, where nothing decides its condition"
      else
        "would be missing, since only the other way brings it"
    }. Cut '${m.target}' on both ways, or include it where the node's own way reaches it.";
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
  // prelude.genAttrs [ "edges" "handled" "kids" "uncovered" ] (
    f: builtins.mapAttrs (n: w: w.${f}.${n}) walks
  );
in
{
  inherit
    agreed
    arrive
    begin
    clear
    coveredIn
    followedBy
    holder
    idsOf
    isOwn
    isLoud
    late
    membersUnder
    met
    rootsOf
    sideBySide
    stateOf
    walks
    ;
  published = builtins.mapAttrs (n: walk: cutOf n walk byNode.${n}) walks;
}
