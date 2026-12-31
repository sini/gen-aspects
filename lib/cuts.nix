# THE WALK UNDER CUTS: `instancesFor`'s walk where something is cut (ADR-0041; lib/instance.nix takes it
# once per relation, when the declaration has a key of category `"cut"` or the caller hands `cuts`).
#
# An aspect that cuts `x` says: below me, `x` is not visited. Whether `x` is there therefore depends on
# the way to it, so the walk is over VISITS, not over elements: a visit is an element, the tuple it is
# read at, and the set of the cuts in force there.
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
# WHAT IS DROPPED. A visit is not made again beside one of the same element and the same tuple that
# reaches all it would: one whose set is contained in its own, or (a static element) one that differs in
# cuts that nothing below it tests (`testedBelow`). Neither changes an answer.
#
# WHAT IS KEPT FOR THE READERS. Every place that was visited, with each target that was stopped there and
# each that was asked for. `declined` and `undecided` read the second list, so the guard of a target that
# is stopped everywhere is never asked. A PLACE is an element's id, with `/includes/<i>` for each level of
# inline content below it; the scope itself is the place `""`.
#
# ONE SCOPE AT A TIME. No visit of one scope reads another's, so the relation of all scopes is the union
# of the walks (`all`), and a question about one scope opens that one.
{
  prelude,
  core,
  rdoor,
  cuts,
  sc,
  nodeNames,
  nodeData,
  set,
  unique,
  mintable,
  isGuardLeaf,
  missingTarget,
  placedRequests,
  paramsFrom,
  meetAt,
  innerAt,
  owedIn,
  project,
  kindOf,
  aspectIdOf,
  aspectIdIn,
  names,
  mintsAt,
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
      cuts = builtins.foldl' (acc: x: join acc x.value) { } places;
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
    record: kept: visits:
    let
      lists = builtins.mapAttrs (
        id:
        builtins.foldl' (ks: q: if builtins.any (covers q.cuts) ks then ks else ks ++ [ (record id q) ]) (
          kept.${id} or [ ]
        )
      ) (builtins.groupBy (q: q.key) visits);
    in
    {
      kept = kept // lists;
      fresh = concat (
        id:
        let
          old = builtins.length (kept.${id} or [ ]);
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
    kept: visits:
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
      inherit kept;
      queue = visits;
      exits = [ ];
      moves = [ ];
    };

  # ── one scope ──
  request =
    n: meet: x:
    let
      aspect = if x ? guard then x else x.key;
    in
    {
      name = builtins.toJSON [
        x.key
        meet.sources
      ];
      value = {
        aspect = x.key;
        inherit meet;
        mints = agreed x.key (mintsAt n meet aspect);
        ${if x ? guard then "placed" else null} = x;
      };
    };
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

  walkOf =
    n:
    let
      here = sc.${n};
      rootCuts = rootCutsOf n;
      # What an instance is read with here: its meet, its places, its nested mints. One per id.
      cellOf =
        id: v:
        let
          meet = meetAt n v;
          sites = v.sites or [ ];
          # a body's places are those of the list it fired
          plan = planOf v.aspect id v.entry (
            if builtins.any (s: s.kind == "content") sites then core.partSites v.aspect v.entry else sites
          );
          targets = unique (map (e: e.target) plan.entries);
          params = builtins.filter (r: mintable (valueAt r)) targets;
          statics = builtins.filter (r: !(isGuardLeaf (valueAt r))) targets;
        in
        {
          inherit meet plan statics;
          tuple = builtins.toJSON meet.sources;
          mints = prelude.genAttrs params (r: agreed r (mintsAt n meet r));
          isStatic = set statics;
          free = plan.cuts == { } && builtins.all cutlessAt statics;
        };
      containerOf =
        cell: part: cell.plan.cutAt.${builtins.head (builtins.match "(.*)/includes/[0-9]+" part)};

      # Arrivals `[ { m; cuts; } ]`: every one that no kept visit covers is walked below, and every one with
      # parts is read for them at the tuple it came with, whichever visit of the id is kept.
      arrive =
        st: arrivals:
        let
          fresh = removeAttrs (builtins.listToAttrs (
            map (q: {
              name = q.m.id;
              value = q.m;
            }) arrivals
          )) (builtins.attrNames st.seen);
          seen = st.seen // fresh;
          a = admit (_: q: { inherit (q) cuts; }) st.reached (
            map (q: {
              key = q.m.id;
              inherit (q) cuts;
            }) arrivals
          );
        in
        st
        // {
          inherit seen;
          cells = st.cells // builtins.mapAttrs cellOf fresh;
          reached = a.kept;
          frontier = a.fresh;
          holding = builtins.filter (q: seen.${q.m.id}.parts != [ ]) arrivals;
        };
      step =
        st:
        if st.frontier == [ ] && st.holding == [ ] then
          st
        else
          let
            visits = map (
              q:
              let
                cell = st.cells.${q.key};
                v = st.seen.${q.key};
                plain = q.cuts == { } && cell.free;
                ms = moves q.key q.cuts cell.plan.entries;
                on = builtins.filter (m: !m.stopped) ms;
              in
              {
                id = q.key;
                inherit cell plain;
                # with nothing cut, the exits every scope shares
                exits = if plain then v.statics else [ ];
                direct = concat (m: if cell.mints ? ${m.target} then [ { inherit (m) target cuts; } ] else [ ]) on;
                starts =
                  if plain then
                    [ ]
                  else
                    concat (
                      m:
                      if cell.isStatic ? ${m.target} then
                        [
                          {
                            key = m.target;
                            inherit (m) cuts;
                            inherit (cell) tuple meet;
                          }
                        ]
                      else
                        [ ]
                    ) on;
                moves = if plain then [ ] else ms;
              }
            ) st.frontier;
            starts = concat (v: v.starts) visits;
            below = builtins.mapAttrs (
              t: qs:
              staticWalk (st.statics.${t} or { }) qs
              // {
                inherit (builtins.head qs) meet;
              }
            ) (builtins.groupBy (q: q.tuple) starts);
            walked = builtins.attrValues below;
            # A placed guard is not minted on a vertex's account (lib/instance.nix `vertexAt`).
            exits =
              concat (
                v:
                map (a: {
                  r = request n v.cell.meet { key = a; };
                  cuts = { };
                }) v.exits
              ) visits
              ++ concat (
                w:
                map (e: {
                  r = request n w.meet e.x;
                  inherit (e) cuts;
                }) (builtins.filter (e: !(e.x ? guard)) w.exits)
              ) walked;
            asked = askFor st exits;
            parts = partsIn st;
            arrivals =
              asked.arrivals
              ++ concat (
                v:
                concat (
                  d:
                  map (m: {
                    inherit m;
                    inherit (d) cuts;
                  }) v.cell.mints.${d.target}
                ) v.direct
              ) visits
              ++ parts.arrivals;
          in
          step (
            arrive (
              st
              // {
                inherit (asked) handled;
                edges = st.edges ++ asked.edges;
                statics = st.statics // builtins.mapAttrs (_: w: w.kept) below;
                inherit (parts) held inner;
                visits = st.visits ++ visits;
                moves = st.moves ++ concat (v: v.moves) visits ++ concat (w: w.moves) walked;
                free = st.free ++ concat (v: if v.plain then v.cell.statics else [ ]) visits;
                roots =
                  st.roots
                  ++ map (e: {
                    inherit (e.r.value) aspect;
                    x = e.r.value.placed or { key = e.r.value.aspect; };
                    inherit (e) cuts;
                  }) exits;
              }
            ) arrivals
          );
      # Requests at the scope: each is minted once, and brings its instances once for every set it is made with.
      askFor =
        st: exits:
        let
          pending = builtins.listToAttrs (
            builtins.filter (r: !(st.handled ? ${r.name})) (map (e: e.r) exits)
          );
          handled = st.handled // pending;
        in
        {
          inherit handled;
          edges = concat (r: r.mints) (builtins.attrValues pending);
          arrivals = concat (
            e:
            map (m: {
              inherit m;
              inherit (e) cuts;
            }) handled.${e.r.name}.mints
          ) exits;
        };
      # The parts of the holders that arrived: read once per holder and tuple, and led on from under every
      # set the holder is kept with there, at once or on a later pass.
      partsIn =
        st:
        let
          keyOf =
            m:
            builtins.toJSON [
              m.id
              m.fired.t.sources
            ];
          byKey = builtins.groupBy (q: keyOf q.m) st.holding;
          held = builtins.mapAttrs (
            key: qs:
            let
              was = st.held.${key} or null;
              m = (builtins.head qs).m;
              holder = st.seen.${m.id};
              cell = st.cells.${m.id};
              parts =
                if was != null then
                  was.parts
                else
                  map
                    (p: {
                      inherit p;
                      cuts = containerOf cell p.id;
                    })
                    (
                      innerAt true holder m.fired.t (
                        meetAt n {
                          inherit (holder) aspect;
                          tuple = {
                            sources = holder.formals;
                            context = builtins.intersectAttrs holder.formals holder.fired.t.context;
                          };
                        }
                      )
                    );
              a = admit (_: q: { inherit (q) cuts; }) { ${key} = if was == null then [ ] else was.kept; } (
                map (q: {
                  inherit key;
                  inherit (q) cuts;
                }) qs
              );
            in
            {
              holder = m.id;
              isNew = was == null;
              inherit parts;
              kept = a.kept.${key};
              inherit (a) fresh;
            }
          ) byKey;
          now = map (key: held.${key} // { inherit key; }) (builtins.attrNames held);
        in
        {
          held = st.held // held;
          arrivals = concat (
            h:
            concat (
              q:
              concat (
                { p, cuts }:
                map (m: {
                  inherit m;
                  cuts = join q.cuts cuts;
                }) p.mints
              ) h.parts
            ) h.fresh
          ) now;
          inner =
            st.inner
            ++ map (h: {
              inherit (h) key holder;
              made = concat (
                { p, ... }:
                map (m: {
                  key = p.id;
                  inherit (h) holder;
                  inherit m;
                }) p.mints
              ) h.parts;
              open = concat (
                { p, cuts }:
                if p.open == null then
                  [ ]
                else
                  [
                    (
                      p.open
                      // {
                        way = {
                          inherit (h) key;
                          inherit cuts;
                        };
                      }
                    )
                  ]
              ) h.parts;
            }) (builtins.filter (h: h.isNew) now);
        };

      start =
        let
          into =
            t:
            moves "" rootCuts [
              {
                place = "";
                target = t;
                cuts = { };
                x.key = t;
              }
            ];
          ms = concat into here.members;
          on = builtins.partition (m: isParam m.x) (builtins.filter (m: !m.stopped) ms);
          plain = rootCuts == { } && builtins.all (m: cutlessAt m.target) on.wrong;
          below = staticWalk { } (
            map (m: {
              key = m.target;
              inherit (m) cuts;
            }) on.wrong
          );
          exits =
            if plain then
              map (x: {
                r = request n here (if x ? guard then x else { key = x; });
                cuts = { };
              }) (paramsFrom true here.members)
            else
              map (m: {
                r = request n here m.x;
                inherit (m) cuts;
              }) (on.right ++ below.exits);
          asked = askFor { handled = { }; } exits;
        in
        arrive {
          seen = { };
          cells = { };
          reached = { };
          held = { };
          inner = [ ];
          visits = [ ];
          inherit (asked) handled edges;
          statics = if plain then { } else { ${builtins.toJSON here.sources} = below.kept; };
          moves = ms ++ (if plain then [ ] else below.moves);
          free = if plain then map (m: m.target) on.wrong else [ ];
          roots = map (e: {
            inherit (e.r.value) aspect;
            x = e.r.value.placed or { key = e.r.value.aspect; };
            inherit (e) cuts;
          }) exits;
        } asked.arrivals;

      # The parts nothing supplies, minted once no way to their holder serves them (lib/instance.nix
      # `withUnsupplied`), and led on from under every set the ways that owe them are kept with.
      withUnsupplied =
        st:
        if builtins.all (h: h.open == [ ]) st.inner then
          st
        else
          let
            owed = (owedIn { ${n} = st.inner; }).${n};
            late = concat (
              holder:
              let
                all = concat (
                  o: if o ? unsupplied then map (x: x // { inherit (o) way; }) (o.unsupplied n) else [ ]
                ) owed.${holder};
                lacks = x: builtins.length x.absent;
                fewest = x: builtins.all (y: y.loc != x.loc || lacks x <= lacks y) all;
              in
              map (x: x // { inherit holder; }) (builtins.filter fewest all)
            ) (builtins.attrNames owed);
          in
          step (
            arrive
              (
                st
                // {
                  inner =
                    map (h: h // { open = builtins.filter (o: !(o ? unsupplied)) h.open; }) st.inner
                    ++ map (x: {
                      key = "unsupplied";
                      inherit (x) holder;
                      made = [
                        {
                          key = x.m.id;
                          inherit (x) holder m;
                        }
                      ];
                      open = [ ];
                    }) late;
                }
              )
              (
                concat (
                  x:
                  map (k: {
                    inherit (x) m;
                    cuts = join k.cuts x.way.cuts;
                  }) st.held.${x.way.key}.kept
                ) late
              )
          );
      st = withUnsupplied (step start);

      # ── the relation's records for this scope ──
      # Per instance, over all its visits: the parametric targets its own places asked for, and those its
      # static includes led to, each at the instance's meet.
      byId = builtins.groupBy (v: v.id) st.visits;
      startKey =
        q:
        builtins.toJSON [
          q.key
          q.tuple
          (builtins.attrNames q.cuts)
        ];
      exitsFrom = builtins.listToAttrs (
        map (q: {
          name = startKey q;
          value = map (e: e.target) (
            builtins.filter (e: !(e.x ? guard)) (staticWalk { } [ { inherit (q) key cuts; } ]).exits
          );
        }) (concat (v: v.starts) st.visits)
      );
      askedBy = builtins.mapAttrs (
        _: vs:
        let
          direct = set (concat (v: map (d: d.target) v.direct) vs);
          cell = (builtins.head vs).cell;
        in
        {
          direct = builtins.filter (r: direct ? ${r}) (builtins.attrNames cell.mints);
          exits = unique (concat (v: v.exits ++ concat (q: exitsFrom.${startKey q}) v.starts) vs);
          inherit cell;
        }
      ) byId;
      seen = builtins.mapAttrs (
        id: m:
        m
        // {
          walked = unique (askedBy.${id}.direct ++ askedBy.${id}.exits);
          statics = [ ];
        }
      ) st.seen;
      final = {
        inherit seen;
        handled.${n} = st.handled;
        edges.${n} = st.edges;
        inner = if st.inner == [ ] then { } else { ${n} = st.inner; };
        kids.${n} = builtins.mapAttrs (_: a: {
          inherit (a.cell) meet;
          children =
            concat (r: a.cell.mints.${r}) a.direct
            ++ concat (r: st.handled.${(request n a.cell.meet { key = r; }).name}.mints) a.exits;
        }) askedBy;
      };
      relation = project n (sourcesAre (set (
        map (m: aspectIdIn m.fired.value) (builtins.attrValues seen)
      )) final) [ n ];

      # ── what was cut ──
      # Everything below a declaration that was visited with nothing cut is asked for there.
      freeSet =
        set (
          map (x: x.key) (
            builtins.genericClosure {
              startSet = map (key: { inherit key; }) (unique st.free);
              operator = x: if isParam x then [ ] else placedRequests.${x.key};
            }
          )
        )
        // builtins.mapAttrs (_: _: null) (prelude.filterAttrs (_: builtins.any (v: v.plain)) byId);
      # Per place, the targets that every visit of it stopped.
      stoppedIn =
        moves:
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
            builtins.filter (m: m.stopped && !(asked ? ${keyOf m}) && !(freeSet ? ${m.at})) moves
          )
        );
      # The same behind what nothing decided, as if every function there ran: a guard leads on to what its
      # declaration names, with the cuts in force at it and never its own, since those come only with it.
      pending =
        let
          undecided =
            holder: a:
            if holder == null then
              !(relation.reaches.${n} ? ${a}) && !(builtins.elem a relation.declined.reaches.${n})
            else
              !(relation.nestedAt.${n}.${holder} ? ${a})
              && !(builtins.elem a relation.declined.nestedAt.${n}.${holder});
          open =
            builtins.filter (r: undecided null r.aspect) st.roots
            ++ concat (
              v:
              builtins.filter (d: undecided v.id d.aspect) (
                map (d: {
                  aspect = d.target;
                  x.key = d.target;
                  inherit (d) cuts;
                }) v.direct
              )
            ) st.visits;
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
          targetsIn = concat (
            s:
            if s.kind == "local" then
              [ s.target ]
            else if s.kind == "content" then
              targetsIn s.sites
            else
              [ ]
          );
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
                a = admit (_: q: { inherit (q) cuts; }) st.kept (
                  map (q: {
                    inherit (q.x) key;
                    inherit (q) cuts;
                  }) st.queue
                );
                ms = concat (q: moves q.key q.cuts (entriesOf xs.${q.key})) a.fresh;
              in
              go {
                inherit (a) kept;
                queue = builtins.filter (m: !m.stopped) ms;
                moves = st.moves ++ map (m: m // { at = ""; }) ms;
              };
        in
        go {
          kept = { };
          queue = map (r: { inherit (r) x cuts; }) open;
          moves = [ ];
        };
    in
    {
      inherit final relation;
      published = {
        decided = stoppedIn st.moves;
        pending = stoppedIn pending;
      };
    };

  # THE SOURCE DOOR (lib/instance.nix): `own`, the ids of the aspects it is held against.
  sourcesAre =
    own: f:
    let
      isOwn = s: f.seen ? ${s} || (builtins.head (kindOf s) == "aspect" && own ? ${s});
      bad = builtins.filter (id: builtins.any isOwn (builtins.attrValues f.seen.${id}.formals)) (
        builtins.attrNames f.seen
      );
      m = f.seen.${builtins.head bad};
      ks = builtins.filter (k: isOwn m.formals.${k}) (builtins.attrNames m.formals);
    in
    if bad == [ ] then
      f
    else
      throw "${rdoor}: aspect `${aspectIdIn m.fired.value}` was handed, for formal(s) ${names (map (k: "`${k}`") ks)}, the identity of a node of this relation's own graph, which supplies no argument; hand the identity of the entity or argument binding that supplied it. An instance's reaching node is an edge, never a formal's source.";

  walks = prelude.genAttrs nodeNames walkOf;
  local = builtins.mapAttrs (_: w: w.relation) walks;
  each = f: builtins.mapAttrs (n: r: f r n) local;
  joined = builtins.zipAttrsWith (_: vs: builtins.head vs);
  seen = joined (map (w: w.final.seen) (builtins.attrValues walks));
  relations = builtins.attrValues local;
in
{
  inherit local seen;
  published = builtins.mapAttrs (_: w: w.published) walks;
  all = builtins.seq (sourcesAre (set (builtins.attrValues aspectIdOf)) { inherit seen; }) {
    # an instance has `parts` where some scope serves it them
    vertices = builtins.zipAttrsWith (
      _: vs:
      let
        parted = builtins.filter (v: v ? parts) vs;
      in
      builtins.head (if parted == [ ] then vs else parted)
    ) (map (r: r.vertices) relations);
    instantiates = joined (map (r: r.instantiates) relations);
    reaches = each (r: n: r.reaches.${n});
    nestedAt = each (r: n: r.nestedAt.${n});
    declined = {
      reaches = each (r: n: r.declined.reaches.${n});
      nestedAt = each (r: n: r.declined.nestedAt.${n});
    };
    undecided = {
      reaches = each (r: n: r.undecided.reaches.${n});
      nestedAt = each (r: n: r.undecided.nestedAt.${n});
    };
    outranked =
      if builtins.all (r: r.outranked == { }) relations then
        { }
      else
        each (r: n: r.outranked.${n} or { });
    arrivals = builtins.zipAttrsWith (_: builtins.concatLists) (map (r: r.arrivals) relations);
  };
}
