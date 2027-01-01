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
# THE WALK ENDS. Containment is a forest and an argument is read at the scope, so an instance has at most one
# occurrence for each set of innermost entities that ways can hold.
#
# SEVERAL DEFINITIONS. Each definition of an aspect is a part of its own, for the entities that it takes. Within one
# occurrence its parts count as one aspect: their lists compete, and what one of them cuts is cut below all. A part
# whose list lost is `barred` for this occurrence alone: nothing is led on from it here, and another occurrence of the
# same instance keeps its list.
{
  prelude,
  core,
  sc,
  cutting,
  set,
  unique,
  defsOf,
  declinedOf,
  canOpen,
}:
let
  ids = map (m: m.id);
  by = f: xs: builtins.listToAttrs (map f xs);

  # ── what an occurrence is ──
  # Of what an occurrence received, what the scope `n` does not hold from the same source.
  openAt =
    n: received:
    let
      inherit (sc.${n}) sources;
      held = builtins.intersectAttrs received sources;
    in
    if held == received then
      { }
    else if builtins.intersectAttrs held received == held then
      removeAttrs received (builtins.attrNames held)
    else
      prelude.filterAttrs (k: src: (sources.${k} or null) != src) received;
  # What is minted at the meet `s` stands for those of the meet that it did not receive itself.
  standing =
    s: ms:
    if s.open or { } == { } then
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
  # The vertex of an arrival: the instance, whoever includes it.
  instanceOf =
    m:
    if m ? at || m ? also || m ? barred || m ? wider then
      removeAttrs m [
        "at"
        "carry"
        "also"
        "barred"
        "bare"
        "wider"
      ]
    else
      m;
  leadsOn = v: v.walked != [ ] || v.plain != [ ] || v.parts != [ ];
  # The key of an arrival. One that leads to nothing has nobody to hand it to.
  occurrenceIn = seen: m: if m ? at && leadsOn (seen.${m.id} or m) then m.at else m.id;
  # Only an aspect with several definitions has a part that loses its list.
  several = defsOf != { };
  listed = if several then builtins.filter (m: !(m ? barred)) else (ms: ms);

  # ── what a walk knows of them, per scope ──
  # `far`: what each key that is no id stands for. `split`: the parts that lost their list or say less than another.
  noOccurrence = {
    far = { };
    split = [ ];
  };
  occAt = st: n: st.occ.${n} or noOccurrence;
  idIn =
    st: n: key:
    (st.occ.${n}.far.${key} or { id = key; }).id;
  keyIn = st: _: occurrenceIn st.seen;
  # The vertex as the occurrence `key` of the scope `n` stands.
  standingAt =
    st: n: key:
    let
      o = st.occ.${n}.far.${key} or null;
    in
    if o == null then
      st.seen.${key}
    else
      st.seen.${o.id}
      // {
        at = key;
        inherit (o) carry;
      };
  # Each arrival that stands for somebody, by its key.
  keyed =
    seen: ms:
    map (m: {
      name = occurrenceIn seen m;
      value = { inherit (m) id carry; };
    }) (builtins.filter (m: m ? at) ms);
  farOf = ks: builtins.listToAttrs (builtins.filter (k: k.name != k.value.id) ks);
  keysOf =
    ks: ms: if ks == [ ] then ids ms else map (k: k.name) ks ++ ids (builtins.filter (m: !(m ? at)) ms);
  # What the scope knows once `came` arrived under the keys `ks`.
  knownWith = before: ks: came: {
    far = farOf ks // before.far;
    split = before.split ++ builtins.filter (m: m ? barred || m ? wider) came;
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

  # ── read side by side ──
  # the aspects that an occurrence of the vertex `v` asked for: all that it lists, unless a cut took some away
  asksOf = v: k: k.asked or (if v.statics == [ ] then v.walked else unique (v.walked ++ v.statics));
  # The edges of an instance are those of any of its occurrences. `all`: each of them, where there are several.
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
    if st.occ == { } then
      st
    else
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
              n: map (h: h // { made = map (x: x // { m = builtins.head (listedAs n [ x.m ]); }) h.made; })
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

in
{
  inherit
    asksOf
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
    occAt
    occurrenceIn
    openAt
    several
    standing
    standingAt
    ;
}
