# AN ASPECT GIVEN BY VALUE IS THE SAME ASPECT AS THE ONE ITS NAME LISTS. How much deeper it lies (`meta.importsLower` on the listed
# value, `lower` on its site) is no part of what it is: ids, nodes, keys and copies are told without it. Greens on the library
# before the count, but for the counts themselves.
{ aspects, genMerge, ... }:
let
  cnf.keySemantics.nixos.category = "class";
  marked = n: { nixos.marks = [ n ]; };
  valuesOf =
    fs:
    (genMerge.evalModuleTree { } (
      [ ((aspects.mkAspectSchema cnf).mkAspectModule { }) ]
      ++ map (f: { config, ... }: { aspects = f config.aspects; }) fs
    )).config.aspects;
  factsOf = v: aspects.graphFacts cnf v;
  r = _: { r = marked "r"; };
  listing = xs: a: { host.includes = xs a; };
  seen = m: removeAttrs m [ "importsLower" ];
in
{
  flake.tests.listed-value-identity = {
    test-ids-and-nodes-are-those-of-the-name =
      let
        named = valuesOf [
          r
          (listing (_: [ "r" ]))
        ];
        given = valuesOf [
          r
          (listing (a: [ a.r ]))
        ];
        x = builtins.head given.host.includes;
        target = v: (builtins.head (factsOf v).includeSitesOf.host).target;
      in
      {
        expr = {
          nodes = (factsOf given).nodes == (factsOf named).nodes;
          target = target given == target named;
          edges = (factsOf given).includesOf == (factsOf named).includesOf;
          key = x.key == given.r.key && x.id_hash == given.r.id_hash && x.id_hash == named.r.id_hash;
        };
        expected = {
          nodes = true;
          target = true;
          edges = true;
          key = true;
        };
      };
    # A user reads `config.aspects.r.meta` as before, listed by value or not. Only the listed value has the count, and an aspect
    # that is only another one, whose value it is.
    test-the-aspects-own-meta-is-as-without-the-listing =
      let
        alone = valuesOf [ r ];
        given = valuesOf [
          r
          (listing (a: [ a.r ]))
          (a: { al = a.r; })
        ];
        listed = (builtins.head given.host.includes).meta;
      in
      {
        expr = {
          own = given.r.meta == alone.r.meta;
          listed = seen listed == given.r.meta;
          al = seen given.al.meta == given.r.meta;
          counts = [
            (given.r.meta.importsLower or 0)
            (listed.importsLower or 0)
            (given.al.meta.importsLower or 0)
          ];
        };
        expected = {
          own = true;
          listed = true;
          al = true;
          counts = [
            0
            1
            1
          ];
        };
      };
    # Listed, given another name or taken over with its list, an aspect without class content is the same value, for nixpkgs merges
    # it to the same one. With class content it is not: that lies one import deeper there. RED before: all false.
    test-a-value-equals-its-aspect-where-it-has-no-class-content =
      let
        with' =
          body:
          let
            v = valuesOf [
              (_: {
                x = body;
                q.includes = [ "x" ];
              })
              (a: { host.includes = [ a.x ]; })
              (a: { al = a.x; })
              (_: { taker = marked "t"; })
              (a: { taker = a.host; })
            ];
          in
          {
            listed = builtins.elem v.x v.host.includes;
            named = v.al == v.x;
            taken = v.taker.includes == v.host.includes;
          };
        all = is: {
          listed = is;
          named = is;
          taken = is;
        };
      in
      {
        expr = {
          bundle = with' { includes = [ "q" ]; };
          empty = with' { };
          content = with' (marked "x");
          below = with' { includes = [ (marked "un") ]; };
        };
        expected = {
          bundle = all true;
          empty = all true;
          content = all false;
          below = all false;
        };
      };
    # That an aspect took another one over is told in its `meta`, and is part of its value however it is reached.
    test-an-aspect-that-took-another-one-equals-itself =
      let
        v = valuesOf [
          (_: {
            q.description = "q";
            other = {
              includes = [ "q" ];
              sub.includes = [ "q" ];
            };
            t.includes = [ "q" ];
          })
          (a: { t = a.other; })
          (a: { al = a.t; })
          (a: {
            host.includes = [
              a.t
              a.t.sub
            ];
          })
        ];
      in
      {
        expr = {
          listed = builtins.elem v.t v.host.includes;
          named = v.al == v.t;
          nested = builtins.elem v.t.sub v.host.includes;
          marked = map (x: x.meta.takenBeside or false) [
            v.t
            v.t.sub
            v.other
            v.q
          ];
        };
        expected = {
          listed = true;
          named = true;
          nested = true;
          marked = [
            true
            true
            false
            false
          ];
        };
      };
    # What decides whether an aspect has content may read the list that takes its value over. RED where the count is asked for
    # the shape of an element or for a name: endless recursion, which nothing catches.
    test-the-count-asks-for-content-only-where-it-is-read =
      let
        v = valuesOf [
          (a: {
            first.nixos = genMerge.mkIf (builtins.elem "q" a.taker.includes) { marks = [ "f" ]; };
          })
          (a: { al = a.first; })
          (a: {
            other.includes = [
              a.first
              a.al
            ];
          })
          (_: {
            taker.includes = [ "q" ];
            q = marked "q";
          })
          (a: { taker = a.other; })
        ];
      in
      {
        expr = {
          length = builtins.length v.taker.includes;
          counts = map (x: if builtins.isAttrs x then x.meta.importsLower or 0 else x) v.taker.includes;
        };
        expected = {
          length = 3;
          counts = [
            "q"
            2
            3
          ];
        };
      };
    # A list copied from another aspect: its unnamed element is the copier's own node, its by-value element still the same aspect,
    # one deeper. An edited copy (`r // { .. }`) is still taken for `r`, as before.
    test-copies-are-told-as-before =
      let
        v = valuesOf [
          r
          (a: {
            o = marked "o" // {
              includes = [
                (marked "un")
                a.r
              ];
            };
          })
          (a: { host = { inherit (a.o) includes; }; })
          (a: { edits.includes = [ (a.r // { description = "d"; }) ]; })
        ];
        f = factsOf v;
        at = n: builtins.elemAt f.includeSitesOf.${n};
      in
      {
        expr = {
          ownNode = (at "o" 0).target != (at "host" 0).target && f.parentOf.${(at "host" 0).target} == "host";
          sameAspect = [
            (at "o" 1).target
            (at "host" 1).target
            (at "edits" 0).target
          ];
          lower = [
            ((at "o" 1).lower or 0)
            ((at "host" 1).lower or 0)
          ];
        };
        expected = {
          ownNode = true;
          sameAspect = [
            "r"
            "r"
            "r"
          ];
          lower = [
            1
            2
          ];
        };
      };
    # One named value listed twice, with a by-value element inside: one node, and the copies are the same.
    test-a-named-value-that-lists-by-value-is-one-node =
      let
        f = factsOf (valuesOf [
          r
          (
            a:
            let
              nm = marked "nm" // {
                name = "nm";
                includes = [ a.r ];
              };
            in
            {
              host.includes = [
                nm
                "r"
                nm
              ];
              other.includes = [ nm ];
            }
          )
        ]);
        ids = map (s: s.target) (
          builtins.filter (s: s.kind == "content") (f.includeSitesOf.host ++ f.includeSitesOf.other)
        );
      in
      {
        expr = {
          count = builtins.length ids;
          one = builtins.all (i: i == builtins.head ids) ids;
        };
        expected = {
          count = 3;
          one = true;
        };
      };
  };
}
