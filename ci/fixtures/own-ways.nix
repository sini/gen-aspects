# PROGRAMS IN WHICH A FUNCTION STANDS IN A PLAIN ASPECT'S LIST AND A SCOPE REACHES IT THROUGH AN INSTANCE. It is for whom
# the one who includes the plain aspect is, as a function listed by name is: for the scope where the instance received
# only what the scope holds, and for a user where it received that user.
#
# Host `h` holds the users `ann` and `bob`. An aspect `x` carries the class value `T.marks = [ "x" ]`, so what a
# scope has is a set of names, or the refusal it meets. Each program is a function of `o`, the order its lists are
# written in, and says
#
#   scopes  `{ <scope> = { members; user ? false; }; }`; `user`: it holds `ann` as well
#   tree    the aspects, a Nix function in a list among them; `fns` those that are functions themselves
#   cuts    a function of `at`: `at <aspect> <user>` are the instances of an aspect, or of the function in its
#           list, in the relation without cuts (`null`: of the host alone)
#   want    the names each scope must have, or `REFUSED <why>`
#
# `undecided`, `off` and `on` make a guard of that decision, and `inList` gives the id of the function that stands
# first in an aspect's list, by which it can be cut; both are the reader's.
# `lower` hands the functions in the lists to the door (`closure-door.nix`), as a framework does: `closures` are they, by
# where they stand, and `tree` is the program's with the door's nodes in their places.
{
  inc,
  cut,
  m,
  undecided,
  off,
  on,
  inList,
}:
let
  sealed = "REFUSED sealed";
  open = "REFUSED function-undecided";
  one = members: want: o: {
    scopes.h.members = o members;
    want.h = want;
  };
  leaf = name: { host, ... }: m name;

  # ── one function in a list ──
  lists = {
    plain = inc [ (leaf "of-h") ];
    mid = inc [ "plain" ];
    each = inc [ ({ host, user, ... }: m "of-${user}") ];
    off = inc [ (off (m "off")) ];
    w = inc [ (undecided (m "w")) ];
    justuser = inc [ ({ user, ... }: m "u-${user}") ];
    link = inc [ (to "fnEach") ];
  };
  to = target: { host, ... }: inc [ target ];
  toUser = target: { host, user, ... }: inc [ target ];
  ways = {
    fn = to "plain";
    hops = to "mid";
    twice = to "hops";
    inline = { host, ... }: inc [ (inc [ "plain" ]) ];
    fnEach = to "each";
    fnOff = to "off";
    ofUser = toUser "each";
    ofUserFree = toUser "fnEach";
    part = { host, ... }: inc [ ({ user, ... }: inc [ "each" ]) ];
    late = to "later";
    later = to "fnEach";
    fnW = to "w";
    ofUserW = toUser "w";
    chained = to "link";
    toList = to "justuser";
  };
  way =
    members: want: o:
    one members want o
    // {
      tree = lists;
      fns = ways;
    };
  # `k` is a second scope of the same host, which holds `ann` itself and lists `ofUser`
  two = members: want: o: {
    scopes = {
      h.members = o members;
      k = {
        members = [ "ofUser" ];
        user = true;
      };
    };
    tree = lists;
    fns = ways;
    want = {
      h = want;
      k = "of-ann";
    };
  };

  # ── two ways with unlike cuts ──
  # `cutter` is the scope's own way to `rel`, `foreign` one through a function of a user; `rel` holds a function
  # that leads to `x`. What `cutter` cuts is cut on its own way, and `foreign` still brings it. `kind`: whether `cutter` is a plain aspect or a function of the host. `written`: what it
  # cuts.
  meet =
    kind: written: extra: o:
    let
      cutter =
        (if written == [ ] then { } else cut written)
        // inc (o [
          "rel"
          "other"
        ]);
    in
    {
      scopes.h.members = o (
        [
          "cutter"
          "foreign"
        ]
        ++ extra.also or [ ]
      );
      tree = {
        other = m "other";
        x = m "x";
        z = m "z";
        rel = inc [ ({ host, ... }: m "r" // inc [ "x" ]) ];
      }
      // (if kind == "plain" then { inherit cutter; } else { })
      // extra.tree or { };
      fns = {
        foreign = toUser "rel";
      }
      // (if kind == "plain" then { } else { cutter = { host, ... }: cutter; })
      // extra.fns or { };
      cuts = extra.cuts or (_: { });
      want.h = extra.want;
    };
  handed = target: places: {
    h = builtins.listToAttrs (
      map (name: {
        inherit name;
        value = [ target ];
      }) places
    );
  };
  # what the function in `rel` returns beside its own name
  below = body: { rel = inc [ ({ host, ... }: m "r" // body) ]; };
  unlike =
    kind:
    let
      row = meet kind;
      cutter = at: if kind == "plain" then [ "cutter" ] else at "cutter" null;
      cutInList =
        extra: stands: want:
        row [ ] (
          {
            inherit want;
            tree = below (inc [ "k" ]) // {
              k = inc [ stands ];
            };
            cuts = at: handed (inList "k") (cutter at);
          }
          // extra
        );
    in
    {
      z = row [ "z" ] { want = "other r x"; };
      z-and-the-function-leads-nowhere = row [ "z" ] {
        want = "other r";
        tree = below { };
      };
      z-without-the-other-way =
        o:
        row [ "z" ] { want = "other r x"; } o
        // {
          scopes.h.members = [ "cutter" ];
        };
      z-handed = row [ ] {
        want = "other r x";
        cuts = at: handed "z" (cutter at);
      };
      x = row [ "x" ] { want = "other r x"; };
      x-handed = row [ ] {
        want = "other r x";
        cuts = at: handed "x" (cutter at);
      };
      x-listed-too = row [ "x" ] {
        want = "other r x";
        also = [ "x" ];
      };
      # a second way of the scope's own, through a function, that does not cut `x`: it brings it
      x-on-another-way-of-its-own = row [ "x" ] {
        want = "other r x";
        also = [ "lister" ];
        fns.lister = to "rel";
      };
      # by a function whose own walk has met nothing that is cut
      x-by-another-function = row [ "x" ] {
        want = "other r x";
        also = [ "lister" ];
        fns.lister = to "x";
      };
      x-is-off = row [ "x" ] {
        want = "other r";
        tree.x = off (m "x");
      };
      x-is-undecided = row [ "x" ] {
        want = sealed;
        tree.x = undecided (m "x");
      };
      # `x` is there, and what stands below it is not
      below-x = row [ "x" ] {
        want = "other r x y";
        also = [ "lister" ];
        tree = {
          x = m "x" // inc [ "y" ];
          y = m "y";
          lister = cut [ "y" ] // inc [ "x" ];
        };
      };
      # the scope has `x` by two functions, and each way cuts one thing that the other brings
      by-another-way-with-a-cut = row [ "x" ] {
        want = "other r r2 x y";
        also = [
          "cutter2"
          "foreign2"
        ];
        tree = {
          y = m "y";
          rel2 = inc [
            (
              { host, ... }:
              m "r2"
              // inc [
                "x"
                "y"
              ]
            )
          ];
          cutter2 = cut [ "y" ] // inc [ "rel2" ];
        };
        fns.foreign2 = toUser "rel2";
      };
      a-cycle = row [ "x" ] {
        want = "other r x";
        also = [ "x" ];
        tree.x = m "x" // inc [ "rel" ];
      };
      # `k` holds a function in its list as well. In the second row the scope has `k` for a user alone
      a-list-below = row [ "k" ] {
        want = "below other r";
        tree = below (inc [ "k" ]) // {
          k = inc [ (leaf "below") ];
        };
      };
      a-list-below-that-is-there = row [ "k" ] {
        want = "below other r";
        also = [ "k" ];
        tree = below (inc [ "k" ]) // {
          k = inc [ (leaf "below") ];
        };
      };
      # The function in `k`'s list is cut itself, and `k` is there. It has no name to write in an aspect, so the scope
      # hands the cut, by the function's id. Where the scope reaches `k` uncut the function is there; one that is off
      # is no loss.
      a-function-in-a-list = cutInList { } (leaf "below") "below other r";
      a-function-in-a-list-that-is-there = cutInList { also = [ "k" ]; } (leaf "below") "below other r";
      a-function-in-a-list-that-is-off = cutInList { } (off (m "below")) "other r";
      a-function-in-a-list-nothing-decides = cutInList { } (undecided (m "below")) sealed;
      # `x` stands below the function in `k`'s list, and `k` is there
      behind-a-list-below = row [ "x" ] {
        want = "below other r x";
        tree = below (inc [ "k" ]) // {
          k = inc [ ({ host, ... }: m "below" // inc [ "x" ]) ];
        };
      };
      behind-a-function-below = row [ "x" ] {
        want = "other q r x";
        tree = below (inc [ "q" ]);
        fns.q = { host, ... }: m "q" // inc [ "x" ];
      };
      behind-a-function-below-a-cut = row [ "x" ] {
        want = "other q r";
        tree = below (cut [ "x" ] // inc [ "q" ]);
        fns.q = { host, ... }: m "q" // inc [ "x" ];
      };
      inline-below = row [ "x" ] {
        want = "other r x";
        tree = below (inc [ (inc [ "x" ]) ]);
      };
      cut-below-as-well = row [ "x" ] {
        want = "other r";
        tree = below (inc [ (cut [ "x" ] // inc [ "x" ]) ]);
      };
      a-part-below = row [ "x" ] {
        want = "other r x";
        tree = below (inc [ ({ user, ... }: inc [ "x" ]) ]);
      };
      # `y` is a function of a user, and the scope has it for one user, or for all
      for-one-user = row [ "y" ] {
        want = "other r y-ann y-bob";
        also = [ "lister" ];
        tree = below (inc [ "y" ]);
        fns = {
          y = { user, ... }: m "y-${user}";
          lister = { host, user, ... }: inc (if user == "ann" then [ "y" ] else [ ]);
        };
      };
      for-every-user = row [ "y" ] {
        want = "other r y-ann y-bob";
        also = [ "lister" ];
        tree = below (inc [ "y" ]);
        fns = {
          y = { user, ... }: m "y-${user}";
          lister = toUser "y";
        };
      };
      # `y` is one instance, and the function inside it is there for whom `y` was reached
      an-inner-function-for-one-user = row [ "y" ] {
        want = "in-ann in-bob other r y";
        also = [ "lister" ];
        tree = below (inc [ "y" ]);
        fns = {
          y = { host, ... }: m "y" // inc [ ({ user, ... }: m "in-${user}") ];
          lister = { host, user, ... }: inc (if user == "ann" then [ "y" ] else [ ]);
        };
      };
      an-inner-function-for-every-user = row [ "y" ] {
        want = "in-ann in-bob other r y";
        also = [ "lister" ];
        tree = below (inc [ "y" ]);
        fns = {
          y = { host, ... }: m "y" // inc [ ({ user, ... }: m "in-${user}") ];
          lister = toUser "y";
        };
      };
    };
  placed =
    want: places:
    meet "plain" [ ] {
      inherit want;
      cuts = at: handed "x" (places at);
    };
  # `v` cuts `bad`, or the scope does at `mid`
  closed =
    members: extra: o:
    one members "mid side v" o
    // {
      tree = {
        mid =
          m "mid"
          // inc (o [
            "bad"
            "side"
          ]);
        side = m "side";
        bad = inc [ (on { T = throw "what is cut was opened"; }) ];
      };
      fns = {
        first = to "v";
        v = { host, ... }: m "v" // inc [ "mid" ] // (if extra ? cuts then { } else cut [ "bad" ]);
      };
    }
    // extra;
  # a scope that meets its first cut a pass after it reached `first`
  metLate =
    first: want: o:
    one [ first "slow" ] want o
    // {
      tree = lists // {
        pin = m "pin";
      };
      fns = ways // {
        slow = to "slower";
        slower = { host, ... }: m "slow" // cut [ "pin" ] // inc [ "pin" ];
      };
    };
  indexed =
    f: xs: builtins.concatLists (builtins.genList (i: f i (builtins.elemAt xs i)) (builtins.length xs));
  lower =
    doorOver: p:
    let
      written =
        at: elem:
        indexed (
          i: x:
          if builtins.isFunction x then
            [
              {
                name = "${at}/${toString i}";
                value = x;
              }
            ]
          else if builtins.isAttrs x then
            written "${at}/${toString i}" x
          else
            [ ]
        ) (elem.includes or [ ]);
      closures = builtins.listToAttrs (
        builtins.concatMap (a: written a p.tree.${a}) (builtins.attrNames p.tree)
      );
      inherit (doorOver closures) nodes;
      placed =
        at: elem:
        if (elem.__guard or false) || !(elem ? includes) then
          elem
        else
          elem
          // {
            includes = indexed (i: x: [
              (
                if builtins.isFunction x then
                  nodes."${at}/${toString i}"
                else if builtins.isAttrs x then
                  placed "${at}/${toString i}" x
                else
                  x
              )
            ]) elem.includes;
          };
    in
    {
      inherit closures;
      tree = builtins.mapAttrs placed p.tree;
    };
in
{
  inherit lower;
  # no cut in any of them: each is read with a cut key declared and without
  ways = {
    below-one = way [ "fn" ] "of-h";
    two-hops = way [ "hops" ] "of-h";
    two-functions = way [ "twice" ] "of-h";
    through-an-inline-part = way [ "inline" ] "of-h";
    for-every-user = way [ "fnEach" ] "of-ann of-bob";
    a-condition-nobody-meets = way [ "fnOff" ] "";
    of-a-user-alone = way [ "toList" ] "u-ann u-bob";
    what-the-function-brings-leads-on = way [ "chained" ] "of-ann of-bob";
    below-a-user = way [ "ofUser" ] "of-ann of-bob";
    below-a-user-then-an-own-instance = way [ "ofUserFree" ] "of-ann of-bob";
    below-a-part-of-a-user = way [ "part" ] "of-ann of-bob";
    both = way [ "ofUser" "fnEach" ] "of-ann of-bob";
    the-own-way-is-found-later = way [ "ofUserFree" "late" ] "of-ann of-bob";
    undecided = way [ "fnW" ] open;
    # as before: the relation gives no reason, its reader names the function
    undecided-below-a-plain-aspect = way [ "w" ] sealed;
    undecided-below-a-user = way [ "ofUserW" ] sealed;
    undecided-on-both = way [ "ofUserW" "fnW" ] open;
    the-second-scope-holds-the-user = two [ "ofUser" "fnEach" ] "of-ann of-bob";
    # the inner function of `part` is the second scope's own, since that one holds the user
    an-inner-function-of-the-scopes-own =
      o:
      two [ "part" "fnEach" ] "of-ann of-bob" o
      // {
        scopes = (two [ "part" "fnEach" ] "" o).scopes // {
          k = {
            members = [ "part" ];
            user = true;
          };
        };
      };
    the-first-scope-does-not = two [ "ofUser" ] "of-ann of-bob";
  };
  plain = unlike "plain";
  function = unlike "function";
  places = {
    an-inline-part =
      o:
      let
        p = placed "other r x" (_: [ "cutter/includes/0" ]) o;
      in
      p
      // {
        tree = p.tree // {
          cutter = inc [
            (inc [ "rel" ])
            "other"
          ];
        };
      };
    where-both-ways-pass = placed "other r" (_: [ "rel" ]);
    the-function-itself = placed "other r" (at: at "rel" null);
    cutter-and-the-function = placed "other r" (at: [ "cutter" ] ++ at "rel" null);
    cutter-and-one-user = placed "other r x" (at: [ "cutter" ] ++ at "foreign" "ann");
    cutter-and-every-user = placed "other r" (
      at: [ "cutter" ] ++ at "foreign" "ann" ++ at "foreign" "bob"
    );
    every-user-alone = placed "other r x" (at: at "foreign" "ann" ++ at "foreign" "bob");
  };
  others = {
    # the own way is cut before it comes to the function
    the-own-way-is-cut =
      o:
      one [ "stopped" "ofUser" ] "of-ann of-bob of-h" o
      // {
        tree = lists;
        fns = ways // {
          stopped =
            { host, ... }:
            cut [ "each" ]
            // inc (o [
              "each"
              "plain"
            ]);
        };
      };
    a-cut-met-late = metLate "fn" "of-h slow";
    a-cut-met-late-below-a-user = metLate "ofUser" "of-ann of-bob slow";
    a-cut-met-late-below-a-user-then-an-own-instance = metLate "ofUserFree" "of-ann of-bob slow";
    # What is cut stays closed where the first cut stands on an instance: `bad` holds a guard whose content throws
    what-is-cut-stays-closed = closed [ "v" ] { };
    what-is-cut-stays-closed-a-pass-later = closed [ "first" ] { };
    what-is-cut-stays-closed-handed = closed [ "first" ] { cuts = _: handed "bad" [ "mid" ]; };
    # a cut elsewhere in the scope, on no way to the function
    below-a-user-beside-a-cut =
      o:
      one [ "ofUserFree" "pinless" ] "of-ann of-bob" o
      // {
        tree = lists // {
          pin = m "pin";
          pinless = cut [ "pin" ] // inc [ "pin" ];
        };
        fns = ways;
      };
    # the same inner function where a cut stands on the way
    an-inner-function-of-the-scopes-own-below-a-cut =
      o:
      let
        p = two [ "fnEach" ] "of-ann of-bob" o;
      in
      p
      // {
        tree = lists // {
          pin = m "pin";
          top = cut [ "pin" ] // inc [ "part" ];
        };
        scopes = p.scopes // {
          k = {
            members = [ "top" ];
            user = true;
          };
        };
      };
    # `k` is walked on the way of a user with nothing cut, and passes later on the scope's own with `y` cut: both
    # its includes stay
    a-later-visit-with-more-cuts =
      o:
      one [ "ofUserK" "slow" ] "k y z" o
      // {
        tree = { };
        fns = {
          y = leaf "y";
          z = leaf "z";
          k =
            { host, ... }:
            m "k"
            // inc (o [
              "y"
              "z"
            ]);
          ofUserK = toUser "k";
          slow = { host, ... }: cut [ "y" ] // inc [ "slower" ];
          slower = to "k";
        };
      };
  };
}
