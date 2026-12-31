# PROGRAMS IN WHICH A SCOPE CUTS AT A PLACE INSIDE AN ASPECT (`cuts.<scope>.<place>`), and what each scope
# has. Data for any reader: `ci/tests/cuts-at-a-place.nix` reads the relation itself, and a delivery can read
# the same programs with its own.
#
# Host `h` holds the users `ann` and `bob`; the scope `k`, where there is one, is another scope of the same
# host. An aspect `x` carries the class value `T.marks = [ "x" ]`, so what a scope has is a set of names.
# Each program is a function of `o`, the order its lists are written in (as written, or reversed), and says
#
#   scopes  as `{ <scope> = { members; host ? ; }; }`
#   tree    the aspects; `fns` those that are functions of coordinates
#   cuts    a function of `at`: `at.instances <scope> <aspect> <user>` are the ids of the instances the
#           relation without cuts holds for that user (`null`: of the host alone)
#           (a function written in what an aspect's function returns is an instance of that aspect too);
#           `at.reached <scope> <aspect>` only those the scope itself or a plain aspect leads to
#   want    the names each scope must have
{
  inc,
  cut,
  m,
}:
let
  # where the `i`th of `n` entries stands once the list is in order `o`
  at' =
    o: i: n:
    let
      xs = o (builtins.genList (x: x) n);
    in
    toString (
      builtins.head (builtins.filter (j: builtins.elemAt xs j == i) (builtins.genList (x: x) n))
    );
  inside =
    place: o: i: n:
    "${place}/includes/${at' o i n}";
  leaves = {
    pin = m "pin";
    thread = m "thread";
  };
  one = members: tree: cuts: want: o: {
    scopes.h.members = o members;
    tree = leaves // tree;
    fns = { };
    cuts = _: { h = cuts; };
    want.h = want;
  };
  cutPin =
    places:
    builtins.listToAttrs (
      map (name: {
        inherit name;
        value = [ "pin" ];
      }) places
    );
  both = [
    "pin"
    "thread"
  ];
  holds = name: xs: m name // inc xs;
  perUser =
    fn: users: want: o:
    one [ "f" ] { } { } want o
    // {
      fns.f = fn o;
      cuts = at: { h = cutPin (builtins.concatMap (at.instances "h" "f") users); };
    };
  functionOfAUser = o: { host, user, ... }: holds "f" (o both);
  holdingAPart = o: { host, ... }: m "f" // inc [ ({ user, ... }: holds "part" (o both)) ];
  # two scopes of one host, the first with a cut and the second without
  twoScopes = cuts: want: o: {
    scopes = {
      h.members = [ "kit" ];
      k = {
        members = [ "kit" ];
        host = "h";
      };
    };
    tree = leaves // {
      kit = holds "kit" (o [
        "f"
        "thread"
      ]);
    };
    fns.f = { host, ... }: holds "f" [ "pin" ];
    inherit cuts;
    want = {
      h = want;
      k = "f kit pin thread";
    };
  };
in
rec {
  rows = {
    at-a-shared-aspect =
      o: one [ "kit" "pin" ] { kit = holds "kit" (o both); } { kit = [ "pin" ]; } "kit pin thread" o;
    at-a-shared-aspect-alone =
      o: one [ "kit" ] { kit = holds "kit" (o both); } { kit = [ "pin" ]; } "kit thread" o;
    below-a-function-in-its-list =
      o:
      one [ "kit" ] {
        kit = holds "kit" (o [
          "late"
          "thread"
        ]);
      } { kit = [ "pin" ]; } "kit late thread" o
      // {
        fns.late = { host, ... }: holds "late" [ "pin" ];
      };
    at-inline-content =
      o:
      one [ "kit" ] {
        kit = holds "kit" (o [
          (inc (o both))
          "side"
        ]);
        side = m "side";
      } { ${inside "kit" o 0 2} = [ "pin" ]; } "kit side thread" o;
    above-inline-content =
      o:
      one [ "kit" ] {
        kit = holds "kit" (o [
          (inc (o both))
          "pin"
        ]);
      } { kit = [ "pin" ]; } "kit thread" o;
    at-two-levels-of-inline-content =
      o:
      one [ "kit" ]
        {
          kit = holds "kit" (o [
            (holds "outer" (o [
              (holds "inner" [ "pin" ])
              "thread"
            ]))
            "side"
          ]);
          side = m "side";
        }
        {
          ${inside (inside "kit" o 0 2) o 0 2} = [ "pin" ];
          ${inside "kit" o 0 2} = [ "thread" ];
        }
        "inner kit outer side"
        o;
    at-an-instance =
      o:
      one [ "kit" "pin" ] { kit = holds "kit" [ "f" ]; } { } "f kit pin thread" o
      // {
        fns.f = { host, ... }: holds "f" (o both);
        cuts = at: { h = cutPin (at.instances "h" "f" null); };
      };
    at-an-instance-alone =
      o:
      one [ "kit" ] { kit = holds "kit" [ "f" ]; } { } "f kit thread" o
      // {
        fns.f = { host, ... }: holds "f" (o both);
        cuts = at: { h = cutPin (at.instances "h" "f" null); };
      };
    at-inline-content-of-an-instance =
      o:
      one [ "f" ] { } { } "f thread" o
      // {
        fns.f =
          { host, ... }:
          holds "f" (o [
            (inc [ "pin" ])
            "thread"
          ]);
        cuts = at: { h = cutPin (map (i: inside i o 0 2) (at.instances "h" "f" null)); };
      };
    at-the-scope-itself =
      o:
      one [ "one" "two" ] {
        one = holds "one" [ "p" ];
        two = holds "two" (o [
          "p"
          "thread"
        ]);
        p = holds "p" [ "pin" ];
      } { "" = [ "one" ]; } "p pin thread two" o;
    what-is-cut-is-not-visited =
      o:
      one [ "kit" ] {
        kit = holds "kit" (o [
          "p"
          "thread"
        ]);
        p = holds "p" [ "pin" ];
      } { kit = [ "p" ]; } "kit thread" o;
    two-scopes-cut-above-the-function = twoScopes (_: { h.kit = [ "pin" ]; }) "f kit thread";
    two-scopes-cut-at-the-function = twoScopes (at: {
      h = cutPin (at.instances "h" "f" null);
    }) "f kit thread";
    one-users-part = perUser holdingAPart [ "ann" ] "f part pin thread";
    every-users-part = perUser holdingAPart [ "ann" "bob" ] "f part thread";
    one-users-instance = perUser functionOfAUser [ "ann" ] "f pin thread";
    every-users-instance = perUser functionOfAUser [ "ann" "bob" ] "f thread";
    above-a-part =
      o:
      one [ "f" ] { } { } "f part thread" o
      // {
        fns.f = holdingAPart o;
        cuts = at: { h = cutPin (at.reached "h" "f"); };
      };
    beside-what-the-aspect-cuts-itself =
      o:
      one [ "kit" ] {
        kit = cut [ "thread" ] // holds "kit" (o (both ++ [ "side" ]));
        side = m "side";
      } { kit = [ "pin" ]; } "kit side" o;
    # the pass that asks whether a second visit is needless reads what the scope cuts below, so it opens nothing
    # that no visit opens
    what-a-later-visit-would-test =
      o:
      one [ "a" "b" ] {
        a = cut [ "z" ] // holds "a" [ "s" ];
        b = holds "b" [ "s" ];
        s = holds "s" (o [
          "t"
          "y"
        ]);
        t = cut (throw "the list of t was opened") // holds "t" [ "z" ];
        y = m "y";
        z = m "z";
      } { s = [ "t" ]; } "a b s y" o;
    # a function at a class key with an argument nobody supplies is minted last, and its door gives its result
    # an include beside the class value
    a-part-that-is-minted-last =
      o:
      one [ "f" ] { } { } "f part" o
      // {
        fns.f =
          { host, ... }:
          m "f"
          // inc [
            {
              writtenAtClassKey = "T";
              fn = { nobody, ... }: { marks = [ "part" ]; };
            }
          ];
        lastPart = true;
        cuts = at: { h = cutPin (at.reached "h" "f"); };
      };
    listed-twice-in-one-list =
      o:
      one [ "k" ] {
        k = holds "k" [
          "s"
          "s"
        ];
        s = holds "s" (o both);
      } { k = [ "pin" ]; } "k s thread" o;
    two-listings-each-in-a-part =
      o:
      one [ "k" ] {
        k = holds "k" (o [
          (holds "p1" [ "s" ])
          (holds "p2" [ "s" ])
        ]);
        s = holds "s" (o both);
      } { ${inside "k" o 1 2} = [ "pin" ]; } "k p1 p2 pin s thread" o;
  };

  # ONE SHARED ASPECT IN SEVERAL PLACES, `pin` cut at some of them, for each kind of shared aspect: `s` a plain
  # one, `f` a function of the host, `g` a function of the host and a user. `keeps`: whether a way without the
  # cut is left, so that `pin` stays. Everything else a scope has never moves.
  shared =
    let
      case = members: places: keeps: { inherit members places keeps; };
    in
    {
      two-holders = case [ "a" "b" ] [ "a" ] true;
      two-holders-the-other = case [ "a" "b" ] [ "b" ] true;
      two-holders-turned = case [ "b" "a" ] [ "a" ] true;
      two-holders-both = case [ "a" "b" ] [ "a" "b" ] false;
      one-holder = case [ "a" ] [ "a" ] false;
      two-depths-the-near = case [ "a" "deep" ] [ "a" ] true;
      two-depths-the-far = case [ "a" "deep" ] [ "deep" ] true;
      two-depths-both = case [ "a" "deep" ] [ "a" "deep" ] false;
      between = case [ "deep" ] [ "mid" ] false;
      listed-by-the-scope-too = case [ "SHARED" "a" ] [ "a" ] true;
      twice-in-one-list = case [ "twice" ] [ "twice" ] false;
      first-part = case [ "parts" ] [ "parts/includes/0" ] true;
      second-part = case [ "parts" ] [ "parts/includes/1" ] true;
      both-parts = case [ "parts" ] [ "parts/includes/0" "parts/includes/1" ] false;
      held-by-a-function = case [ "fa" "b" ] [ "fa" ] true;
      held-by-a-function-alone = case [ "fa" ] [ "fa" ] false;
    };
  sharedProgram = c: x: o: {
    scopes.h.members = o (map (k: if k == "SHARED" then x else k) c.members);
    tree = leaves // {
      s = holds "s" (o both);
      a = holds "a" [ x ];
      b = holds "b" [ x ];
      deep = holds "deep" [ "mid" ];
      mid = holds "mid" [ x ];
      twice = holds "twice" [
        x
        x
      ];
      parts = holds "parts" [
        (holds "p1" [ x ])
        (holds "p2" [ x ])
      ];
    };
    fns = {
      f = { host, ... }: holds "f" (o both);
      g = { host, user, ... }: holds "g" (o both);
      fa = { host, ... }: holds "fa" [ x ];
    };
    cuts = at: {
      h = cutPin (
        builtins.concatMap (p: if p == "fa" then at.instances "h" "fa" null else [ p ]) c.places
      );
    };
  };
}
