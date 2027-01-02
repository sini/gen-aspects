# Purity invariant: the gen-aspects library (../lib) is nixpkgs-lib-free — the grammar is re-hosted
# on gen-merge + gen-prelude (leaf checkers via gen-types), producing the aspect node set WITHOUT
# evalModules. A stray `lib.types`/`lib.mkOption`/`lib.evalModules`/`nixpkgs` in the library source
# fails CI. Scope: lib/**.nix + root flake.nix + default.nix. NOT ci/ (harness uses nixpkgs.lib).
{ genPrelude, lib, ... }:
let
  libDir = ../../lib;

  stripComments =
    text:
    lib.concatStringsSep "\n" (
      map (line: lib.head (lib.splitString "#" line)) (lib.splitString "\n" text)
    );

  # ★ THE STRIP'S PREMISE, asserted rather than assumed. `stripComments` cuts each line at a comment
  # marker, and that cut is sound only while the `#` it cuts at stands OUTSIDE a string literal.
  # Where it does not, live code is truncated to the end of that line and every cell below goes
  # blind on what was removed, with no signal at all — a green suite over source nothing scanned.
  #
  # The predicate asks the strip ITSELF where it cut: `stripComments` of a single line is exactly
  # the text before that line's cut. It then asks whether that text closed every double quote it
  # opened, an odd count meaning the cut stands inside a string. Deriving it from `stripComments`
  # rather than restating the cut rule is what keeps premise and strip from drifting apart when one
  # of them is edited, and it is why one block serves both strip families in this ecosystem.
  #
  # It is LINE-LOCAL and so cannot conclude about string content that spans lines — an indented
  # multi-line string block. Those files are declared as a list of their own by
  # `test-strip-premise-multiline-strings` rather than trusted in silence.
  countQuotes = s: (lib.length (lib.splitString "\"" s)) - 1;
  cutIsInString =
    line:
    let
      kept = stripComments line;
    in
    kept != line && lib.mod (countQuotes kept) 2 == 1;

  # premiseBreaches : [ { name; text; } ] -> [ "file:line" ]. A breach is reported at its line as
  # well as its file, because what it says is that one particular line's code was truncated.
  premiseBreaches =
    srcs:
    lib.concatMap (
      src:
      lib.concatLists (
        lib.imap1 (i: line: lib.optional (cutIsInString line) "${src.name}:${toString i}") (
          lib.splitString "\n" src.text
        )
      )
    ) srcs;

  # walk : string -> path -> [ { name; path; } ], `name` being `prefix` extended by the entry's
  # position in the tree. The label a red CI prints is the whole product of a failing cell, and a
  # `toString` of the path value renders the store copy the flake is evaluated from
  # (`/nix/store/<hash>-source/lib/default.nix`) — a file no reader can open in their own checkout,
  # whose hash moves on any unrelated edit. Same shape as gen-link's and gen-graph's, deliberately.
  walk =
    prefix: dir:
    lib.concatLists (
      lib.mapAttrsToList (
        entry: type:
        if type == "directory" then
          walk "${prefix}${entry}/" (dir + "/${entry}")
        else if lib.hasSuffix ".nix" entry then
          [
            {
              name = "${prefix}${entry}";
              path = dir + "/${entry}";
            }
          ]
        else
          [ ]
      ) (builtins.readDir dir)
    );

  # ★ THE READ AND THE STRIP ARE SEPARATE STAGES, one `readFile` per file feeding both. The premise
  # cell has to speak about the RAW text, which is only a value once the strip stops happening inside
  # the read; and `sources` is then a total per-element function of `rawSources` — the name passes
  # through, the code is the strip of the text — so pinning either one pins the other, and the cells
  # over each COMPOSE instead of hoping two independent reads of the same tree agree.
  raw =
    entries:
    map (e: {
      inherit (e) name;
      text = builtins.readFile e.path;
    }) entries;

  strip =
    entries:
    map (e: {
      inherit (e) name;
      code = stripComments e.text;
    }) entries;

  rawSources = raw (walk "lib/" libDir) ++ [
    {
      name = "flake.nix";
      text = builtins.readFile ../../flake.nix;
    }
    {
      name = "default.nix";
      text = builtins.readFile ../../default.nix;
    }
  ];

  sources = strip rawSources;

  forbidden = [
    "nixpkgs"
    # The BOUNDARY: any nixpkgs lib call at all. The named `lib.X` entries below are kept for
    # the sharper message they give on a red, not because they bound the invariant.
    "lib."
    "lib.types"
    "lib.mkOption"
    "lib.evalModules"
    "evalModules"
    "{ lib }"
    "{ lib,"
  ];

  # scan : [ { name; code; } ] -> [ "file: 'tok'" ]. Factored out of `violations` so the detector
  # cell below runs THE SAME call over the same source list with one entry appended, rather than a
  # second copy of the predicate that could drift from this one.
  #
  # The live counterpart to `forbidden`: the name this library reaches for where a tether would reach
  # for nixpkgs lib. gen-prelude exists precisely so its consumers can drop `nixpkgs.lib` — its own
  # header states exactly that — so `prelude` is the positive dual of the `lib.`/`lib.types`/
  # `lib.mkOption` bans above. The manifest includes files without a prelude dependency,
  # such as the include-element decoder. That
  # exclusion is what gives the assertion its teeth — the expected list is a
  # PROPER SUBSET of the manifest, so a read returning one fixed text for every file lands outside it
  # either way: without the token the list collapses toward empty, with it the list swells to every
  # source.
  liveToken = "prelude";
  liveReads = map (src: src.name) (lib.filter (src: genPrelude.hasInfix liveToken src.code) sources);

  scan =
    srcs:
    lib.concatMap (
      src:
      map (tok: "${src.name}: '${tok}'") (lib.filter (tok: genPrelude.hasInfix tok src.code) forbidden)
    ) srcs;

  violations = scan sources;

  # The `builtins.toXML` calls in comment-stripped library code, counted as occurrences.
  xmlCalls =
    srcs:
    lib.foldl' (n: s: n + lib.length (lib.splitString "toXML" s.code) - 1) 0 (
      lib.filter (s: lib.hasPrefix "lib/" s.name) srcs
    );
in
{
  flake.tests.purity.test-library-source-is-nixpkgs-free = {
    expr = violations;
    expected = [ ];
  };

  # What the cell above is a statement ABOUT. Its `[ ]` is produced just as readily by a scan that
  # reads the wrong tree, or no tree, as by a library that is clean, and neither the detector cell
  # below nor a guard on the source list's SIZE can tell those apart — the first never touches
  # `sources`, and the second answers a question about how many rather than which. The library tree
  # is small and its membership is a deliberate surface, so it is written down. A new library file
  # then arrives as a RED that has to be read, rather than being absorbed silently.
  #
  # WHAT IT IS SILENT ON: content. A read handing every entry one fixed string satisfies this cell
  # exactly, and no cell here sees that; the membership half is what this one carries.
  flake.tests.purity.test-scan-subject-is-the-library-tree = {
    expr = map (s: s.name) sources;
    expected = [
      "lib/can-take.nix"
      "lib/children.nix"
      "lib/class-functions.nix"
      "lib/class-parts.nix"
      "lib/class-values.nix"
      "lib/closed-elements.nix"
      "lib/cnf.nix"
      "lib/content-law.nix"
      "lib/cuts.nix"
      "lib/default.nix"
      "lib/edited-copy.nix"
      "lib/element.nix"
      "lib/facts.nix"
      "lib/flatten.nix"
      "lib/guard-term.nix"
      "lib/guard.nix"
      "lib/identity.nix"
      "lib/instance.nix"
      "lib/is-derivation.nix"
      "lib/is-wrapped-element.nix"
      "lib/module-account.nix"
      "lib/module-fold.nix"
      "lib/namespace.nix"
      "lib/occurrence.nix"
      "lib/path.nix"
      "lib/plain-options.nix"
      "lib/preorder.nix"
      "lib/schema.nix"
      "lib/supplied-class.nix"
      "lib/type-refusals.nix"
      "lib/typed-with.nix"
      "lib/types.nix"
      "lib/walk.nix"
      "flake.nix"
      "default.nix"
    ];
  };

  # And that those labels carry their files' text. The manifest above pins membership and is silent
  # on content: a read that handed every entry one fixed string would satisfy it exactly, and a live
  # `lib.types` sitting in the real library file would pass through every other cell here at exit 0.
  # This is the same shape as the manifest — an exact list, not a count — asked of a token that is
  # genuinely present rather than genuinely absent, so the reads are shown to carry this
  # repository's source and not a constant. A count-preserving swap, one member's bytes replaced by
  # another file's, leaves the manifest cell GREEN and reds this one.
  flake.tests.purity.test-scan-reads-are-live = {
    expr = liveReads;
    expected = [
      "lib/can-take.nix"
      "lib/children.nix"
      "lib/class-functions.nix"
      "lib/class-values.nix"
      "lib/closed-elements.nix"
      "lib/cnf.nix"
      "lib/content-law.nix"
      "lib/cuts.nix"
      "lib/default.nix"
      "lib/facts.nix"
      "lib/guard-term.nix"
      "lib/guard.nix"
      "lib/identity.nix"
      "lib/instance.nix"
      "lib/module-account.nix"
      "lib/module-fold.nix"
      "lib/occurrence.nix"
      "lib/schema.nix"
      "lib/type-refusals.nix"
      "lib/types.nix"
      "flake.nix"
      "default.nix"
    ];
  };

  # The detector has teeth, and it grows them on the real subject: the scan runs over exactly the
  # source list the cell above asserts, with one synthetic entry appended. So the firing is proven by
  # the same call that reports the tree clean, and the expectation states both halves at once — the
  # library contributes nothing and the planted tether contributes precisely this.
  #
  # The expectation is the violation LIST, not merely that one was produced: a detector that fires on
  # the wrong token, or whose `file: 'tok'` message has decayed into something a reader cannot act on
  # off a red CI, is broken in the way that matters and a bare non-emptiness check would pass it. The
  # synthetic entry is never written to disk, and its label is bracketed so it cannot be read as one
  # of the repo-root-relative paths it now sits beside. Its trailing comment names `nixpkgs`, which
  # the strip removes — so this cell also fails if the strip stops running.
  flake.tests.purity.test-detector-catches-injected-violation = {
    expr = scan (
      sources
      ++ [
        {
          name = "<injected>";
          code = stripComments "  foo = lib.types.str; # comment mentioning nixpkgs is stripped";
        }
      ]
    );
    expected = [
      "<injected>: 'lib.'"
      "<injected>: 'lib.types'"
    ];
  };

  # gen's one `builtins.toXML` reading is gen-prelude's `patternOf` (den-hoag-a48xt arm (a)); this
  # library reads a function's pattern through it and calls `toXML` nowhere (den-hoag-gtwxg P8).
  flake.tests.purity.test-the-library-calls-no-toxml = {
    expr = xmlCalls sources;
    expected = 0;
  };

  # And the count reaches a call: the same count over the same sources with one planted library
  # entry is exactly 1, its trailing comment's `toXML` stripped.
  flake.tests.purity.test-the-toxml-count-catches-a-planted-call = {
    expr = xmlCalls (
      sources
      ++ [
        {
          name = "lib/<injected>.nix";
          code = stripComments "  shape = builtins.toXML f; # toXML named in a comment is stripped";
        }
      ]
    );
    expected = 1;
  };

  # ★ THE PREMISE HOLDS OF THE TEXT THAT WAS ACTUALLY SCANNED. This is an absence claim over text
  # read from disk and it is NOT non-vacuous on its own: its expectation is `[ ]`, which an emptied
  # or constant subject satisfies exactly as a sound corpus does — a scan of nothing breaches no
  # premise. What arms it is the subject-pinning asserted over this same `rawSources` read, together
  # with the live control below for the predicate itself; green here means the premise holds of the
  # text those cells pin, and nothing more.
  flake.tests.purity.test-strip-premise-holds = {
    expr = premiseBreaches rawSources;
    expected = [ ];
  };

  # And the predicate is capable of saying no. Its subject is a literal written inside this cell
  # rather than anything on disk, so it is UNSEVERABLE from the tree and establishes exactly that the
  # test discriminates an in-string `#` from an ordinary trailing comment — it says nothing whatever
  # about what the cell above was pointed at, and it is NOT that cell's arming. Both directions ride
  # in one expectation: line 1 must be caught and line 2 must not, so a predicate stuck at either
  # constant reds here. The literal cuts under BOTH strip families in this ecosystem — its `#` is
  # whitespace-preceded, so a comment-start strip cuts there too and the control cannot go dead by
  # being pasted into a repository whose strip is the other one.
  flake.tests.purity.test-strip-premise-scan-is-live = {
    expr = premiseBreaches [
      {
        name = "<in-string-hash>";
        text = ''
          url = "a b # c";
          x = 1; # an ordinary trailing comment
        '';
      }
    ];
    expected = [ "<in-string-hash>:1" ];
  };

  # The declared surface: the files the line-local predicate cannot conclude about. An indented
  # multi-line string block carries string content across line boundaries, where a per-line quote
  # count cannot follow it, so those files are written down rather than trusted in silence. The first
  # file to grow one arrives as a red that has to be READ, exactly as a new library file arrives as a
  # red on a membership manifest.
  flake.tests.purity.test-strip-premise-multiline-strings = {
    expr = map (s: s.name) (lib.filter (s: genPrelude.hasInfix "''" s.text) rawSources);
    expected = [ ];
  };
}
