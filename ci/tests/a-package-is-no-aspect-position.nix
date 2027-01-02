# A PACKAGE IS NO ASPECT POSITION. An author may set an option that an aspect module declares to a package, which holds
# itself (`out`). The graph carries such a value whole, and an option type too. An aspect at a declared option is still
# found and judged, alone and beside a package.
{
  aspects,
  genMerge,
  lib,
  mkSchemaEval,
  ...
}:
let
  inherit
    (import ../fixtures/unopened-keys.nix {
      inherit aspects genMerge mkSchemaEval;
    })
    boom
    breaks
    fleet
    guard
    m
    pred
    ;
  t = genMerge.types;
  cnf.keySemantics.T.category = "class";
  aspect = aspects.aspectType cnf;
  option = type: genMerge.mkOption { inherit type; };
  orNull =
    type:
    genMerge.mkOption {
      type = t.nullOr type;
      default = null;
    };
  pkg = derivation {
    name = "pkg";
    system = "x86_64-linux";
    builder = "/bin/sh";
  };
  # the shape of `lib.toDerivation`: no `drvPath`, and `out` stands before `type`
  stored = {
    type = "derivation";
    name = "stored";
    outPath = "/stored";
    outputs = [ "out" ];
    out = stored;
  };
  # the shape of a package of nixpkgs: a `meta`, in `out` too
  described = pkg // {
    meta.description = "a package";
    out = described;
    all = [ described ];
  };
  # a package that can't be built: its name and its `type` are there, and the rest throws
  unbuildable = {
    type = "derivation";
    name = "unbuildable";
    outPath = boom;
    drvPath = boom;
    out = boom;
  };
  # h1 lists `us`, h2 another aspect; `box` is the option
  treeOf =
    {
      type ? t.raw,
      options ? { },
      us ? _: { },
      beside ? _: { },
      over ? { },
      # `us` is the aspect as it stands, no part of one
      whole ? false,
    }:
    fleet {
      over = {
        aspectModules = [
          {
            options = {
              box = orNull type;
              pkg = orNull lib.types.package;
            }
            // options;
          }
        ];
      }
      // over;
      beside =
        a:
        {
          part.inner = m "inner";
          us = if whole then us a else m "us" // us a;
        }
        // beside a;
    };
  hosts = o: removeAttrs (treeOf o).answers [ "h3" ];
  served = {
    h1 = [ "us" ];
    h2 = [ "other" ];
  };
  refused = served // {
    h1 = "refused";
  };
  values = {
    plain.box = pkg;
    fromAStorePath.box = stored;
    withAMeta.box = described;
    whenTrue.box = genMerge.mkIf true pkg;
    forced.box = genMerge.mkForce pkg;
    byDefault.box = genMerge.mkDefault pkg;
    inAList.box = [ pkg ];
    byName.box = {
      name = pkg;
      other = pkg;
    };
    inANamedSet.box = {
      name = "tools";
      package = pkg;
    };
    asMeta.meta = pkg;
    inMeta.meta.pkg = pkg;
    anOptionType.box = lib.types.str;
    anOptionTypeOfAnother.box = lib.types.nullOr lib.types.str;
  };
  each = v: builtins.mapAttrs (_: _: v);
  # every kind of type that can hold an aspect, with a value that holds `x`
  holders = x: {
    itself = {
      type = aspect;
      box = _: x;
    };
    either = {
      type = t.either t.str aspect;
      box = _: x;
    };
    submodule = {
      type = aspects.aspectSubmodule cnf;
      box = _: x;
    };
    inASubmodule = {
      type = t.submodule {
        options.name = option t.str;
        options.inner = option aspect;
      };
      box = _: {
        name = "w";
        inner = x;
      };
    };
    named = {
      type = t.attrsOf aspect;
      box = _: {
        name = m "n";
        inner = x;
      };
    };
    raw = {
      part = x;
      box = a: a.part.inner;
    };
    rawNamed = {
      part = x;
      box = a: {
        name = "w";
        inner = a.part.inner;
      };
    };
    rawNamedWithAPackage = {
      part = x;
      box = a: {
        name = "w";
        before = pkg;
        inner = a.part.inner;
        package = pkg;
      };
    };
  };
  judged =
    besides: bad:
    builtins.mapAttrs (
      _: h:
      hosts {
        type = h.type or t.raw;
        us = a: { box = h.box a; } // besides;
        beside = _: if h ? part then { part.inner = h.part; } else { };
      }
    ) (holders (m "x" // bad));
in
{
  flake.tests.a-package-is-no-aspect-position = {
    test-a-package-in-a-declared-option-is-served = {
      expr = builtins.mapAttrs (_: us: hosts { us = _: us; }) values;
      expected = each served values;
    };

    test-under-closed-keys-too = {
      expr =
        let
          under =
            over:
            builtins.mapAttrs (
              _: us:
              (treeOf {
                inherit over;
                us = _: us;
                beside = _: { part = m "part"; };
              }).answers
            ) values;
        in
        {
          closed = under {
            closedKeys = true;
            freeformKeys = [ "good" ];
          };
          recursive = under {
            closedKeys = true;
            recursiveClosed = true;
            freeformKeys = [ "good" ];
          };
        };
      expected = {
        closed = each (served // { h3 = [ "ed/good" ]; }) values;
        recursive = each (served // { h3 = [ "ed/good" ]; }) values;
      };
    };

    test-the-default-of-an-option-may-be-a-package = {
      expr = hosts {
        options.tool = genMerge.mkOption {
          type = lib.types.package;
          default = pkg;
        };
      };
      expected = served;
    };

    # No reader of the tree calls it a node. A named set that holds one is a node as ever.
    test-a-package-is-in-no-view-of-the-tree = {
      expr =
        let
          tree = treeOf { us = _: values.plain; };
          # its `out` has no `meta`, so that who enters it comes to an end
          described = treeOf {
            us = _: {
              box = pkg // {
                meta.description = "a package";
              };
            };
          };
          named = treeOf { us = _: values.inANamedSet; };
        in
        {
          inherit (tree.facts) nodes;
          flat = builtins.attrNames (aspects.flatten tree.values);
          children = aspects.childrenOf tree.cnf tree.values [ "us" ];
          withAMeta = described.facts.nodes;
          inANamedSet = named.facts.nodes;
        };
      expected = rec {
        nodes = [
          "ed"
          "ed/good"
          "other"
          "part"
          "part/inner"
          "us"
        ];
        flat = nodes;
        children = [ ];
        withAMeta = nodes;
        inANamedSet = nodes ++ [ "us/box" ];
      };
    };

    test-an-aspect-at-a-declared-option-is-judged = {
      expr = {
        alone = builtins.mapAttrs (_: judged { }) breaks;
        besideAPackage = builtins.mapAttrs (_: judged { inherit pkg; }) breaks;
        sound = judged { } { };
        soundBesideAPackage = judged { inherit pkg; } { };
      };
      expected = {
        alone = each (each refused (holders null)) breaks;
        besideAPackage = each (each refused (holders null)) breaks;
        sound = each served (holders null);
        soundBesideAPackage = each served (holders null);
      };
    };

    # `type` is read where `outPath` stands beside it, and never of an aspect. Where it throws, the set is asked for its keys
    # as any named set is, and the key refuses who uses the aspect.
    test-a-key-named-type-is-a-key = {
      expr = {
        nested =
          (treeOf {
            us = _: {
              kid = m "kid" // {
                type = m "type";
                outPath = m "out";
              };
            };
          }).facts.nodes;
        nestedBroken = hosts {
          us = _: {
            kid = m "kid" // {
              type = m "type" // breaks.typo;
              outPath = m "out";
            };
          };
        };
        throws = hosts {
          us = _: {
            box = {
              name = "n";
              outPath = "x";
              type = boom;
            };
          };
        };
        anAspectThatSaysDerivation = hosts {
          beside = _: { part.inner = m "inner" // breaks.typo; };
          us = a: {
            box = a.part.inner // {
              outPath = "x";
              type = "derivation";
            };
          };
        };
      };
      expected = {
        nested = [
          "ed"
          "ed/good"
          "other"
          "part"
          "part/inner"
          "us"
          "us/kid"
          "us/kid/outPath"
          "us/kid/type"
        ];
        nestedBroken = refused;
        throws = refused;
        anAspectThatSaysDerivation = refused;
      };
    };

    # Only a derivation by ADR-0034's term is carried whole: with no `outPath`, a set that says `type = "derivation"` is
    # searched. So is an option type that the aspect type stamped, and a set with any other `_type`.
    test-what-only-looks-like-one-is-searched =
      let
        box =
          bad: value:
          hosts {
            beside = _: { part.inner = m "inner" // bad; };
            us = a: { box = value a.part.inner; };
          };
        forms = {
          noOutPath = inner: {
            type = "derivation";
            name = "n";
            inherit inner;
          };
          anotherTag = inner: {
            _type = "other";
            name = "n";
            inherit inner;
          };
          stampedOptionType = inner: inner // { _type = "option-type"; };
        };
      in
      {
        expr = {
          broken = builtins.mapAttrs (_: bad: builtins.mapAttrs (_: box bad) forms) breaks;
          sound = builtins.mapAttrs (_: box { }) forms;
        };
        expected = {
          broken = each (each refused forms) breaks;
          sound = each served forms;
        };
      };

    # The body of a guard takes no package; a definition of its own beside the guard does.
    test-a-package-beside-a-guard-is-served = {
      expr =
        builtins.mapAttrs
          (
            _: us:
            hosts {
              whole = true;
              us = _: us;
            }
          )
          {
            beside = genMerge.mkMerge [
              (guard (pred.has "host") (m "guarded"))
              { box = pkg; }
            ];
            inTheBody = guard (pred.has "host") { box = pkg; };
          };
      expected = {
        beside = served;
        inTheBody = {
          h1 = "refused";
          h2 = [ "other" ];
        };
      };
    };

    # An option's value is its reader's alone, and a package that can't be built is such a value: unread it refuses nobody.
    test-a-package-that-throws-is-its-readers-alone =
      let
        under =
          over: us:
          treeOf {
            inherit over us;
            beside = _: { part = m "part"; };
          };
        gates = {
          open = { };
          closed = {
            closedKeys = true;
            freeformKeys = [ "good" ];
          };
          recursive = {
            closedKeys = true;
            recursiveClosed = true;
            freeformKeys = [ "good" ];
          };
        };
        # what a host makes of the class of an aspect
        marks =
          tree: name:
          let
            r = builtins.tryEval (
              let
                c =
                  (genMerge.evalModuleTree { } [
                    { options.marks = option (t.listOf t.str); }
                    tree.values.${name}.T
                  ]).config.marks;
              in
              builtins.deepSeq c c
            );
          in
          if r.success then r.value else "refused";
        both = tree: {
          answers = removeAttrs tree.answers [ "h3" ];
          us = marks tree "us";
          other = marks tree "other";
        };
      in
      {
        expr = builtins.mapAttrs (_: over: {
          unread = both (
            under over (_: {
              box = unbuildable;
            })
          );
          read = both (
            under over (a: {
              box = unbuildable;
              T.marks = [ a.us.box.outPath ];
            })
          );
        }) gates;
        expected = each {
          unread = {
            answers = served;
            us = [ "us" ];
            other = [ "other" ];
          };
          read = {
            answers = served;
            us = "refused";
            other = [ "other" ];
          };
        } gates;
      };

    # What an edit puts into a package is data of the package: nobody is told that an aspect there is broken, whether its
    # name stands before `out` or after it.
    test-present-limit-an-aspect-inside-a-package-is-not-judged = {
      expr = builtins.mapAttrs (
        _: bad:
        builtins.mapAttrs
          (
            _: put:
            hosts {
              beside = _: { part.inner = m "inner" // bad; };
              us = a: { box = pkg // put a.part.inner; };
            }
          )
          {
            inner = inner: { inherit inner; };
            zinner = zinner: { inherit zinner; };
          }
      ) breaks;
      expected = each {
        inner = served;
        zinner = served;
      } breaks;
    };
  };
}
