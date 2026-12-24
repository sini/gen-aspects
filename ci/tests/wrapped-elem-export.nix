# Test: the published `isWrappedElem` agrees with the aspect-element classification it states.
#
# The export IS `lib/facts.nix`'s binding (the one `resolve` refuses a fired-body wrapper by), so
# this cell restates no `_type` set: the wrappers are built by gen-merge's own constructors, and the
# expected column is one boolean per element.
{ aspects, genMerge, ... }:
let
  inherit (aspects) isWrappedElem;
  # Forced only if the predicate reads past `_type`.
  unforced = throw "wrapped-elem-export: isWrappedElem forced a wrapper's content";
in
{
  flake.tests.wrapped-elem-export.test-is-wrapped-elem-classifies-aspect-elements = {
    expr = {
      # The four wrapper records gen-merge builds, every payload field a throw: each reads true
      # with nothing but WHNF and `_type` forced.
      overrideUnforced = isWrappedElem (genMerge.mkOverride unforced unforced);
      ifUnforced = isWrappedElem (genMerge.mkIf unforced unforced);
      mergeUnforced = isWrappedElem (genMerge.mkMerge unforced);
      orderUnforced = isWrappedElem (genMerge.mkOrder unforced unforced);
      # A definition record is a definition builder in gen-merge, NOT a wrapper at this check.
      definition = isWrappedElem (
        genMerge.mkDefinition {
          file = "f";
          value = unforced;
        }
      );
      # Unknown `_type`s, a record with none, a list, a functor.
      unknownTypeFoo = isWrappedElem {
        _type = "foo";
        content = unforced;
      };
      unknownTypeOption = isWrappedElem {
        _type = "option";
        content = unforced;
      };
      untyped = isWrappedElem { content = unforced; };
      list = isWrappedElem [ (genMerge.mkOverride 50 unforced) ];
      functor = isWrappedElem { __functor = _self: x: x; };
    };
    expected = {
      overrideUnforced = true;
      ifUnforced = true;
      mergeUnforced = true;
      orderUnforced = true;
      definition = false;
      unknownTypeFoo = false;
      unknownTypeOption = false;
      untyped = false;
      list = false;
      functor = false;
    };
  };
}
