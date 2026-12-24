# Test: the published `isWrappedElem` agrees with what a consumer intake expects of it.
#
# The export IS `lib/facts.nix`'s binding (the one `resolve` refuses a fired-body wrapper by), so
# this cell restates no `_type` set: the wrappers are built by gen-merge's own constructors, and the
# expected column is the consumer's reading, one boolean per input.
{ aspects, genMerge, ... }:
let
  inherit (aspects) isWrappedElem;
  # Forced only if the predicate reads past `_type`.
  unforced = throw "wrapped-elem-export: isWrappedElem forced a wrapper's content";
in
{
  flake.tests.wrapped-elem-export.test-is-wrapped-elem-agrees-with-intake = {
    expr = {
      # The four wrapper records gen-merge builds. `override` carries a throwing content: true
      # without forcing it.
      overrideUnforced = isWrappedElem (genMerge.mkOverride 50 unforced);
      ifWrapper = isWrappedElem (genMerge.mkIf true unforced);
      mergeWrapper = isWrappedElem (genMerge.mkMerge [ unforced ]);
      orderWrapper = isWrappedElem (genMerge.mkOrder 500 unforced);
      # A definition record is a definition builder in gen-merge, NOT a wrapper at this check.
      definition = isWrappedElem (
        genMerge.mkDefinition {
          file = "f";
          value = unforced;
        }
      );
      # An unknown `_type`, a record with none, a list, a functor.
      unknownType = isWrappedElem { _type = "option"; };
      untyped = isWrappedElem { content = unforced; };
      list = isWrappedElem [ (genMerge.mkOverride 50 unforced) ];
      functor = isWrappedElem { __functor = _self: x: x; };
    };
    expected = {
      overrideUnforced = true;
      ifWrapper = true;
      mergeWrapper = true;
      orderWrapper = true;
      definition = false;
      unknownType = false;
      untyped = false;
      list = false;
      functor = false;
    };
  };
}
