# Positive controls paired with the error-plane diagnostics for den-hoag-20yyg and den-hoag-gxh0f:
# 1. The same module-function body under a DECLARED namespace class key (`keySemantics.extra`) is
#    served cleanly (paired with `test-undeclared-namespace-class-key-names-key-and-declaration`).
# 2. A stub door returning a valid nested registration id within `maxIdLength` (<= 8192 bytes)
#    fires and delivers its nested output (paired with `test-door-overlength-nested-id-names-nest-depth`
#    and `test-door-ninth-nested-function-names-depth-8`).
{
  aspects,
  genAlgebra,
  genIdentity,
  mkSchemaEval,
  ...
}:
let
  T = genAlgebra.term genIdentity.hashIdentity;
  t = T.term;
  src = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
  rid =
    (T.refId {
      declared = {
        site = "a";
        reads = [ "thimble" ];
      };
    }).right;
  nid =
    (T.refId {
      nested = {
        outer = rid;
        sources.thimble = src "p";
        position = [
          "includes"
          0
        ];
        reads = [ ];
      };
    }).right;
in
{
  flake.tests.diagnostics-20yyg-gxh0f = {
    test-control-declared-namespace-class-key-serves-module-function = {
      expr =
        let
          eval = mkSchemaEval {
            keySemantics = {
              nixos.category = "class";
              extra.category = "class";
            };
            modules = [
              {
                config.aspects.foo.bar.extra = { osConfig, ... }: { value = osConfig.marker; };
              }
            ];
          };
        in
        builtins.isAttrs eval.config.aspects.foo.bar.extra;
      expected = true;
    };

    test-control-valid-nested-stub-door-within-length-limit-fires = {
      expr =
        let
          dn = aspects.guard (aspects.pred.has "thimble") (t.ref rid);
          door =
            { id, ... }:
            if id == rid then
              {
                right = {
                  output.includes = [ (aspects.guard aspects.pred.always (t.ref nid)) ];
                  scope.${nid} = { };
                };
              }
            else
              {
                right = {
                  output.description = "nested-ok";
                  scope = { };
                };
              };
          entry =
            (aspects.instanceOf { ref = door; } { } {
              aspect = "x";
              context.thimble = "p";
              sources.thimble = src "p";
            } dn).entry;
        in
        (builtins.head entry.includes).description;
      expected = "nested-ok";
    };
  };
}
