# dvxa3 E04c3. A lookup and a hold of the same identity share E,
# but only the lookup lets the guest's own users reach its nested EU.
{
  aspects,
  genIdentity,
  mkSchemaEval,
  ...
}:
let
  q = import ../lookup-map.nix { inherit aspects genIdentity mkSchemaEval; };
  co = {
    roots = [
      "dev"
      "g"
    ];
    direct.E = [ "dev" ];
    nested = [ ];
  };
  guest = {
    roots = [ "g" ];
    direct = {
      E = [ "dev" ];
      EU = [ "dev,gu" ];
      GU = [ "g,gu" ];
      HU = [ "h1,gu" ];
    };
    nested = [ "dev,gu" ];
  };
  branch = e: u: {
    roots = [ e ];
    direct = {
      E = [ e ];
      EU = [ "${e},${u}" ];
    };
    nested = [ "${e},${u}" ];
  };
  refused = x: !(builtins.tryEval (builtins.deepSeq x true)).success;
in
{
  flake.tests.lookup-map = {
    test-roles-are-local-to-each-receiver = {
      expr = q.roles;
      expected = {
        inherit guest co;
        agree = co;
        only = co // {
          roots = [ ];
        };
        devOnly = branch "dev" "u1";
        unrelated = branch "prod" "s2";
      };
    };
    test-inherited-and-mutual-bindings-keep-the-declared-roles = {
      expr = { inherit (q) inherited cycle; };
      expected = {
        inherited = { inherit guest; };
        cycle = { inherit guest co; };
      };
    };
    test-reverse-edge-cannot-remove-the-held-ancestor = {
      expr = [
        q.reverse.co
        q.independent.co
        q.double.guest
      ];
      expected = [
        co
        co
        co
      ];
    };
    test-absence-does-not-create-a-direct-lookup = {
      expr = q.single.guest;
      expected = guest // {
        direct = removeAttrs guest.direct [ "E" ];
        nested = [ ];
      };
    };
    test-lookup-refusals-are-catchable = {
      expr = map refused [
        q.malformed
        q.conflict
        q.clash
        q.roles
      ];
      expected = [
        true
        true
        true
        false
      ];
    };
  };
}
