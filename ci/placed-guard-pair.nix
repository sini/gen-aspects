{ aspects, genMerge }:
let
  cnf = {
    keySemantics.nixos.category = "class";
    nodeKinds = [ "user" ];
  };
  user = "entity:${builtins.hashString "sha256" "tux"}";
  part = {
    nixos.num = [ 7 ];
  };
  run =
    names: child:
    let
      w = {
        name = "w";
        nixos.num = [ 50 ];
        includes = [ child ];
      };
      tree =
        (genMerge.evalModuleTree { } [
          { options.aspects = (aspects.mkAspectSchema cnf).mkAspectOption { }; }
          {
            aspects = builtins.listToAttrs (
              map (name: {
                inherit name;
                value.includes = [ w ];
              }) names
            );
          }
        ]).config.aspects;
    in
    (aspects.instancesFor cnf tree
      {
        suppliers.${user}.user = "tux";
        containment = { };
      }
      {
        tux = {
          members = names;
          sources.user = user;
        };
      }
    ).reaches.tux;
  guard = aspects.guard (aspects.pred.has "user") part;
in
{
  pair = run [ "a" "b" ] guard;
  only = name: run [ name ] guard;
  plain = run [ "a" "b" ] part;
}
