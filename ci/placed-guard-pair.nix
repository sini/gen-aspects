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
    names: members: child:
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
      facts = aspects.graphFacts cnf tree;
      rel =
        aspects.instancesFor cnf tree
          {
            suppliers.${user}.user = "tux";
            containment = { };
            cuts = { };
          }
          {
            tux = {
              inherit members;
              sources.user = user;
            };
          };
      site = builtins.head facts.includeSitesOf.${builtins.head names};
      numbers =
        module:
        (genMerge.evalModuleTree { } [
          { options.num = genMerge.mkOption { type = genMerge.types.listOf genMerge.types.int; }; }
          module
        ]).config.num;
    in
    {
      inherit (rel.reaches) tux;
      outer = numbers facts.nodeData.${site.target}.nixos;
      fired = builtins.concatMap (v: v.entry.nixos.num) (builtins.attrValues rel.vertices);
      nested = numbers facts.nodeData.${(builtins.head site.sites).target}.nixos;
    };
  guard = aspects.guard (aspects.pred.has "user") part;
in
{
  pair = members: (run [ "a" "b" ] members guard).tux;
  # Each control has just one declaration in its tree, not a slice of the shared tree.
  only =
    name:
    let
      r = run [ name ] [ name ] guard;
    in
    {
      inherit (r) outer fired;
    };
  plain =
    let
      r = run [ "a" "b" ] [ "a" "b" ] part;
    in
    {
      inherit (r) outer nested fired;
    };
}
