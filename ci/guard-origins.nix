{ aspects, genMerge }:
let
  cnf = {
    nodeKinds = [ "host" ];
    keySemantics.nixos.category = "class";
  };
  tree =
    providerPrefix: declarations:
    (genMerge.evalModuleTree { } [
      { options.aspects = (aspects.mkAspectSchema cnf).mkAspectOption { inherit providerPrefix; }; }
      { aspects = declarations; }
    ]).config.aspects;
  guard =
    host: mark:
    aspects.guard (aspects.pred.eq [ "host" "name" ] host) {
      nixos.marks = [ mark ];
    };
  source =
    prefix: host: mark:
    (tree prefix { w.includes = [ (guard host mark) ]; }).w;
  facts = declarations: aspects.graphFacts cnf (tree [ ] declarations);
  site = f: key: (builtins.head f.includeSitesOf.${key}).target;
  read =
    declarations: members:
    let
      host = "entity:${builtins.hashString "sha256" "igloo"}";
      rel =
        aspects.instancesFor cnf (tree [ ] declarations)
          {
            suppliers.${host}.host.name = "igloo";
            containment = { };
            cuts = { };
          }
          {
            igloo = {
              inherit members;
              sources.host = host;
            };
          };
    in
    builtins.concatMap (v: v.entry.nixos.marks) (builtins.attrValues rel.vertices);
in
{
  inherit
    source
    guard
    facts
    site
    read
    ;
}
