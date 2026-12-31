{
  aspects,
  genIdentity,
  mkSchemaEval,
  ...
}:
let
  cnf = {
    nodeKinds = [ "host" ];
    keySemantics.nixos.category = "class";
  };
  source = genIdentity.hashIdentity "entity" [ "name" ] (_: "igloo");
  original = aspects.guard (aspects.pred.has "host") {
    nixos.x = 1;
    sub = aspects.guard (aspects.pred.has "host") { nixos.z = 1; };
  };
  read =
    placement: body:
    let
      tree =
        (mkSchemaEval (
          cnf
          // {
            modules = [
              { config.aspects.g = original; }
              (
                { config, ... }:
                let
                  copy = config.aspects.g // {
                    inherit body;
                  };
                in
                {
                  config.aspects =
                    {
                      direct.h = copy;
                      nested.h.sub = copy;
                      carrier.h = copy;
                      target = {
                        h.includes = [ "d" ];
                        d = copy;
                      };
                      # A stamped by-value include names g. Remove the stamp to declare a guard here.
                      placed.h.includes = [
                        (removeAttrs copy [
                          "meta"
                          "name"
                        ])
                      ];
                      reference.h.includes = [ copy ];
                      unread = {
                        h.includes = [ "g" ];
                        d = copy;
                      };
                      oldLocation = {
                        h.includes = [ "g" ];
                        d = copy // {
                          meta.loc = throw "old location demanded";
                        };
                      };
                      unchanged.h = config.aspects.g // { };
                      rebuilt.h = aspects.guard config.aspects.g.condition body;
                      lone.h = original;
                    }
                    .${placement};
                }
              )
            ]
            ++ (
              if placement == "carrier" then [ { config.aspects.h.description = "another definition"; } ] else [ ]
            );
          }
        )).config.aspects;
      r =
        aspects.instancesFor cnf tree
          {
            suppliers.${source}.host.name = "igloo";
            containment = { };
            cuts = { };
          }
          {
            igloo = {
              members = [ (if placement == "nested" then "h/sub" else "h") ];
              sources.host = source;
            };
          };
    in
    if placement == "rebuilt" then
      r.vertices.${builtins.head r.reaches.igloo.h}.entry.description
    else
      builtins.attrValues r.instantiates;
in
{
  inherit read;
  bodies = {
    set = {
      nixos.y = 2;
    };
    function = _: { };
    list = [ ];
    nullValue = null;
  };
  places = [
    "direct"
    "nested"
    "carrier"
    "target"
    "placed"
  ];
}
