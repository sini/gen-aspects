# dvxa3 E04c3. Compare the same vertex read at receivers holding
# environment independently or using it only for a direct argument.
{
  aspects,
  genIdentity,
  mkSchemaEval,
  ...
}:
let
  src = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
  cnf = {
    keySemantics.classOne.category = "class";
    nodeKinds = {
      host = true;
      guest = true;
      user = true;
      environment = true;
    };
  };
  guard =
    keys: includes:
    aspects.guard (aspects.pred.all (map aspects.pred.has keys)) {
      inherit includes;
      classOne.marks = [ "read" ];
    };
  tree =
    (mkSchemaEval (
      cnf
      // {
        modules = [
          {
            config.aspects = {
              E = guard [ "environment" ] [ "EU" ];
              EU = guard [ "environment" "user" ] [ ];
              GU = guard [ "guest" "user" ] [ ];
              HU = guard [ "host" "user" ] [ ];
            };
          }
        ];
      }
    )).config.aspects;
  entity = parent: key: n: {
    inherit parent key;
    identity = src n;
    marked = false;
    bindings = { };
  };
  env.environment = src "dev";
  held = {
    host = src "h1";
    guest = src "g";
  };
  members = [
    "E"
    "EU"
    "GU"
    "HU"
  ];
  run =
    variant: nodes:
    let
      containment = {
        h1 = entity null "host" "h1" // {
          bindings = if variant == "inherit" then env else { };
        };
        g = entity "h1" "guest" "g" // {
          bindings =
            if
              builtins.elem variant [
                "direct"
                "cycle"
              ]
            then
              env
            else
              { };
        };
        gu = entity "g" "user" "gu";
        dev = entity null "environment" "dev" // {
          bindings =
            if
              builtins.elem variant [
                "reverse"
                "cycle"
              ]
            then
              { guest = src "g"; }
            else
              { };
        };
        u1 = entity "dev" "user" "u1";
        prod = entity null "environment" "prod";
        s2 = entity "prod" "user" "s2";
      };
      suppliers = builtins.listToAttrs (
        map (v: {
          name = v.identity;
          value.${v.key} = v.identity;
        }) (builtins.attrValues containment)
      );
      r = aspects.instancesFor cnf tree {
        inherit containment suppliers;
        cuts = { };
      } (builtins.mapAttrs (_: v: v // { inherit members; }) nodes);
      names = builtins.listToAttrs (
        map (n: {
          name = src n;
          value = n;
        }) (builtins.attrNames containment)
      );
      show =
        id:
        builtins.concatStringsSep "," (map (s: names.${s}) (builtins.attrValues r.vertices.${id}.formals));
      face = n: edges: {
        roots = r.innermost.${n};
        direct = builtins.mapAttrs (_: map show) edges;
        nested = builtins.concatMap (e: map show (r.nestedAt.${n}.${e}.EU or [ ])) (edges.E or [ ]);
      };
    in
    builtins.mapAttrs face r.reaches;
  co.sources = held // env;
  guest = {
    sources = held;
    lookup = env;
  };
  controls = {
    devOnly.sources = env;
    unrelated.sources.environment = src "prod";
  };
in
{
  single = run "direct" { guest.sources = held; };
  double = run "direct" { guest = co; };
  roles = run "direct" (
    controls
    // {
      inherit guest co;
      agree = co // {
        lookup = env;
      };
      only = {
        sources = { };
        lookup = env;
      };
    }
  );
  inherited = run "inherit" { inherit guest; };
  reverse = run "reverse" (controls // { inherit co; });
  cycle = run "cycle" { inherit guest co; };
  independent = run "independent" { inherit co; };
  conflict = run "direct" {
    guest = co // {
      lookup.environment = src "prod";
    };
  };
  clash = run "direct" {
    guest = guest // {
      lookup.environment = src "prod";
    };
  };
  malformed = run "direct" {
    guest = guest // {
      lookup = [ ];
    };
  };
}
