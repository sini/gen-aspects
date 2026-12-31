# Compare sources without demanding the supplied values. Renaming the two
# containment identifiers reverses their order but preserves their identities.
{ aspects, genIdentity }:
let
  entity = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
  arg = n: genIdentity.hashIdentity "binding" [ "name" ] (_: n);
  coordinate = id: parent: key: env: {
    identity = entity id;
    inherit key parent;
    marked = false;
    bindings = if env == null then { } else { env = arg env; };
  };
  run =
    key: shape: choice:
    let
      ann = if shape == "renamed" then "zz-ann" else "ann";
      g = if shape == "renamed" then "aa-g" else "g";
      top = if shape == "roots" || shape == "disjoint" then null else "h";
      parent =
        if shape == "chain" then
          ann
        else if shape == "deep" then
          "bridge"
        else
          top;
      source =
        if shape == "agree" then
          "ann"
        else if shape == "inherit" || shape == "disjoint" then
          null
        else
          "g";
      containment = {
        ${ann} = coordinate "ann" top "user" "ann";
        ${g} = coordinate "g" parent key source;
      }
      // (if top == null then { } else { h = coordinate "h" null "host" "h"; })
      // (if shape == "deep" then { bridge = coordinate "bridge" "h" "bridge" null; } else { })
      // (if shape == "three" then { other = coordinate "other" "h" "other" "ann"; } else { });
      held = [
        ann
      ]
      ++ (if shape == "alone" then [ ] else [ g ])
      ++ (if shape == "three" then [ "other" ] else [ ]);
      sources =
        builtins.listToAttrs (
          map (name: {
            name = containment.${name}.key;
            value = containment.${name}.identity;
          }) held
        )
        // (if choice == null then { } else { env = arg choice; });
      suppliers = builtins.listToAttrs (
        map (v: {
          name = v.identity;
          value.${v.key} = throw "forced entity";
        }) (builtins.attrValues containment)
        ++
          map
            (n: {
              name = arg n;
              value.env = if shape == "equal-values" then "same" else throw "forced env";
            })
            [
              "ann"
              "g"
              "h"
            ]
      );
      relation =
        aspects.instancesFor { } { }
          {
            inherit containment suppliers;
            cuts = { };
          }
          {
            a = {
              members = [ ];
              inherit sources;
            };
          };
    in
    if shape == "poison" then suppliers.${arg "ann"}.env else relation.innermost.a;
  conflicts = key: {
    ann = run key "siblings" "ann";
    sibling = run key "siblings" "g";
    renamed = run key "renamed" "ann";
    roots = run key "roots" "ann";
    deep = run key "deep" "g";
    shallow = run key "deep" "ann";
    three = run key "three" "ann";
    inherited = run key "inherit" "ann";
    stale = run key "chain" "ann";
    equal-values = run key "equal-values" "ann";
  };
in
{
  inherit run;
  refused = builtins.listToAttrs (
    builtins.concatMap
      (
        key:
        let
          rows = conflicts key;
        in
        map (name: {
          name = "test-node-conflict-${key}-${name}";
          value = rows.${name};
        }) (builtins.attrNames rows)
      )
      [
        "agpu"
        "zgpu"
      ]
  );
}
