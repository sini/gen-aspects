{ aspects, mkSchemaEval }:
let
  source = n: "entity:${builtins.hashString "sha256" n}";
  mark = name: { classOne.marks = [ name ]; };
  fired =
    name: includes: aspects.guard (aspects.pred.has "host") (mark name // { inherit includes; });
  run =
    {
      members,
      cut ? false,
      # what scopes cut, which needs no cut key
      cuts ? { },
      withPeer ? false,
      includeSites ? false,
      change ? "nested",
    }:
    let
      cnf = {
        nodeKinds.host = true;
        keySemantics = {
          classOne.category = "class";
        }
        // (if cut then { without.category = "cut"; } else { });
      };
      values =
        (mkSchemaEval {
          inherit (cnf) keySemantics nodeKinds;
          fixtureKeySemantics = { };
          modules = [
            (
              { config, ... }:
              let
                a = config.aspects;
                edited = a.role // mark "new";
                # content written anew in the list of an element of the copy's list, which has a name or not
                parts = builtins.elem change [
                  "inline-in-named"
                  "inline-in-unnamed"
                  "function-in-named"
                  "function-in-unnamed"
                  "list-in-element"
                  "cuts-in-element"
                ];
                added =
                  if change == "list-in-element" then
                    "extra"
                  else if builtins.substring 0 8 change == "function" then
                    (_: mark "inline-fn")
                  else
                    mark "inline";
                copy =
                  if change == "visible" then
                    a.role // { includes = [ a.extra ]; }
                  else if change == "inline" then
                    a.role // { includes = [ (mark "inline") ]; }
                  else if change == "function" then
                    a.role // { includes = [ (_: mark "inline-fn") ]; }
                  else if parts then
                    a.role
                    // {
                      includes = map (
                        e:
                        if change == "cuts-in-element" then
                          e // { without = [ "leaf" ]; }
                        else
                          e // { includes = e.includes ++ [ added ]; }
                      ) a.role.includes;
                    }
                  else if change == "poison" then
                    a.role // { includes = throw "losing list"; }
                  else if change == "keys" then
                    a.role // { extra = throw "class value must stay unread"; }
                  else if change == "class" then
                    edited
                  else if change == "cuts" then
                    a.role // { without = [ "leaf" ]; }
                  else
                    edited // { includes = [ (a.leaf // { includes = [ a.extra ]; }) ]; };
              in
              {
                aspects = {
                  extra = fired "extra" [ ];
                  leaf = mark "leaf";
                  role = mark "role" // {
                    includes =
                      if parts then
                        [
                          (
                            mark "part"
                            // {
                              ${if builtins.match ".*-unnamed" change == null then "name" else null} = "part";
                              includes = [ "leaf" ];
                            }
                          )
                        ]
                      else
                        [ "leaf" ];
                  };
                  left.includes = [ edited ];
                  box.includes = [ copy ];
                  # one whose cut stops the copy, and one whose cut stops another aspect
                  ${if cut then "stops" else null} = {
                    includes = [ "box" ];
                    without = [ "role" ];
                  };
                  ${if cut then "passes" else null} = {
                    includes = [ "box" ];
                    without = [ "extra" ];
                  };
                  pair.includes = [
                    a.role
                    copy
                  ];
                  wrap = fired "wrap" [
                    (
                      if
                        builtins.elem change [
                          "nested"
                          "visible"
                          "class"
                        ]
                      then
                        copy
                      else
                        edited
                    )
                  ];
                  wrapLeaf = fired "wrapLeaf" [ (a.leaf // mark "edited-leaf") ];
                  other = fired "other" [ (a.role // mark "other") ];
                  late = fired "late" [ "other" ];
                  via.includes = [ "wrap" ];
                  directFirst = fired "direct-first" [
                    "other"
                    "via"
                  ];
                  exitFirst = fired "exit-first" [
                    "via"
                    "other"
                  ];
                  nested = fired "nested" [ { includes = [ edited ]; } ];
                };
              }
            )
          ];
        }).config.aspects;
      rowOf = n: ms: {
        members = ms;
        sources.host = source n;
      };
      relation =
        aspects.instancesFor cnf values
          {
            suppliers = {
              ${source "main"}.host = "main";
              ${source "peer"}.host = "peer";
            };
            containment = { };
            inherit cuts;
          }
          (
            { main = rowOf "main" members; } // (if withPeer then { peer = rowOf "peer" [ "role" ]; } else { })
          );
      inspect = row: {
        fired = builtins.sort builtins.lessThan (map builtins.head (builtins.attrValues row.instantiates));
        supplied = builtins.mapAttrs (
          _: p:
          {
            inherit (p) pos;
            holder =
              if row.instantiates ? ${p.holder} then builtins.head row.instantiates.${p.holder} else p.holder;
          }
          // (if includeSites then { inherit (p) sites; } else { })
        ) row.supplied;
      };
    in
    builtins.mapAttrs (_: inspect) relation.byNode;
in
{
  inherit run;
}
