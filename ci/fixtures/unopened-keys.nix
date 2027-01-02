# An aspect `ed` with a key that does not open, and who uses it: `h1` in the way a row names, `h2` lists `other`, `h3`
# lists `ed/good`, a sound nested aspect beside the broken key.
{
  aspects,
  genMerge,
  mkSchemaEval,
}:
let
  inherit (aspects) guard pred;
  m = x: { T.marks = [ x ]; };
  boom = throw "MINE";
  breaks = {
    typo.Tt.marks = [ "IMPORTANT" ];
    throws.kid = boom;
    throwsLower.kid = m "kid" // {
      low = boom;
    };
    condition.kid = genMerge.mkIf boom (m "kid");
  };
  source = n: "entity:${builtins.hashString "sha256" n}";
  bare =
    v:
    removeAttrs v [
      "key"
      "id_hash"
      "meta"
    ];
  mended =
    v:
    removeAttrs v [
      "Tt"
      "kid"
    ];
  fleet =
    {
      bad ? { },
      # the aspects written beside `ed`, from the tree's own
      beside ? (_: { }),
      defs ? [ ],
      over ? { },
      # what h1 cuts
      cuts ? { },
      at ? { },
    }:
    let
      cnf = {
        nodeKinds = {
          host = true;
          user = true;
        };
      }
      // over
      // {
        keySemantics = {
          T.category = "class";
        }
        // over.keySemantics or { };
      };
      values =
        (mkSchemaEval (
          cnf
          // {
            fixtureKeySemantics = { };
            modules = [
              {
                aspects.other = m "other";
                aspects.ed =
                  m "ed"
                  // bad
                  // {
                    good = m "good";
                  };
              }
              ({ config, ... }: { aspects = beside config.aspects; })
            ]
            ++ map (aspects: { inherit aspects; }) defs;
          }
        )).config.aspects;
      facts = aspects.projectionFacts cnf values;
      members = {
        h1 = [ "us" ];
        h2 = [ "other" ];
        h3 = [ "ed/good" ];
      }
      // at;
      hostOf = n: builtins.head (builtins.filter builtins.isString (builtins.split "/" n));
      relation =
        aspects.instancesFor cnf values
          {
            cuts = if cuts == { } then { } else { h1 = cuts; };
            suppliers = builtins.listToAttrs (
              map (n: {
                name = source n;
                value.${if n == hostOf n then "host" else "user"}.name = n;
              }) (builtins.attrNames members)
            );
            containment = { };
          }
          (
            builtins.mapAttrs (n: ms: {
              members = ms;
              sources = {
                host = source (hostOf n);
              }
              // (if n == hostOf n then { } else { user = source n; });
            }) members
          );
      # what reaches a receiver, by the sites that delivery reads: an aspect's id, and content written in place
      reached =
        n:
        let
          row = relation.byNode.${n};
          byId =
            id:
            if aspects.isGuardLeaf facts.nodeData.${id} then
              builtins.concatMap (
                iid: if builtins.elem id row.instantiates.${iid} then [ id ] ++ under row.sites.${iid} else [ ]
              ) (builtins.attrNames row.instantiates)
            else
              [ id ] ++ under (row.supplied.${id}.sites or facts.includeSitesOf.${id});
          under = builtins.concatMap (
            s:
            if s.kind == "local" then
              byId s.target
            else if s.kind == "content" then
              [ "content" ] ++ under s.sites
            else
              [ ]
          );
        in
        builtins.deepSeq row.reaches (builtins.concatMap byId members.${n});
    in
    {
      inherit
        cnf
        values
        facts
        relation
        reached
        ;
      answers = builtins.mapAttrs (
        n: _:
        let
          r = builtins.tryEval (builtins.deepSeq (reached n) (reached n));
        in
        if r.success then r.value else "refused"
      ) members;
    };
  us = include: {
    beside = a: {
      us = m "us" // {
        includes = [ (include a) ];
      };
    };
  };
  onHost = guard (pred.has "host");
  # `ed` comes to h1 in each way there is
  ways = {
    listed.at.h1 = [ "ed" ];
    byName = us (_: "ed");
    byRef = us (_: aspects.keyRef { path = "ed"; });
    byValue = us (a: a.ed);
    byAnother = {
      beside = _: {
        us = m "us" // {
          includes = [ "mid" ];
        };
        mid = m "mid" // {
          includes = [ "ed" ];
        };
      };
    };
    edited = us (a: a.ed // m "new");
    copied = us (a: bare a.ed);
    renamed = us (a: m "in" // { includes = [ (bare a.ed // { name = "another"; }) ]; });
    inContent = us (_: m "in" // { includes = [ "ed" ]; });
    asAlias = {
      beside = a: {
        us = m "us" // {
          alias = a.ed;
        };
      };
      at.h1 = [ "us/alias" ];
    };
    ownerOfTheAlias.beside = a: {
      us = m "us" // {
        alias = a.ed;
      };
    };
    guarded.beside = _: { us = onHost (m "us" // { includes = [ "ed" ]; }); };
    guardInPlace = us (_: onHost { includes = [ "ed" ]; });
    byModuleFunction.beside = _: {
      us = { lib, ... }: m "us" // { includes = [ "ed" ]; };
    };
  };
in
{
  inherit
    bare
    boom
    breaks
    fleet
    m
    mended
    onHost
    us
    ways
    ;
  inherit guard pred;
}
