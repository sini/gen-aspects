# A stub of the framework's door (gen-rules `mkApply`'s contract, lib/apply.nix) over the functions a
# suite writes: `closures.<site>` is a function of coordinates returning aspect content, and `nodes.<site>`
# the door node an aspect writes for it. A function in an `includes` list of what one returns, at any
# depth of inline content, is lowered to a nested door node: its identifier names the outer
# registration, the sources the outer received, its position and the names its pattern writes; its
# condition asks for the first names and those of the second without a default, as the real door's does.
# The closures go back in `scope`. An element `{ writtenAtClassKey = <class>; fn = <function>; }` stands for a
# function written at that class key, which the real door moves into `includes` under that mark.
{
  aspects,
  T,
}:
closures:
let
  t = T.term;
  names = builtins.attrNames;
  patternOf = f: names (builtins.functionArgs f);
  requiredOf =
    f: builtins.filter (n: !(builtins.functionArgs f).${n}) (names (builtins.functionArgs f));
  hasAll = ks: aspects.pred.all (map aspects.pred.has ks);
  unique =
    xs:
    names (
      builtins.listToAttrs (
        map (name: {
          inherit name;
          value = null;
        }) xs
      )
    );
  declaredId =
    site:
    (T.refId {
      declared = {
        inherit site;
        reads = patternOf closures.${site};
      };
    }).right;
  # `out`, the value at `position` of what registration `id` returned.
  lower =
    id: received: position: out:
    if out ? writtenAtClassKey && out ? fn then
      let
        l = lower id received position out.fn;
      in
      l
      // {
        output = l.output // {
          inherit (out) writtenAtClassKey;
        };
      }
    else if builtins.isFunction out then
      let
        reads = patternOf out;
        nested =
          (T.refId {
            nested = {
              outer = id;
              sources = received;
              inherit position reads;
            };
          }).right;
      in
      {
        output = aspects.guard (hasAll (unique (names received ++ requiredOf out))) (t.ref nested);
        captured = [
          {
            name = nested;
            value = out;
          }
        ];
      }
    else if !(out ? includes) then
      {
        output = out;
        captured = [ ];
      }
    else
      let
        kids = builtins.genList (
          i:
          lower id received (
            position
            ++ [
              "includes"
              i
            ]
          ) (builtins.elemAt out.includes i)
        ) (builtins.length out.includes);
      in
      {
        output = out // {
          includes = map (k: k.output) kids;
        };
        captured = builtins.concatMap (k: k.captured) kids;
      };
  ref =
    {
      id,
      context,
      sources,
      captured,
    }:
    let
      r = builtins.fromJSON id;
      rebound = builtins.filter (k: (sources.${k} or null) != r.nested.sources.${k}) (
        names r.nested.sources
      );
      # without the closure, its outer is applied again to recover it
      outer = ref {
        id = r.nested.outer;
        inherit context sources;
        captured = null;
      };
      fn =
        if r ? declared then
          closures.${r.declared.site}
        else if captured != null then
          captured
        else
          outer.right.scope.${id};
      takes = builtins.functionArgs fn;
      lowered = lower id (builtins.intersectAttrs takes sources) [ ] (
        fn (builtins.intersectAttrs takes context)
      );
    in
    if r ? nested && rebound != [ ] then
      {
        left = {
          code = "source-rebound";
          witness = { };
        };
      }
    else
      {
        right = {
          inherit (lowered) output;
          scope = builtins.listToAttrs lowered.captured;
        };
      };
in
{
  inherit ref;
  nodes = builtins.mapAttrs (
    site: f: aspects.guard (hasAll (requiredOf f)) (t.ref (declaredId site))
  ) closures;
}
