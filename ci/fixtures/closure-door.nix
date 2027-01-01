# A stub of the framework's door (gen-rules `mkApply`'s contract, lib/apply.nix) over the functions a
# suite writes: `closures.<site>` is a function of coordinates returning aspect content, and `nodes.<site>`
# the door node an aspect writes for it. A function in an `includes` list of what one returns, at any
# depth of inline content, is lowered to a nested door node: its identifier names the outer
# registration, the sources the outer received, its position and the names its pattern writes; its
# condition asks for the first names and those of the second without a default, as the real door's does.
# The closures go back in `scope`. An element `{ writtenAtClassKey = <class>; fn = <function>; }` stands for a
# function written at that class key, which the real door moves into `includes` under that mark: a function
# of its coordinates (every formal but `config`) that returns the class value, a module over the rest. The real door says
# `writtenAlone` of one whose definition writes no list.
{
  aspects,
  T,
  nestedKeys ? [ ],
}:
written:
let
  closures = builtins.mapAttrs (
    _: f: if f ? writtenAtClassKey then moved f.writtenAtClassKey f.fn else f
  ) written;
  t = T.term;
  names = builtins.attrNames;
  argsOf = f: f.__functionArgs or (builtins.functionArgs f);
  patternOf = f: names (argsOf f);
  requiredOf = f: builtins.filter (n: !(argsOf f).${n}) (names (argsOf f));
  moved =
    class: fn:
    let
      coordinates = removeAttrs (builtins.functionArgs fn) [ "config" ];
    in
    {
      __functionArgs = coordinates;
      __functor = _: ctx: {
        ${class}.imports = [
          {
            __functionArgs = removeAttrs (builtins.functionArgs fn) (names coordinates);
            __functor = _: m: fn (m // builtins.intersectAttrs coordinates ctx);
          }
        ];
      };
    };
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
        l = lower id received position (moved out.writtenAtClassKey out.fn);
      in
      l
      // {
        output =
          l.output
          // {
            inherit (out) writtenAtClassKey;
          }
          // (if out ? writtenAlone then { inherit (out) writtenAlone; } else { });
      }
    else if builtins.isFunction out || out ? __functor then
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
    else if nestedKeys != [ ] && builtins.isList out then
      let
        entries = builtins.genList (i: lower id received (position ++ [ i ]) (builtins.elemAt out i)) (
          builtins.length out
        );
      in
      {
        output = map (x: x.output) entries;
        captured = builtins.concatMap (x: x.captured) entries;
      }
    else if nestedKeys != [ ] && builtins.isAttrs out then
      let
        kids = builtins.mapAttrs (k: lower id received (position ++ [ k ])) (
          builtins.intersectAttrs (builtins.listToAttrs (
            map
              (name: {
                inherit name;
                value = null;
              })
              (
                nestedKeys
                ++ [
                  "includes"
                  "contents"
                  "content"
                ]
              )
          )) out
        );
      in
      {
        output = out // builtins.mapAttrs (_: x: x.output) kids;
        captured = builtins.concatMap (x: x.captured) (builtins.attrValues kids);
      }
    else if !(out ? includes) then
      {
        output = out;
        captured = [ ];
      }
    else
      let
        # a list under a priority keeps it
        forced = (out.includes._type or null) == "override";
        list = if forced then out.includes.content else out.includes;
        kids = builtins.genList (
          i:
          lower id received (
            position
            ++ [
              "includes"
              i
            ]
          ) (builtins.elemAt list i)
        ) (builtins.length list);
        lowered = map (k: k.output) kids;
      in
      {
        output = out // {
          includes = if forced then out.includes // { content = lowered; } else lowered;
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
      takes = argsOf fn;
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
    site: f:
    aspects.guard (hasAll (requiredOf f)) (t.ref (declaredId site))
    // (
      if written.${site} ? writtenAtClassKey then
        { inherit (written.${site}) writtenAtClassKey; }
      else
        { }
    )
  ) closures;
}
