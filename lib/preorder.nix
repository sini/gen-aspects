# WHAT INCLUDE LISTS LEAD TO, IN THE ORDER THEY ARE WRITTEN: depth first, each `key` entered once, at the first edge that
# leads to it. `builtins.genericClosure` holds the keys, so nothing that the walk has gathered is copied on the way, and its
# depth is not the evaluator's.
#
# `preorder { ends; below; } lists`: a list is `{ kids; … }`, each kid a set with a `key`. What else a list says stays on it.
#   `ends x`           whether `x` is known to lead nowhere. It may say false of one that does not lead on. Asked at each edge.
#   `below x list up`  the list that `x`, met in `list`, leads to, with `up` as it is handed, or null, or `{ stop; }` to end
#                      the whole walk there, which that set then closes. Asked at the first edge to `x.key` alone.
# The answer is in the order of the walk and holds
#   { x; key; list; … } an edge to `x` out of `list`, with a `key` of its own. Each edge that was followed, a repeated one too.
#   { name; value; … } the first edge to the key `name`, as `listToAttrs` takes it.
# and items of the walk's own, which have neither `x` nor `name`.
#
# HOW A QUEUE WALKS DEPTH FIRST. An edge queues its target, and behind it what comes after the edge. A new target queues
# the next edge as its own first kid. Behind that, what comes after the edge queues the next edge as the next sibling, under
# the SAME key: it is dropped where the target was new and led on, and counts where the target was known or led nowhere.
# Behind a target that is known to lead nowhere the next edge is queued at once.
# That key names the edge behind which it is queued: a list is entered once, so its owner and the index say which. The keys
# of the walk's own items begin with `%+`, `%-` and `%>`: an id escapes its `%`, so none begins like that.
#
# It is written for few thunks: formals bind what they name without one, and a selection handed to a function makes one.
{ ends, below }:
let
  edge =
    key: under: i:
    { kids, ... }@list:
    {
      x = builtins.elemAt kids i;
      inherit
        key
        under
        i
        list
        ;
    };
  at =
    under: i:
    { kids, ... }@list:
    {
      key = "%+${under}/${toString i}";
      x = builtins.elemAt kids i;
      inherit under i list;
    };
  behindOf = under: i: "%>${under}/${toString i}";
  later = i: { kids, ... }: i + 1 < builtins.length kids;
  # The next edge in the nearest list above with one left: `up` is an edge with a later sibling.
  climb = { up, ... }: if up == null then [ ] else above up;
  above =
    {
      under,
      i,
      list,
      ...
    }:
    [ (at under (i + 1) list) ];
  climbAs = key: { up, ... }: if up == null then [ ] else aboveAs key up;
  aboveAs =
    key:
    {
      under,
      i,
      list,
      ...
    }:
    [ (edge key under (i + 1) list) ];
  # the first edge to a key; `onward` is on those that may lead on
  ended = { x, ... }@value: endedAt value x;
  endedAt =
    value:
    { key, ... }:
    {
      inherit key value;
      name = key;
    };
  target = { x, ... }@value: targetAt value x;
  targetAt =
    value:
    { key, ... }:
    {
      inherit key value;
      name = key;
      onward = null;
    };
  visit =
    {
      key,
      under,
      i,
      x,
      list,
      ...
    }@e:
    if !(ends x) then
      [
        (target e)
        {
          key = "%-${key}";
          behind = e;
        }
      ]
    else if later i list then
      [
        (ended e)
        (at under (i + 1) list)
      ]
    else
      [ (ended e) ] ++ climb list;
  after = { behind, ... }: follow behind;
  follow =
    {
      under,
      i,
      list,
      ...
    }@e:
    if later i list then aboveAs (behindOf under i) e else climbAs (behindOf under i) list;
  enter = { key, value, ... }: into key value;
  into =
    key:
    {
      under,
      i,
      x,
      list,
      ...
    }@e:
    let
      up = if later i list then e else list.up;
      down = below x list up;
    in
    if down == null then
      [ ]
    else if down ? stop then
      [ ({ key = behindOf under i; } // down) ]
    else if down.kids == [ ] then
      [ ]
    else
      [ (edge (behindOf under i) key 0 down) ];
  operator =
    item:
    if item ? x then
      visit item
    else if item ? onward then
      enter item
    else if item ? behind then
      after item
    else
      [ ];
in
lists:
let
  # A list waits as if its edge before the first were followed, the first one on top of the later ones.
  count = builtins.length lists;
  put =
    up: i: list:
    if list.kids == [ ] then
      up
    else
      {
        list = list // {
          inherit up;
        };
        under = "%${toString i}";
        i = -1;
      };
  waiting =
    if count == 1 then
      put null 0 (builtins.head lists)
    else
      builtins.foldl' (up: i: put up i (builtins.elemAt lists i)) null (
        builtins.genList (i: count - 1 - i) count
      );
in
if waiting == null then
  [ ]
else
  builtins.genericClosure {
    startSet = above waiting;
    inherit operator;
  }
