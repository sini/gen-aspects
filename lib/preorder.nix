# WHAT INCLUDE LISTS LEAD TO, IN THE ORDER THEY ARE WRITTEN: depth first, each `key` entered once, at the first edge that
# leads to it. `builtins.genericClosure` holds the keys, so nothing that the walk has gathered is copied on the way, and its
# depth is not the evaluator's.
#
# `preorder { ends; below; } lists`: a list is `{ kids; … }`, each kid a set with a `key`. What else a list says stays on it.
#   `ends x`           whether `x` is known to lead nowhere. It may say false of one that does not lead on. Asked at each edge.
#   `below x list up`  the list that `x`, met in `list`, leads to, with `up` as it is handed, or null, or `{ stop; }` to end
#                      the whole walk there, which that set then closes. Asked at the first edge to `x.key` alone.
# The answer is in the order of the walk and holds
#   { x; n; list; … }  an edge to `x`, the `n`th, out of `list`. Each edge that was followed, a repeated one too.
#   { name; value; … } the first edge to the key `name`, as `listToAttrs` takes it.
# and items of the walk's own, which have neither `x` nor `name`.
#
# HOW A QUEUE WALKS DEPTH FIRST. An edge queues its target, and behind it what comes after the edge. A new target queues
# the next edge as its own first kid. Behind that, what comes after the edge queues the next edge as the next sibling, under
# the SAME key: it is dropped where the target was new and led on, and counts where the target was known or led nowhere.
# Behind a target that is known to lead nowhere the next edge is queued at once.
# The keys of the walk's own items begin with `%+` and `%-`: an id escapes its `%`, so none begins like that.
#
# It is written for few thunks: formals bind what they name without one, and a selection handed to a function makes one.
{ ends, below }:
let
  edge =
    n: i:
    { kids, ... }@list:
    {
      key = "%+${toString n}";
      x = builtins.elemAt kids i;
      inherit n i list;
    };
  later = i: { kids, ... }: i + 1 < builtins.length kids;
  # The next edge in the nearest list above with one left: `up` is an edge with a later sibling.
  climb = n: { up, ... }: if up == null then [ ] else above n up;
  above = n: { i, list, ... }: [ (edge n (i + 1) list) ];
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
      n,
      i,
      x,
      list,
      ...
    }@e:
    if !(ends x) then
      [
        (target e)
        {
          key = "%-${toString n}";
          behind = e;
        }
      ]
    else if later i list then
      [
        (ended e)
        (edge (n + 1) (i + 1) list)
      ]
    else
      [ (ended e) ] ++ climb (n + 1) list;
  after = { behind, ... }: follow behind;
  follow =
    {
      n,
      i,
      list,
      ...
    }:
    if later i list then [ (edge (n + 1) (i + 1) list) ] else climb (n + 1) list;
  enter = { value, ... }: into value;
  into =
    {
      n,
      i,
      x,
      list,
      ...
    }@e:
    first (n + 1) (below x list (if later i list then e else list.up));
  first =
    n: down:
    if down == null then
      [ ]
    else if down ? stop then
      [ ({ key = "%+${toString n}"; } // down) ]
    else if down.kids == [ ] then
      [ ]
    else
      [ (edge n 0 down) ];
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
  # the later lists wait as if their edge before the first were followed
  count = builtins.length lists;
  waiting =
    builtins.foldl'
      (
        up: list:
        if list.kids == [ ] then
          up
        else
          {
            list = list // {
              inherit up;
            };
            i = -1;
          }
      )
      null
      (if count < 2 then lists else builtins.genList (i: builtins.elemAt lists (count - 1 - i)) count);
in
if waiting == null then
  [ ]
else
  builtins.genericClosure {
    startSet = above 0 waiting;
    inherit operator;
  }
