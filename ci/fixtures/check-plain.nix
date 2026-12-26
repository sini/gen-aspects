{ aspects, mkSchemaEval }:
let
  run = import ./plain.nix { inherit aspects mkSchemaEval; };
  src = n: "entity:" + builtins.hashString "sha256" n;
  check =
    opts: sites: names:
    let
      face = run opts;
      sort = builtins.sort (x: y: builtins.toJSON x < builtins.toJSON y);
      expected = map (
        name:
        (if opts.tie or false then { } else { host = src "h"; })
        // {
          ${if opts.flavor or false then "flavor" else "user"} = src name;
        }
      ) names;
    in
    {
      expr = face // {
        incoming = sort face.incoming;
        bound = sort face.bound;
        reached = sort face.reached;
      };
      expected = {
        incoming = sort (
          builtins.attrValues (
            builtins.mapAttrs (site: name: {
              inherit site;
              source = src name;
            }) sites
          )
        );
        bound = sort expected;
        outgoing = map (_: { }) names;
        reached = if opts.depth or 1 == 0 then [ ] else sort expected;
      };
    };
  both = {
    holder0 = "u0";
    holder1 = "u1";
  };
  twins = {
    holder0 = "u0";
    holder1 = "u0";
  };
  pair = [
    "u0"
    "u1"
  ];
  suppliers =
    tie: depth: reverse:
    let
      a = if tie then "fc" else "fa";
      b = if tie then "fd" else "fb";
    in
    check
      {
        inherit tie depth reverse;
        distinct = true;
        flavor = true;
      }
      {
        holder0 = a;
        holder1 = b;
      }
      [
        a
        b
      ];
in
{
  test-plain-equal = check { } twins [ "u0" ];
  test-plain-left = check { drop = 1; } { holder0 = "u0"; } [ "u0" ];
  test-plain-right = check { drop = 0; } { holder1 = "u0"; } [ "u0" ];
  test-plain-distinct = check { distinct = true; } both pair;
  test-plain-delayed =
    check
      {
        distinct = true;
        delayed = true;
      }
      {
        holder0 = "u0";
        delay = "u1";
      }
      pair;
  test-plain-root = check { root = true; } { } pair;
  test-plain-direct = check {
    depth = 0;
    distinct = true;
  } both pair;
  test-clashS = suppliers false 1 false;
  test-clashD = suppliers false 0 false;
  test-clashSR = suppliers false 1 true;
  test-clashDR = suppliers false 0 true;
  test-tieS = suppliers true 1 false;
  test-tieD = suppliers true 0 false;
  test-tieSR = suppliers true 1 true;
  test-tieDR = suppliers true 0 true;
}
