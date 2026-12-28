{ aspects, genMerge }:
let
  inherit (import ./guard-origins.nix { inherit aspects genMerge; }) source read;
  independent = {
    p = source [ "north" ] "iceberg" "cold";
    q = source [ "south" ] "igloo" "warm";
  };
  shared = {
    w = source [ ] "igloo" "once";
    p.includes = [ "w" ];
    q.includes = [ "w" ];
  };
in
{
  separate = read independent [
    "p"
    "q"
  ];
  together = read shared [
    "p"
    "q"
  ];
}
