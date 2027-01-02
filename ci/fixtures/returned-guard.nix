# A module in a file of its own that returns a guard, `guard (pred.has "host") { T.marks = [ "file" ]; }` as the record that it is:
# a file gets no library to build it with.
{ lib, ... }:
{
  __guard = true;
  condition = {
    __bodyTerm = "Has";
    __mint.minted = "term:fa2e125d03a6cbb8fe6863ef78f1eb0b37affa900ba0d8d9993c7bdb5c4f37bf";
    name = "host";
  };
  body.T.marks = [ "file" ];
}
