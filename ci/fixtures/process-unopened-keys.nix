# The cells of the per-process plane about a key of an aspect that does not open (`ci/tests-process.nix`): what is warned
# about, what ends the process, and what an unread description with two values costs. The value is who is served. Beside
# them, what a declared option may be set to: a package is served, and another named set that holds itself is not.
{
  arm,
  n,
  label,
  libSrc,
  genMergeSrc,
  genSchemaSrc,
  genPreludeSrc,
  genIdentitySrc,
  genGraphSrc,
  genTypesSrc,
  genMemoSrc,
  genScopeSrc,
  genAlgebraSrc,
  genAspectsAlgebraSrc,
}:
let
  prelude = import "${genPreludeSrc}/lib";
  identity = import "${genIdentitySrc}/lib";
  graph = import "${genGraphSrc}/lib" { inherit prelude; };
  algebra = import "${genAlgebraSrc}/lib";
  merge = import "${genMergeSrc}/lib" {
    inherit prelude;
    types = import "${genTypesSrc}/lib" { inherit algebra identity prelude; };
    memo = import "${genMemoSrc}/lib" { inherit graph prelude; };
    scope = import "${genScopeSrc}/lib" {
      inherit
        algebra
        graph
        identity
        prelude
        ;
    };
  };
  schema = import "${genSchemaSrc}/lib" {
    inherit
      prelude
      algebra
      identity
      graph
      merge
      ;
  };
  ownAlgebra = import "${genAspectsAlgebraSrc}/lib";
  aspects = import libSrc {
    inherit
      prelude
      merge
      schema
      identity
      ;
    algebra = ownAlgebra;
  };
  genMerge = merge;
  mkSchemaEval =
    {
      modules,
      fixtureKeySemantics,
      ...
    }@args:
    let
      s = aspects.mkAspectSchema (
        removeAttrs args [
          "modules"
          "fixtureKeySemantics"
        ]
      );
    in
    merge.evalModuleTree { } (
      [
        { options.schema = s.schemaOption; }
        (s.mkAspectModule { })
      ]
      ++ modules
    );
  inherit (import ./unopened-keys.nix { inherit aspects genMerge mkSchemaEval; })
    boom
    breaks
    fleet
    m
    ;
  size = builtins.fromJSON n;
  many =
    extra:
    (fleet {
      beside =
        _:
        builtins.listToAttrs (
          builtins.genList (i: {
            name = "a${toString i}";
            value = m "a" // {
              sub = m "sub";
            };
          }) size
        );
      defs = [ { ed.description = "a"; } ] ++ extra;
      at.h1 = [ "ed" ];
    }).answers;
  ends = {
    ed.zzz = builtins.abort "the later key";
  };
  # a set that holds itself
  endless = {
    name = "endless";
    self = endless;
  };
  # h1 lists an aspect whose declared option `tool` is `value`
  tooled =
    value:
    (fleet {
      over.aspectModules = [
        {
          options.tool = merge.mkOption {
            type = merge.types.raw;
            default = null;
          };
        }
      ];
      beside = _: {
        us = m "us" // {
          tool = value;
        };
      };
    });
  answersWith = value: (tooled value).answers;
  aborting = {
    type = "derivation";
    name = "aborting";
    outPath = builtins.abort "the package's own";
    out = aborting;
  };
  cells = {
    # every way a receiver is served beside an aspect with a broken key
    unopened-served = map (
      bad:
      (fleet {
        inherit bad;
        at.h1 = [ "ed" ];
      }).answers.h2
    ) (builtins.attrValues breaks);
    unopened-said =
      builtins.length
        (
          let
            f = fleet { bad = breaks.throws; };
          in
          aspects.graphFacts f.cnf f.values
        ).nodes;
    # the same of an aspect that does not open itself: who does not use it, and the explicit read
    unopened-aspect-served = (fleet { defs = [ { ed = boom; } ]; }).answers.h2;
    unopened-aspect-said =
      builtins.length
        (
          let
            f = fleet { defs = [ { ed = boom; } ]; };
          in
          aspects.graphFacts f.cnf f.values
        ).partial.known.nodes;
    unopened-then-abort =
      (fleet {
        bad.aaa = boom;
        defs = [ ends ];
      }).answers.h2;
    unopened-alone = (fleet { bad.aaa = boom; }).answers.h2;
    unopened-endless =
      (fleet {
        bad.aaa = boom;
        beside = a: {
          us = a.other // {
            zzz = endless;
          };
        };
      }).answers.h1;
    option-package = answersWith (derivation {
      name = "pkg";
      system = "x86_64-linux";
      builder = "/bin/sh";
    });
    # a package whose build data aborts, which nothing catches: unread, and read
    option-aborts-unread = answersWith aborting;
    option-aborts-read =
      let
        o = tooled aborting;
      in
      builtins.deepSeq o.answers o.values.us.tool.outPath;
    option-endless = (answersWith endless).h1;
    description-once = (many [ ]).h1;
    description-twice = (many [ { ed.description = "b"; } ]).h1;
  };
in
cells.${arm}
