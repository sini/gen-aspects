# Under `cnf.closedKeys` an element of an `includes` list that a reader visits, and that has a key nobody declared, is
# refused: nothing reads such a key, so the element would be delivered as nothing. An element nobody visits is not
# opened, and the value under the key is never read (`unread` throws where it is). Each program runs with the gate and
# without it: without it nothing is refused. What a refusal says is on the error plane (`ci/tests-error.nix`,
# `closed-keys-in-includes`).
{
  aspects,
  genIdentity,
  genAlgebra,
  genMerge,
  mkSchemaEval,
  ...
}:
let
  inherit (aspects) guard pred;
  inherit (genMerge) mkForce mkIf mkMerge;
  doorOver = import ../fixtures/closure-door.nix {
    inherit aspects;
    T = genAlgebra.term genIdentity.hashIdentity;
    nestedKeys = [ "sub" ];
  };
  src = n: genIdentity.hashIdentity "entity" [ "name" ] (_: n);
  unread = throw "the value under an undeclared key was read";
  inc = includes: { inherit includes; };
  ctl.classOne.x = "ctl";
  # what a fired body holds is data, so its witness holds data too
  typo = {
    incude = unread;
    whn = unread;
  };
  misspelt = {
    incude = [ ];
    whn = "x";
  };
  tagged = misspelt // {
    _type = "policy";
  };
  policy = {
    __isPolicy = true;
    name = "p";
    fn = _: [ ];
  };
  # a program in which the function `f` is written: `tree` takes what stands for it
  withFunction = f: tree: {
    tree = tree (doorOver { inherit f; }).nodes.f;
    extra = { inherit (doorOver { inherit f; }) ref; };
  };
  onHost = guard (pred.has "host");
  never = guard (pred.eq [ "host" ] "nobody");

  # Every name that a visit of the elements reads, at any depth.
  namesOf = map (
    e:
    if builtins.isAttrs e && (e.__guard or false) != true then
      {
        names = builtins.attrNames e;
        below = namesOf (e.includes or [ ]);
      }
    else
      null
  );
  succeeds = v: (builtins.tryEval (builtins.deepSeq v true)).success;
  readAt =
    closed:
    {
      tree,
      extra ? { },
      # the aspects whose published sites are read
      read ? [ "ed" ],
    }:
    let
      cnf = {
        nodeKinds = [ "host" ];
        closedKeys = closed;
      }
      // extra;
      all = (mkSchemaEval (cnf // { modules = [ { config.aspects = tree; } ]; })).config.aspects;
      full = cnf // {
        keySemantics = {
          classOne.category = "class";
          classTwo.category = "class";
        }
        // (extra.keySemantics or { });
      };
      facts = aspects.graphFacts full all;
      row =
        (aspects.instancesFor full all
          {
            suppliers.${src "h"}.host = "h";
            containment.h = {
              parent = null;
              key = "host";
              identity = src "h";
              marked = false;
              bindings = { };
            };
            cuts = { };
          }
          {
            h = {
              members = [ "ed" ];
              sources.host = src "h";
            };
          }
        ).byNode.h;
      relation = { inherit (row) vertices instantiates; };
    in
    {
      # the nodes of the tree are counted without a visit
      nodes = succeeds facts.nodes;
      flatten = succeeds (builtins.attrNames (aspects.flatten all));
      sites = succeeds (map (a: facts.includeSitesOf.${a}) read);
      instances = succeeds (
        map (i: [
          (namesOf (row.vertices.${i}.entry.includes or [ ]))
          row.sites.${i}
          (aspects.includeSitesOfInstance full all relation i)
        ]) (builtins.attrNames row.vertices)
      );
    };
  both = p: {
    closed = readAt true p;
    open = readAt false p;
  };
  quiet = {
    nodes = true;
    flatten = true;
    sites = true;
    instances = true;
  };
  lawful = p: {
    expr = both p;
    expected = {
      closed = quiet;
      open = quiet;
    };
  };
  # `by`: the readers that visit the element
  refusedBy = by: p: {
    expr = both p;
    expected = {
      closed = quiet // by;
      open = quiet;
    };
  };
  written = refusedBy {
    sites = false;
    instances = false;
  };
  fired = refusedBy { instances = false; };
  ed = includes: { tree.ed = inc includes; };
in
{
  flake.tests.closed-keys-in-includes = {
    # refused: an element of a plain list
    test-misspelt-element = written (ed [
      ctl
      typo
    ]);
    test-misspelt-element-below-an-element = written (ed [
      ctl
      (inc [ typo ])
    ]);
    test-policy-record = written (ed [
      policy
      ctl
    ]);
    test-namespace-written-in-place = written (ed [ { x.classOne.y = 1; } ]);
    test-element-written-as-a-module = written (ed [ ({ config, ... }: typo) ]);

    # refused: an element of the list that a function's or a guard's body gives
    test-misspelt-element-in-a-fired-body = fired (ed [
      (onHost (inc [
        ctl
        misspelt
      ]))
    ]);
    test-misspelt-element-below-one-in-a-fired-body = fired (ed [
      (onHost (inc [ (inc [ misspelt ]) ]))
    ]);
    test-policy-record-in-a-functions-body = fired (
      withFunction ({ host, ... }: inc [ policy ]) (f: {
        ed = inc [ f ];
      })
    );
    test-misspelt-element-in-the-body-of-a-function-in-a-body = fired (
      withFunction ({ host, ... }: inc [ ({ host, ... }: inc [ misspelt ]) ]) (f: {
        ed = inc [ f ];
      })
    );
    test-function-content-with-an-arbitrary-type = fired (
      withFunction ({ host, ... }: inc [ (tagged // ctl) ]) (f: {
        ed = inc [ f ];
      })
    );
    test-guard-content-with-an-arbitrary-type = fired (ed [ (onHost (inc [ (tagged // ctl) ])) ]);
    test-nested-content-with-an-arbitrary-type = fired (
      withFunction ({ host, ... }: inc [ (inc [ tagged ]) ]) (f: {
        ed = inc [ f ];
      })
    );
    test-written-alone-without-a-class = fired (
      withFunction ({ host, ... }: inc [ { writtenAlone = true; } ]) (f: {
        ed = inc [ f ];
      })
    );
    test-misspelt-tag-in-a-fired-body = fired (ed [ (onHost (inc [ { __isPolciy = true; } ])) ]);
    # a function at a nested key has the instance's entry built again, from what its readers supply
    test-misspelt-element-beside-a-function-at-a-key =
      let
        p =
          withFunction
            (
              { host, ... }:
              {
                sub = { host, ... }: { description = "s"; };
                includes = [ misspelt ];
              }
            )
            (f: {
              ed = inc [ f ];
            });
      in
      fired (
        p
        // {
          extra = p.extra // {
            freeformKeys = [ "sub" ];
          };
        }
      );
    test-misspelt-element-of-a-definition-beside-a-plain-one = fired {
      tree.ed = mkMerge [
        (inc [ ctl ])
        (onHost (inc [ misspelt ]))
      ];
    };
    test-misspelt-plain-element-beside-a-fired-list = fired {
      tree.ed = mkMerge [
        (inc [ misspelt ])
        (onHost (inc [ ctl ]))
      ];
    };

    # lawful
    test-empty-element = lawful (ed [
      { }
      ctl
    ]);
    test-empty-aspect = lawful {
      tree = {
        e = { };
        ed = inc [ "e" ];
      };
    };
    test-aspect-with-no-class-content = lawful {
      tree = {
        role.description = "r";
        ed = inc [ "role" ];
      };
    };
    test-taxonomy-listed = lawful {
      tree.ed = inc [ { facing.any = { }; } ];
      extra.freeformKeys = [ "facing" ];
    };
    test-taxonomy-listed-in-a-fired-body = lawful {
      tree.ed = inc [ (onHost (inc [ { facing.any = { }; } ])) ];
      extra.freeformKeys = [ "facing" ];
    };
    test-declared-keys =
      let
        element = {
          name = "n";
          description = "d";
          meta.any = 1;
          classOne = { };
          classTwo = { };
          chan = 1;
          includes = [ ];
        };
      in
      lawful {
        tree.ed = inc [
          element
          (onHost (inc [ element ]))
        ];
        extra.keySemantics.chan.category = "channel";
      };
    # an option the schema adds is declared, though no class, channel or facet
    test-option-of-the-schema =
      let
        element.prio = 3;
      in
      lawful {
        tree.ed = inc [
          element
          (onHost (inc [ element ]))
        ];
        extra.aspectModules = [
          {
            options.prio = genMerge.mkOption {
              type = genMerge.types.raw;
              default = 1;
            };
          }
        ];
      };
    test-element-of-the-framework =
      let
        elementSemantics.pol = { };
        element = aspects.mkIncludeElement { inherit elementSemantics; } "pol" { incude = [ ]; };
      in
      lawful {
        tree.ed = inc [
          element
          (onHost (inc [ element ]))
        ];
        extra = { inherit elementSemantics; };
      };
    test-reference-in-a-fired-body = lawful {
      tree = {
        b = ctl;
        ed = inc [ (onHost (inc [ "b" ])) ];
      };
    };

    # each way out that the refusal names
    test-key-declared-after-the-refusal = lawful {
      tree.ed = inc [
        misspelt
        (onHost (inc [ misspelt ]))
      ];
      extra.keySemantics = {
        incude.category = "channel";
        whn.category = "channel";
      };
    };
    test-key-listed-after-the-refusal = lawful {
      tree.ed = inc [
        { incude = { }; }
        (onHost (inc [ { incude = { }; } ]))
      ];
      extra.freeformKeys = [ "incude" ];
    };

    # not visited
    test-body-of-a-false-guard = lawful (ed [
      (never (inc [ misspelt ]))
      ctl
    ]);
    test-element-switched-off = lawful (ed [
      (mkIf false typo)
      ctl
    ]);
    test-list-switched-off = lawful {
      tree.ed = mkMerge [
        { includes = mkIf false [ typo ]; }
        (inc [ ctl ])
      ];
    };
    test-list-that-loses = lawful {
      tree.ed = mkMerge [
        (inc [ typo ])
        { includes = mkForce [ ctl ]; }
      ];
    };
    test-plain-list-that-loses-to-a-functions = lawful (
      withFunction ({ host, ... }: { includes = mkForce [ ctl ]; }) (f: {
        ed = mkMerge [
          (inc [ misspelt ])
          f
        ];
      })
    );
    test-fired-list-that-loses = lawful {
      tree.ed = mkMerge [
        (onHost (inc [ misspelt ]))
        { includes = mkForce [ ctl ]; }
      ];
    };
    test-aspect-nobody-lists = lawful {
      tree = {
        other = inc [ typo ];
        fn = onHost (inc [ misspelt ]);
        ed = ctl;
      };
    };
    test-aspect-that-is-cut = lawful {
      tree = {
        role = inc [ typo ];
        fn = onHost (inc [ misspelt ]);
        mid = inc [
          "role"
          "fn"
          ctl
        ];
        ed = {
          skip = [
            "role"
            "fn"
          ];
          includes = [ "mid" ];
        };
      };
      extra.keySemantics.skip.category = "cut";
    };
  };
}
