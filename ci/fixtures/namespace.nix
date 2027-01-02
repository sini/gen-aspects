{
  aspects,
  genMerge,
  lib ? null,
}:
let
  b = builtins;
  is = expected: expr: { inherit expected expr; };
  g = {
    inherit aspects;
    M = genMerge;
    cnf.keySemantics.nixos.category = "class";
    dig =
      v:
      let
        t = b.tryEval (b.deepSeq v v);
      in
      if t.success then t.value else "REFUSED";
  };
  # The legacy arm uses mkNamespaceType from the same library.
  metadata =
    let
      schema = aspects.mkAspectSchema g.cnf;
      module = args: schema.mkNamespace ({ name = "tools"; } // args);
      run =
        modules:
        (genMerge.evalModuleTree { } (
          [
            { options.schema = schema.schemaOption; }
            (schema.mkAspectModule { })
          ]
          ++ modules
        )).config;
      web.nixos.data = [ "W" ];
      bad = {
        classes = throw "classes";
        schema = throw "schema";
      };
      local =
        (run [
          (module { })
          {
            tools.web = web;
            namespace.tools = bad;
          }
        ]).tools;
      publish =
        fields:
        (run [
          (module { inherit fields; })
          { tools.web = web; }
        ]).tools;
      use =
        fields: source:
        run [
          (module {
            inherit fields;
            from = [ source ];
          })
        ];
      read = source: (use { } source).tools.web.name;
      required.version = genMerge.mkOption { type = genMerge.types.str; };
      fixed.version = genMerge.mkOption {
        type = genMerge.types.str;
        readOnly = true;
        default = "1";
      };
      registry =
        (run [
          {
            aspects = {
              inherit web;
              classes = web;
              schema = web;
            };
          }
        ]).aspects;
      # The import and the metadata depend on each other only if a single read opens all fields.
      loop = run [
        (module { })
        (schema.mkNamespace {
          name = "more";
          from = [ loop.tools ];
        })
        {
          tools.web = web;
          namespace.tools.classes = b.mapAttrs (_: _: { }) loop.more.web.nixos;
        }
      ];
      own = { config, ... }: {
        options.note = genMerge.mkOption {
          type = genMerge.types.raw;
          default = { };
        };
        config.note.enable = true;
        config.nixos.data = [ "own" ];
      };
      written =
        (run [
          (module { })
          {
            tools."a/b" = own;
            tools.web."a/b" = own;
          }
        ]).tools;
      slash = tools: [
        tools."a/b".note.enable
        tools.web."a/b".note.enable
      ];
      rejected = v: is false (b.tryEval (b.deepSeq v true)).success;
    in
    {
      local-lazy = is "web" local.web.name;
      imported-lazy = is "web" (read ((publish { }) // bad));
      unset = is "web" (use required (publish required)).tools.web.name;
      readonly = is "1" (use fixed (publish fixed)).tools.version;
      readonly-collision =
        let
          source =
            (run [
              (module { })
              { tools.version = web; }
            ]).tools;
          imported = use fixed source;
          succeeds = v: (b.tryEval (b.deepSeq v true)).success;
        in
        is
          [ "version" false false ]
          [
            source.version.name
            (succeeds imported.tools.version)
            (succeeds (b.attrNames imported.namespace.tools.aspects))
          ];
      field-collision = rejected (
        b.attrNames
          (run [
            (module { fields.policies = required.version; })
            { tools.policies = web; }
          ]).tools
      );
      reserved-aspects = rejected (
        b.attrNames (publish {
          aspects = required.version;
        })
      );
      reserved-module = rejected (
        b.attrNames (publish {
          _module = required.version;
        })
      );
      registry-view = rejected (b.attrNames (use { } registry).namespace.tools.aspects);
      cycle = is "web" loop.more.web.name;
      slash =
        is
          [
            [
              true
              true
            ]
            [
              true
              true
            ]
          ]
          [
            (slash written)
            (slash (use { } written).tools)
          ];
    };
  publication =
    let
      publisher = {
        inherit g;
        S = g.aspects.mkAspectSchema g.cnf;
        inherit (g) M;
      };
      o =
        let
          x = publisher;
        in
        x // { S = removeAttrs x.S [ "mkNamespace" ]; };
      n = publisher;
      inherit (o) M;
      inherit (o.g) dig;
      T = M.types;
      opt =
        type:
        M.mkOption {
          inherit type;
          default = { };
        };
      R = "REFUSED";
      raw = x: { nixos.data = [ x ]; };
      A0 = {
        web = raw "W";
        ed.includes = [ "web" ];
      };
      two = [
        "ed"
        "web"
      ];
      three = [
        "ed"
        "web"
        "web/extra"
      ];
      all = w: [
        w
        w
        w
        w
      ];
      run =
        x: ms:
        (x.M.evalModuleTree { } (
          [
            { options.schema = x.S.schemaOption; }
            (x.S.mkAspectModule { })
          ]
          ++ ms
        )).config;
      new = x: x.S ? mkNamespace;
      ns =
        x: from:
        if new x then
          x.S.mkNamespace {
            name = "tools";
            inherit from;
          }
        else
          { config, ... }: {
            options.tools = opt (x.S.mkNamespaceType config);
            config.tools = M.mkMerge from;
          };
      sh = {
        classes.container.description = "Box";
        schema.entity = {
          options.names = M.mkOption {
            type = T.listOf T.str;
            default = [ ];
          };
          config.names = [ "shared" ];
        };
      };
      write =
        x: a: s:
        if new x then
          {
            tools = a;
            namespace.tools = s;
          }
        else
          { tools = a // s; };
      pub = x: ms: (run x ([ (ns x [ ]) ] ++ ms)).tools;
      P = x: pub x [ (write x A0 sh) ];
      use = x: vs: run x [ (ns x vs) ];
      whole = x: c: if new x then c.namespace.tools.aspects else c.tools;
      names = x: c: dig (b.attrNames (x.g.aspects.flatten (whole x c)));
      four = f: [
        (f o o)
        (f o n)
        (f n o)
        (f n n)
      ];
      content =
        a:
        dig
          (M.evalModuleTree { } [
            {
              options.data = M.mkOption {
                type = T.listOf T.str;
                default = [ ];
              };
            }
            a.nixos
          ]).config.data;
      kind = m: dig (M.evalModuleTree { } [ m ]).config.names;
      see = x: c: {
        names = names x c;
        web = content c.tools.web;
        box = dig c.tools.classes.container.description;
        kind = kind c.tools.schema.entity;
      };
      good = {
        names = two;
        web = [ "W" ];
        box = "Box";
        kind = [ "shared" ];
      };
      nested =
        y: v:
        v
        // {
          web = v.web // {
            extra = y;
          };
        };
      X = raw "X";
      decl = {
        config.schema.aspect.options.extra = M.mkOption {
          type = T.raw;
          default = { };
        };
      };
      Popt =
        x:
        pub x [
          decl
          (write x (
            A0
            // {
              web = raw "W" // {
                extra = X;
              };
            }
          ) sh)
        ];
      third =
        p: c: v:
        use c [ (use p [ v ]).tools ];
      deep =
        x:
        pub x [
          (write x {
            web = raw "W" // {
              sub = raw "S" // {
                low = raw "L";
              };
              note = "text";
              g = x.g.aspects.guard (x.g.aspects.pred.always or true) X;
            };
          } sh)
        ];
      tree = [
        "web"
        "web/sub"
        "web/sub/low"
      ];
      cells = {
        plain = is (all good) (four (p: c: see c (use c [ (P p) ])));
        again = is (all good) (four (p: c: see c (third p c (P p))));
        ids = is (all true) (
          four (
            p: c:
            let
              i = v: b.mapAttrs (_: a: a.id_hash) (o.g.aspects.flatten v);
            in
            i (removeAttrs (use c [ (P p) ]).tools [ "_module" ]) == i (P o)
          )
        );
        # what an old reader sees of the evidence: nothing after import, one more non-aspect field on the raw value
        old-drops = is [ "classes" "ed" "schema" "web" ] (b.attrNames (use o [ (P n) ]).tools);
        old-raw = is two (dig (b.attrNames (o.g.aspects.flatten (P n))));
        old-two = is good (
          see o (
            use o [
              (P n)
              (pub n [
                decl
                { tools.more = raw "M"; }
              ])
            ]
          )
          // {
            names = two;
          }
        );
        # AN ENTRY ADDED BY HAND INSIDE A PUBLISHED ASPECT. Right: served, or an error naming it. Old consumer: silent. Old publisher: a warning naming it. Evidence: refused.
        added = is [ two two two R ] (four (p: c: names c (use c [ (nested X (P p)) ])));
        added-fn = is R (names n (use n [ (nested ({ ... }: X) (P n)) ]));
        added-empty = is R (names n (use n [ (nested { } (P n)) ]));
        lower = is R (
          names n (
            use n [
              (
                let
                  v = deep n;
                in
                v
                // {
                  web = v.web // {
                    sub = v.web.sub // {
                      extra = X;
                    };
                  };
                }
              )
            ]
          )
        );
        replaced = is R (
          names n (
            use n [
              (
                let
                  v = deep n;
                in
                v
                // {
                  web = v.web // {
                    sub = X;
                  };
                }
              )
            ]
          )
        );
        # the right place for it, also with evidence
        module = is three (
          names n (
            run n [
              (ns n [ (P n) ])
              { tools.web.extra = X; }
            ]
          )
        );
        finished = is [ "ed" "web" "web/more" ] (names n (use n [ (nested' (P n)) ]));
        # AN OPTION ONLY THE PUBLISHER DECLARES: right = its value arrives, no aspect appears. Old publisher, new consumer: arrives with a warning.
        option =
          is
            (all [
              two
              [ "X" ]
            ])
            (
              four (
                p: c:
                let
                  r = use c [ (Popt p) ];
                in
                [
                  (names c r)
                  (r.tools.web.extra.nixos.data or [ ])
                ]
              )
            );
        option-again = is (all [ "X" ]) (
          four (p: c: (third p c (Popt p)).tools.web.extra.nixos.data or [ ])
        );
        # evidence says what the publisher declares; an entry under that name IS that option
        option-edited =
          is
            [
              two
              [ "Y" ]
            ]
            (
              let
                r = use n [ (nested (raw "Y") (Popt n)) ];
              in
              [
                (names n r)
                r.tools.web.extra.nixos.data
              ]
            );
        option-other = is R (
          names n (
            use n [
              (
                let
                  v = Popt n;
                in
                v
                // {
                  web = v.web // {
                    other = X;
                  };
                }
              )
            ]
          )
        );
        importer-declares = is [ "X" ] (
          (run n [
            (ns n [ (nested X (P n)) ])
            decl
          ]).tools.web.extra.nixos.data
        );
        # re-export of a new value and an old one through a new flake: the new half keeps its evidence, the old half stays unknown
        mixed =
          is
            [
              [
                "ed"
                "web"
              ]
              [ "W" ]
            ]
            (
              let
                m = use n [
                  (removeAttrs (P o) [ "web" ])
                  (removeAttrs (Popt n) [ "ed" ])
                ];
                c = use n [ m.tools ];
              in
              [
                (names n c)
                (content c.tools.web)
              ]
            );
        # an aspect taken over from an old flake now carries evidence too, with `null` for what nobody can say
        mixed-evidence = is [ true true ] (
          let
            m = use n [
              (removeAttrs (P o) [ "web" ])
              (removeAttrs (Popt n) [ "ed" ])
            ];
          in
          [
            (m.tools.web.meta ? _module)
            (m.tools.ed.meta ? _module)
          ]
        );
        # what evidence cannot see: a changed option or class value, an entry taken out
        changed =
          is
            [
              [ "Z" ]
              [ "web" ]
            ]
            [
              (content (use n [ (P n // { web = (P n).web // raw "Z"; }) ]).tools.web)
              (names n (use n [ (removeAttrs (P n) [ "ed" ]) ]))
            ];
        # two values joined by hand: only the right one's evidence stays, so for the left one's aspects nobody speaks: served, with a warning
        joined =
          is
            [
              [
                "ed"
                "more"
                "web"
              ]
              [
                "ed"
                "more"
                "web"
              ]
            ]
            [
              (names n (use n [ (Popt n // pub n [ { tools.more = raw "M"; } ]) ]))
              (names n (
                use n [
                  (Popt n)
                  (pub n [ { tools.more = raw "M"; } ])
                ]
              ))
            ];
        # at home nothing is imported, so nothing is checked
        home = is R (
          names n (
            run n [
              (ns n [ ])
              {
                tools = {
                  ed.includes = [ "web" ];
                  web = (P n).web // {
                    extra = X;
                  };
                };
              }
            ]
          )
        );
        lawful-tree = is [ (tree ++ [ ]) ] [ (b.filter (k: k != "web/g") (names n (use n [ (deep n) ]))) ];
        lazy = is [ "W" ] (content (use n [ (nested (throw "opened") (P n)) ]).tools.web);
        top =
          is
            [ three' three' R R ]
            [
              (names o (use o [ (P o // { extra = X; }) ]))
              (names o (use o [ (P n // { extra = X; }) ]))
              (names n (use n [ (P o // { extra = X; }) ]))
              (names n (use n [ (P n // { extra = X; }) ]))
            ];
        reserved = is [ R R R ] (
          map
            (
              k:
              dig (
                b.attrNames
                  (run n [
                    (ns n [ ])
                    {
                      tools = A0 // {
                        ${k} = X;
                      };
                    }
                  ]).tools
              )
            )
            [
              "classes"
              "schema"
              "_module"
            ]
        );
        wrong-value = is [ R R ] (
          map (v: names n (use n [ v ])) [
            (b.removeAttrs (P n) [ "schema" ])
            (run n [
              (ns n [ ])
              (write n A0 sh)
            ]).namespace.tools
          ]
        );
        # an element added by hand to `includes`: read by the delivery, as today
        includes = is (all 1) (
          four (
            p: c:
            let
              r = use c [
                (
                  P p
                  // {
                    web = (P p).web // {
                      includes = [ X ];
                    };
                  }
                )
              ];
            in
            b.length r.tools.web.includes
          )
        );
        # an option one aspect declares for itself: served in all four, also through a third flake, also deeper; what is added beside it is still refused
        own-option =
          is
            (all [
              [ "web" ]
              [ "X" ]
            ])
            (
              four (
                p: c:
                let
                  r = use c [ (Own p) ];
                in
                [
                  (names c r)
                  (r.tools.web.extra.nixos.data or [ ])
                ]
              )
            );
        own-again = is (all [ "X" ]) (four (p: c: (third p c (Own p)).tools.web.extra.nixos.data or [ ]));
        # (first run: written as a plain set, `imports` is no module import there and `extra` is a nested aspect in all four; a module is meant)
        own-imports = is (all [ "X" ]) (
          four (
            p: c:
            (use c [
              (pub p [
                {
                  tools.web = { config, ... }: {
                    imports = [ { options.extra = rawOpt; } ];
                    config.extra = X;
                  };
                }
              ])
            ]).tools.web.extra.nixos.data or [ ]
          )
        );
        own-beside = is R (
          names n (
            use n [
              (
                let
                  v = Own n;
                in
                v
                // {
                  web = v.web // {
                    other = X;
                  };
                }
              )
            ]
          )
        );
        own-deeper = is (all [ "X" ]) (
          four (
            p: c: (use c [ (pub p [ { tools.web.sub = ownBody; } ]) ]).tools.web.sub.extra.nixos.data or [ ]
          )
        );
        own-neighbour = is R (
          names n (
            use n [
              (
                let
                  v = pub n [
                    {
                      tools = {
                        web = ownBody;
                        ed = raw "E";
                      };
                    }
                  ];
                in
                v
                // {
                  ed = v.ed // {
                    extra = X;
                  };
                }
              )
            ]
          )
        );
        # an added entry that has `name` and `includes` itself: refused below and at the top
        slip =
          is
            [ R R ]
            [
              (names n (
                use n [
                  (nested (
                    X
                    // {
                      name = "extra";
                      includes = [ ];
                    }
                  ) (P n))
                ]
              ))
              (names n (
                use n [
                  (
                    P n
                    // {
                      extra = X // {
                        name = "extra";
                        includes = [ ];
                      };
                    }
                  )
                ]
              ))
            ];
        # a re-export: an added entry with the name of ANOTHER source's option is refused now, because the evidence is per aspect; same with `a // b`: a warning
        reexport-name = is R (
          names n (
            use n [
              (
                let
                  v =
                    (use n [
                      (Popt n)
                      PB
                    ]).tools;
                in
                v
                // {
                  other = v.other // {
                    extra = X;
                  };
                }
              )
            ]
          )
        );
        joined-name = is R (
          names n (
            use n [
              (
                (
                  PB
                  // {
                    other = PB.other // {
                      extra = X;
                    };
                  }
                )
                // Popt n
              )
            ]
          )
        );
        # an entry added at home to a foreign aspect: refused at home, so it can no longer get lost at the publisher
        lost-before = is [ R R ] (
          let
            h =
              (run n [
                (ns n [ ])
                {
                  tools.web = (P n).web // {
                    extra = X;
                  };
                }
              ]).tools;
          in
          [
            (names n (use n [ h ]))
            (dig (h.web.extra ? nixos))
          ]
        );
        # the same loss in ordinary aspects, without any namespace, on main
        ordinary = is [ "web" ] (
          b.attrNames (
            o.g.aspects.flatten
              (run o [
                {
                  aspects.web = (P o).web // {
                    extra = X;
                  };
                }
              ]).aspects
          )
        );
        # an aspect that contains itself: as today
        cycle = is (all (names o (use o [ (Cyc o) ]))) (four (p: c: names c (use c [ (Cyc p) ])));
        cycle-edit = is R (
          names n (
            use n [
              (
                let
                  v = Cyc n;
                in
                v
                // {
                  web = v.web // {
                    other = X;
                  };
                }
              )
            ]
          )
        );
        # a framework's own field a plain importer does not declare: refused; the message names the field
        field = is R (
          names n (
            use n [
              (run n [
                (n.S.mkNamespace {
                  name = "tools";
                  fields.policies = opt (T.lazyAttrsOf T.raw);
                })
                (write n A0 sh)
              ]).tools
            ]
          )
        );
        # a finished aspect put at another place, with something added inside: nobody recorded that place, so a warning
        grafted = is R (
          names n (
            use n [
              (
                let
                  v = P n;
                in
                v
                // {
                  web = v.web // {
                    more = v.ed // {
                      deeper = X;
                    };
                  };
                }
              )
            ]
          )
        );
        replaced-force = is R (names n (use n [ (nested (M.mkForce X) (P n)) ]));
        lazy-publisher = is [ "W" ] (
          content
            (use n [
              (pub n [
                {
                  tools = {
                    web = raw "W";
                    ed = throw "opened";
                  };
                }
              ])
            ]).tools.web
        );
        # ---- ADDENDUM: the evidence travels with each finished aspect
        # lawful edits
        swapped =
          is
            [
              two
              [ "X" ]
            ]
            (
              let
                c = use n [ (P n // { web = (Own n).web; }) ];
              in
              [
                (names n c)
                c.tools.web.extra.nixos.data
              ]
            );
        null-option =
          is
            [
              [ "web" ]
              [ "X" ]
            ]
            (
              let
                c = use n [
                  (editweb Pnull (_: {
                    extra = X;
                  }))
                ];
              in
              [
                (names n c)
                c.tools.web.extra.nixos.data
              ]
            );
        # the same one level down; the other way round; an entry added to the swapped aspect is still refused
        swapped-nested =
          is
            [
              [
                "ed"
                "web"
                "web/sub"
              ]
              [ "X" ]
            ]
            (
              let
                v = deep' n;
                c = use n [
                  (
                    v
                    // {
                      web = v.web // {
                        sub = (pub n [ { tools.web.sub = ownBody; } ]).web.sub;
                      };
                    }
                  )
                ];
              in
              [
                (names n c)
                c.tools.web.sub.extra.nixos.data
              ]
            );
        swapped-added = is R (
          names n (
            use n [
              (
                P n
                // {
                  web = (Own n).web // {
                    other = X;
                  };
                }
              )
            ]
          )
        );
        swapped-old = is [ "ed" "web" ] (names n (use n [ (P n // { web = (Own o).web; }) ]));
        other-name = is [ "ed" "mine" "web" ] (names n (use n [ (P n // { mine = (Own n).web; }) ]));
        swap-home = is [ "web" ] (
          names n (
            run n [
              (ns n [ ])
              { tools.web = (Own n).web; }
            ]
          )
        );
        null-home = is [ "web" ] (
          names n (
            run n [
              (ns n [ ])
              {
                tools.web = Pnull.web // {
                  extra = X;
                };
              }
            ]
          )
        );
        # a nested aspect replaced by an unfinished one, and data replaced by a set: the first is refused, the second stays data
        sub-unfinished = is R (
          names n (
            use n [
              (editweb (deep' n) (_: {
                sub = X;
              }))
            ]
          )
        );
        text-set = is two (
          names n (
            use n [
              (editweb
                (pub n [
                  {
                    tools = A0 // {
                      web = raw "W" // {
                        note = "text";
                      };
                    };
                  }
                ])
                (_: {
                  note = X;
                })
              )
            ]
          )
        );
        # what the message says works: declare the option, or write the aspect in a module
        declared = is [ "ed" "web" ] (
          names n (
            run n [
              (ns n [ (nested X (P n)) ])
              decl
            ]
          )
        );
        # evidence survives an old flake in the middle, and an old consumer that extends the aspect
        old-middle =
          is
            [
              R
              [ "X" ]
            ]
            [
              (names n (use n [ (nested X (chain o 1 (P n))) ]))
              (use n [ (chain o 1 (Own n)) ]).tools.web.extra.nixos.data
            ];
        old-extends =
          is
            [
              three
              [
                "L"
                "W"
              ]
            ]
            (
              let
                c = run o [
                  (ns o [ (P n) ])
                  {
                    tools.web = {
                      nixos.data = [ "L" ];
                      extra = X;
                    };
                  }
                ];
              in
              [
                (names o c)
                (b.sort b.lessThan (content c.tools.web))
              ]
            );
        two-extended = is [ "L" "W" "W" ] (
          b.sort b.lessThan (
            content
              (run n [
                (ns n [
                  (P n)
                  (P n)
                ])
                { tools.web.nixos.data = [ "L" ]; }
              ]).tools.web
          )
        );
        # edits of nested values
        updates =
          is
            [
              R
              R
              R
              [ "web" ]
            ]
            (
              map (v: names n (use n [ v ])) [
                (rec' (P n) { web.extra = X; })
                (b.mapAttrs (_: v: if v ? includes then v // { extra = X; } else v) (P n))
                (nested X (chain n 3 (P n)))
                (b.mapAttrs (_: v: v) (Own n))
              ]
            );
        # nothing is opened: a broken neighbour, a broken option, broken class content
        unopened =
          is
            [
              [ "W" ]
              [ "W" ]
              [ "web" ]
            ]
            [
              (content (use n [ (P n // { ed = throw "neighbour"; }) ]).tools.web)
              (content
                (use n [
                  (pub n [
                    decl
                    {
                      tools.web = raw "W" // {
                        extra = throw "option";
                      };
                    }
                  ])
                ]).tools.web
              )
              (names n (use n [ (pub n [ { tools.web = raw (throw "content"); } ]) ]))
            ];
        # readers see no difference: same nodes, ids, includes by value
        facts = is (all (factsOf o (use o [ (Inc o) ]))) (four (p: c: factsOf c (use c [ (Inc p) ])));
        # `meta` as an author sees it; an edit that rebuilds `meta` takes the evidence with it: a warning, not a refusal; one that adds to it keeps it
        meta-edit =
          is
            [
              [
                "ed"
                "web"
              ]
              R
            ]
            [
              (names n (
                use n [
                  (editweb (P n) (_: {
                    meta = { };
                    extra = X;
                  }))
                ]
              ))
              (names n (
                use n [
                  (editweb (P n) (w: {
                    meta = w.meta // {
                      owner = "me";
                    };
                    extra = X;
                  }))
                ]
              ))
            ];
        meta-read =
          is
            [
              [ "me" ]
              [ "me" ]
            ]
            (
              map
                (
                  x:
                  let
                    c = use x [
                      (pub n [
                        {
                          tools.web = raw "W" // {
                            meta.owner = "me";
                          };
                        }
                      ])
                    ];
                  in
                  [ c.tools.web.meta.owner ]
                )
                [
                  o
                  n
                ]
            );
        meta-extend = is [ "me" "me" ] (
          map
            (
              x:
              (run x [
                (ns x [ (P n) ])
                { tools.web.meta.owner = "me"; }
              ]).tools.web.meta.owner
            )
            [
              o
              n
            ]
        );
        aspect-keys = is true (b.attrNames (P n).web == b.attrNames (P o).web);
        # published names: nothing new beside the aspects
        top-names = is [ "classes" "ed" "schema" "web" ] (b.attrNames (P n));
        module-name = is R (
          dig (
            b.attrNames
              (run n [
                (ns n [ ])
                { tools._module = X; }
              ]).tools
          )
        );
        # an aspect (nested too) may carry any other name, also `published` and `args`
        free-names = is [ "web" "web/args" "web/namespace" "web/published" ] (
          names n (
            use n [
              (pub n [
                {
                  tools.web = raw "W" // {
                    published = X;
                    args = X;
                    namespace = X;
                  };
                }
              ])
            ]
          )
        );
      };
      editweb = v: f: v // { web = v.web // f v.web; };
      Pnull = pub n [
        {
          config.schema.aspect.options.extra = M.mkOption {
            type = T.raw;
            default = null;
          };
        }
        { tools.web = raw "W"; }
      ];
      deep' =
        x:
        pub x [
          {
            tools = A0 // {
              web = raw "W" // {
                sub = raw "S";
              };
            };
          }
        ];
      rec' =
        l: r:
        b.zipAttrsWith
          (
            k: vs:
            if b.length vs == 1 then
              b.head vs
            else if b.all b.isAttrs vs then
              rec' (b.head vs) (b.elemAt vs 1)
            else
              b.elemAt vs 1
          )
          [
            l
            r
          ];
      chain =
        x: i: v:
        if i == 0 then v else chain x (i - 1) (use x [ v ]).tools;
      Inc =
        x:
        pub x [
          ({ config, ... }: {
            tools = {
              web = raw "W" // {
                sub = raw "S";
              };
              ed.includes = [
                config.tools.web
                config.tools.web.sub
                (raw "I")
              ];
            };
          })
        ];
      factsOf =
        x: c:
        let
          f = x.g.aspects.graphFacts x.g.cnf (
            removeAttrs (whole x c) [
              "classes"
              "schema"
            ]
          );
        in
        dig [
          (b.attrNames f.nodeData)
          f.nodes
          (b.mapAttrs (_: v: v.id_hash or "-") f.nodeData)
        ];
      rawOpt = M.mkOption {
        type = T.raw;
        default = { };
      };
      ownBody = { config, ... }: {
        options.extra = rawOpt;
        config = {
          nixos.data = [ "W" ];
          extra = X;
        };
      };
      Own = x: pub x [ { tools.web = ownBody; } ];
      PB = pub n [ { tools.other = raw "O"; } ];
      Cyc =
        x:
        pub x [
          ({ config, ... }: {
            tools.web = {
              nixos.data = [ "W" ];
              loop = config.tools.web;
            };
          })
        ];
      three' = [
        "ed"
        "extra"
        "web"
      ];
      nested' =
        v:
        v
        // {
          web = v.web // {
            more = v.ed;
          };
        };
    in
    cells;
  edits =
    let
      mk = arm: cnf: {
        inherit g;
        S = g.aspects.mkAspectSchema cnf;
        new = arm != "gen";
      };
      c1 = {
        keySemantics.nixos.category = "class";
      };
      c2 = {
        keySemantics = {
          nixos.category = "class";
          darwin.category = "class";
        };
      };
      o = mk "new" c1 // {
        new = false;
      };
      n = mk "new" c1;
      n2 = mk "new" c2;
      M = o.g.M;
      T = M.types;
      try =
        v:
        let
          t = b.tryEval (b.deepSeq v v);
        in
        if t.success then t.value else "REFUSED";
      raw = x: { nixos.data = [ x ]; };
      X = raw "X";
      ex = {
        extra = X;
      };
      optn =
        d:
        M.mkOption {
          type = T.raw;
          default = d;
        };
      run =
        x: from: ms:
        (x.g.M.evalModuleTree { } (
          [
            { options.schema = x.S.schemaOption; }
            (x.S.mkAspectModule { })
            (
              if x.new then
                x.S.mkNamespace {
                  name = "tools";
                  inherit from;
                }
              else
                { config, ... }: {
                  options.tools = M.mkOption {
                    type = x.S.mkNamespaceType config;
                    default = { };
                  };
                  config.tools = M.mkMerge from;
                }
            )
          ]
          ++ ms
        )).config;
      names =
        x: c:
        try (b.attrNames (x.g.aspects.flatten (if x.new then c.namespace.tools.aspects else c.tools)));
      W = x: (run x [ ] [ { tools.web = raw "W"; } ]).tools.web;
      H = m: names n (run n [ ] [ m ]);
      line =
        x: len:
        (run x
          [ ]
          [
            ({ config, ... }: {
              tools = b.listToAttrs (
                b.genList (i: {
                  name = "a${toString i}";
                  value = raw i // {
                    includes = if i == 0 then [ ] else [ config.tools."a${toString (i - 1)}" ];
                  };
                }) len
              );
            })
          ]
        ).tools;
      size = x: len: b.stringLength (b.toJSON (line x len)."a${toString (len - 1)}");
      boom = {
        config.schema.aspect.options.boom = optn null;
      };
      cells = {
        # size of the last aspect of a line, each including the one before by value: linear, and at most 1.25 times today
        size = is [ true true true true ] (
          map (l: 4 * size n l <= 5 * size o l) [
            1
            4
            8
            12
          ]
        );
        size-linear = is true (size n 12 == 12 * size n 1 || size n 12 <= 13 * size n 1);
        size-reexport = is true (
          let
            v = (run n [ (line n 12) ] [ ]).tools.a11;
          in
          b.stringLength (b.toJSON v) == size n 12
        );
        # a class that only the publisher knows: served, also after a re-export
        foreign-class =
          is
            [
              [ "web" ]
              true
            ]
            (
              let
                P =
                  (run n2
                    [ ]
                    [
                      {
                        tools.web = raw "W" // {
                          darwin.data = [ "D" ];
                        };
                      }
                    ]
                  ).tools;
                r = run n [ (run n [ P ] [ ]).tools ] [ ];
              in
              [
                (names n r)
                (try (r.tools.web.darwin != null))
              ]
            );
        # four silent cases and four more: served as before, now with a warning each (counted)
        warn-old = is [ "web" ] (H {
          tools.web = W o // ex;
        });
        warn-ordinary-other = is [ "web" ] (H {
          tools.web = (run n [ ] [ { aspects.web = raw "W"; } ]).aspects.web // ex;
        });
        warn-ordinary-own = is [ "web" ] (
          H (
            { config, ... }: {
              aspects.base = raw "W";
              tools.web = config.aspects.base // ex;
            }
          )
        );
        warn-meta-rebuilt = is [ "web" ] (H {
          tools.web = W n // ex // { meta.owner = "me"; };
        });
        warn-if = is [ "web" ] (H {
          tools.web = M.mkIf true (W o // ex);
        });
        warn-force = is [ "web" ] (H {
          tools.web = M.mkForce (W o // ex);
        });
        warn-nested = is [ "web" "web/sub" ] (H {
          tools.web = raw "W" // {
            sub = (W o) // ex;
          };
        });
        # the copy copied again inside the namespace: must not recurse
        warn-twice = is [ "base" "web" ] (
          H (
            { config, ... }: {
              tools.base = W o // ex;
              tools.web = config.tools.base;
            }
          )
        );
        # another aspect of this flake depends on an option of the old flake that is being read: must not recurse
        warn-depends = is [ "b" "web" ] (
          names n (
            run n
              [
                (run o
                  [ ]
                  [
                    { config.schema.aspect.options.on = optn { }; }
                    {
                      tools.web = raw "W" // {
                        on.enable = true;
                      };
                    }
                  ]
                ).tools
              ]
              [ ({ config, ... }: { tools.b = M.mkIf config.tools.web.on.enable (raw "B"); }) ]
          )
        );
        # the re-exported unknown entry stays unknown for the next importer
        warn-passed-on = is [ "web" ] (
          names n (run n [ (run n [ ] [ { tools.web = W o // ex; } ]).tools ] [ ])
        );
        # quiet
        quiet-old-plain = is [ "web" ] (H {
          tools.web = W o;
        });
        quiet-own-option = is [ "web" ] (H {
          tools.web = { config, ... }: {
            options.extra = optn { };
            config = raw "W" // ex;
          };
        });
        quiet-extended = is [ "web" "web/extra" ] (
          names n (
            run n
              [ ]
              [
                { tools.web = W o // ex; }
                { tools.web.nixos.data = [ "L" ]; }
              ]
          )
        );
        quiet-from-old = is [ "web" ] (
          names n (
            run n [ (run o [ ] [ { tools.web = raw "W"; } ]).tools ] [ { tools.web.nixos.data = [ "L" ]; } ]
          )
        );
        # refused as before, also for an entry added to a copy that was already taken over
        refused =
          is
            [ "REFUSED" "REFUSED" ]
            [
              (H { tools.web = W n // ex; })
              (names n (
                run n
                  [
                    (
                      let
                        v = (run n [ ] [ { tools.web = W o; } ]).tools;
                      in
                      v // { web = v.web // ex; }
                    )
                  ]
                  [ ]
              ))
            ];
        # advice followed literally: a set lands; a function goes to `includes` as a node of its own, so `web/extra` does not exist
        advice-set = is [ "web" "web/extra" ] (
          names n (run n [ (run n [ ] [ { tools.web = raw "W"; } ]).tools ] [ { tools.web.extra = X; } ])
        );
        advice-function =
          is
            [
              [
                "web"
                "web/extra"
              ]
              0
            ]
            (
              let
                c =
                  run n
                    [ (run n [ ] [ { tools.web = raw "W"; } ]).tools ]
                    [ { tools.web = { config, ... }: { extra = X; }; } ];
              in
              [
                (names n c)
                (b.length c.tools.web.includes)
              ]
            );
        # reading opens nothing; forcing the whole `meta` opens the undeclared neighbours
        unopened =
          is
            [
              "web"
              [
                "__typed"
                "aspect-chain"
                "loc"
              ]
            ]
            (
              let
                w =
                  (run n
                    [ ]
                    [
                      boom
                      {
                        tools.web = raw "W" // {
                          boom = throw "sibling";
                        };
                      }
                    ]
                  ).tools.web;
              in
              [
                (try w.name)
                (try (b.attrNames (removeAttrs w.meta [ "_module" ])))
              ]
            );
      };

    in
    cells;
  demand =
    let
      mk = arm: cnf: {
        inherit g;
        S = g.aspects.mkAspectSchema cnf;
        new = arm != "gen";
      };
      c1 = {
        keySemantics.nixos.category = "class";
      };
      o = mk "new" c1 // {
        new = false;
      };
      n = mk "new" c1;
      M = o.g.M;
      T = M.types;
      try =
        v:
        let
          t = b.tryEval (b.deepSeq v v);
        in
        if t.success then t.value else "REFUSED";
      raw = x: { nixos.data = [ x ]; };
      X = raw "X";
      ex = {
        extra = X;
      };
      optn =
        d:
        M.mkOption {
          type = T.raw;
          default = d;
        };
      runC =
        x: from: ms:
        let
          c =
            (x.g.M.evalModuleTree { } (
              [
                { options.schema = x.S.schemaOption; }
                (x.S.mkAspectModule { })
                (
                  if x.new then
                    x.S.mkNamespace {
                      name = "tools";
                      from = from c;
                    }
                  else
                    { config, ... }: {
                      options.tools = M.mkOption {
                        type = x.S.mkNamespaceType config;
                        default = { };
                      };
                      config.tools = M.mkMerge (from c);
                    }
                )
              ]
              ++ ms
            )).config;
        in
        c;
      run = x: from: runC x (_: from);
      names =
        x: c:
        try (b.attrNames (x.g.aspects.flatten (if x.new then c.namespace.tools.aspects else c.tools)));
      PO = run o [ ] [ { tools.web = raw "W"; } ];
      W = PO.tools.web;
      on = {
        config.schema.aspect.options.on = optn { enable = true; };
      };
      two = f: [
        (f o)
        (f n)
      ];
      both = w: [
        w
        w
      ];
      cells = {
        # an entry of the edited aspect refers to its neighbour: a copy, one that comes in through `from`, a nested one, one inside `mkIf`
        sibling = is (both [ "web" ]) (
          two (
            x:
            names x (
              run x
                [ ]
                [
                  ({ config, ... }: {
                    tools.web = W // {
                      extra = X;
                      more = config.tools.web.extra;
                    };
                  })
                ]
            )
          )
        );
        from = is (both [ "web" ]) (
          two (
            x:
            names x (
              runC x (c: [
                (
                  PO.tools
                  // {
                    web = W // {
                      extra = X;
                      more = c.tools.web.extra;
                    };
                  }
                )
              ]) [ ]
            )
          )
        );
        nested =
          is
            (both [
              "web"
              "web/sub"
            ])
            (
              two (
                x:
                names x (
                  run x
                    [ ]
                    [
                      ({ config, ... }: {
                        tools.web = W // {
                          extra = X;
                          sub = W // {
                            flag = config.tools.web.extra;
                          };
                        };
                      })
                    ]
                )
              )
            );
        if-inside =
          is
            (both [
              "web"
              "web/sub"
            ])
            (
              two (
                x:
                names x (
                  run x
                    [ ]
                    [
                      on
                      ({ config, ... }: {
                        tools.web = {
                          on.enable = true;
                          nixos.data = [ "W" ];
                          sub = M.mkIf config.tools.web.on.enable (raw "S");
                        };
                      })
                    ]
                )
              )
            );
        # the value itself, read alone
        value = is (both [ "X" ]) (
          two (
            x:
            (run x
              [ ]
              [
                ({ config, ... }: {
                  tools.web = W // {
                    extra = X;
                    more = config.tools.web.extra;
                  };
                })
              ]
            ).tools.web.more.nixos.data
          )
        );
      };
    in
    cells;
  evidence =
    let
      mk = arm: cnf: {
        inherit g;
        S = g.aspects.mkAspectSchema cnf;
        new = arm != "gen";
      };
      c1 = {
        keySemantics.nixos.category = "class";
      };
      o = mk "new" c1 // {
        new = false;
      };
      n = mk "new" c1;
      M = o.g.M;
      T = M.types;
      try =
        v:
        let
          t = b.tryEval (b.deepSeq v v);
        in
        if t.success then t.value else "REFUSED";
      raw = x: { nixos.data = [ x ]; };
      X = raw "X";
      ex = {
        extra = X;
      };
      optn =
        d:
        M.mkOption {
          type = T.raw;
          default = d;
        };
      runC =
        x: from: ms:
        let
          c =
            (x.g.M.evalModuleTree { } (
              [
                { options.schema = x.S.schemaOption; }
                (x.S.mkAspectModule { })
                (
                  if x.new then
                    x.S.mkNamespace {
                      name = "tools";
                      from = from c;
                    }
                  else
                    { config, ... }: {
                      options.tools = M.mkOption {
                        type = x.S.mkNamespaceType config;
                        default = { };
                      };
                      config.tools = M.mkMerge (from c);
                    }
                )
              ]
              ++ ms
            )).config;
        in
        c;
      run = x: from: runC x (_: from);
      names =
        x: c:
        try (b.attrNames (x.g.aspects.flatten (if x.new then c.namespace.tools.aspects else c.tools)));
      PO = run o [ ] [ { tools.web = raw "W"; } ];
      W = PO.tools.web;
      on = {
        config.schema.aspect.options.on = optn { enable = true; };
      };
      H = ms: names n (run n [ ] ms);
      web2 = [
        "web"
        "web/sub"
      ];
      kept = (run n [ ] [ { tools.web = W // ex; } ]).tools.web;
      txt =
        (run n
          [ ]
          [
            {
              tools.web = raw "W" // {
                note = "text";
              };
            }
          ]
        ).tools.web;
      call = a: (b.tryEval (b.seq (n.S.mkNamespace a) true)).success;
      many =
        (run o
          [ ]
          [
            { config.schema.aspect.options.opt = optn { }; }
            {
              tools = b.listToAttrs (
                b.genList (i: {
                  name = "a${toString i}";
                  value = raw "D";
                }) 16
              );
            }
          ]
        ).tools;
      cells = {
        # another imported aspect exists only if an unclassified entry says so: served, as today
        exists =
          is
            [
              [
                "b"
                "web"
              ]
              [
                "b"
                "web"
              ]
            ]
            (
              map
                (
                  x:
                  names x (
                    runC x (c: [
                      (
                        PO.tools
                        // {
                          web = W // {
                            on2.enable = true;
                          };
                        }
                        // {
                          b = if c.tools.web.on2.enable then W else W;
                        }
                      )
                    ]) [ ]
                  )
                )
                [
                  o
                  n
                ]
            );
        gap-function = is web2 (H [ { tools.web = { config, ... }: { sub = W // ex; }; } ]);
        gap-replaced = is [ "web" ] (H [
          {
            tools.web = kept // {
              extra = raw "o";
            };
          }
        ]);
        gap-text = is [ "web" ] (H [
          {
            tools.web = txt // {
              note = X;
            };
          }
        ]);
        # an old flake with one broken aspect: an option of ANOTHER aspect is served, as today, also through a copy beside it
        broken = is [ true true ] (
          map
            (
              x:
              (run x
                [
                  (run o
                    [ ]
                    [
                      { config.schema.aspect.options.opt = optn { enable = true; }; }
                      {
                        tools = {
                          web = raw "W";
                          bad = throw "a broken aspect of the old flake";
                        };
                      }
                    ]
                  ).tools
                ]
                [ ]
              ).tools.web.opt.enable
            )
            [
              o
              n
            ]
        );
        # the decided spelling: shared parts at `namespace`, and no second spelling `gen.namespace`
        spelling = is [ true false ] (
          let
            c =
              run n
                [ ]
                [
                  {
                    tools.web = raw "W";
                    namespace.tools.classes.box.description = "Box";
                  }
                ];
          in
          [
            (c.namespace.tools.classes.box.description == "Box")
            (c ? gen)
          ]
        );
        # quiet: unedited text, an option of its own inside a function, a nested aspect, a key with a dot and a slash
        quiet-text = is [ "web" ] (H [ { tools.web = txt; } ]);
        quiet-own = is [ "web" "web/sub" "web/sub/low" ] (H [
          {
            tools.web = { config, ... }: {
              options.extra = optn { };
              config = {
                extra = X;
                sub = raw "S" // {
                  low = raw "L";
                };
              };
            };
          }
        ]);
        quiet-dotted = is 2 (
          b.length (H [
            {
              tools."a.b/c" = raw "W" // {
                sub = raw "S";
              };
            }
          ])
        );
        # an old flake of 16 aspects through two new ones: one message per namespace, not one per aspect
        passed-on = is 16 (b.length (names n (run n [ (run n [ many ] [ ]).tools ] [ ])));
        # the door: an unknown argument, and no name, are refused at the call; the three known ones pass
        door = is [ false false true true ] (
          map call [
            {
              name = "t";
              under = [ "x" ];
            }
            { from = [ ]; }
            { name = "t"; }
            {
              name = "t";
              from = [ ];
              fields = { };
            }
          ]
        );
      };
    in
    cells;
  sizes =
    let
      mk = arm: {
        inherit g;
        S = g.aspects.mkAspectSchema g.cnf;
        new = arm != "gen";
      };
      o = mk "gen";
      n = mk "new";
      M = o.g.M;
      line =
        x: len:
        ((x.g.M.evalModuleTree { } [
          { options.schema = x.S.schemaOption; }
          (x.S.mkAspectModule { })
          (
            if x.new then
              x.S.mkNamespace { name = "tools"; }
            else
              { config, ... }: {
                options.tools = M.mkOption {
                  type = x.S.mkNamespaceType config;
                  default = { };
                };
              }
          )
          ({ config, ... }: {
            tools = b.listToAttrs (
              b.genList (i: {
                name = "a${toString i}";
                value = {
                  nixos.data = [ i ];
                  includes = if i == 0 then [ ] else [ config.tools."a${toString (i - 1)}" ];
                };
              }) len
            );
          })
        ]).config.tools
        )."a${toString (len - 1)}";
    in
    map
      (
        l:
        map (x: b.stringLength (b.toJSON (line x l))) [
          o
          n
        ]
      )
      [
        1
        4
        8
        12
      ];
  stock =
    let
      mk = arm: {
        inherit g;
        S = g.aspects.mkAspectSchema g.cnf;
        new = arm != "gen";
      };
      o = mk "gen";
      n = mk "new";
      M = o.g.M;
      T = M.types;
      try =
        v:
        let
          t = b.tryEval (b.deepSeq v v);
        in
        if t.success then t.value else "REFUSED";
      raw = x: { nixos.data = [ x ]; };
      X = raw "X";
      gen = x: ms: (x.g.M.evalModuleTree { } ms).config;
      np = x: ms: (lib.evalModules { modules = ms; }).config;
      sys = x: [
        { options.schema = x.S.schemaOption; }
        (x.S.mkAspectModule { })
      ];
      ns =
        x: from:
        if x.new then
          x.S.mkNamespace {
            name = "tools";
            inherit from;
          }
        else
          { config, ... }: {
            options.tools = M.mkOption {
              type = x.S.mkNamespaceType config;
              default = { };
            };
            config.tools = M.mkMerge from;
          };
      run =
        E: x: from: ms:
        E x (sys x ++ [ (ns x from) ] ++ ms);
      web = {
        tools.web = raw "W";
      };
      rawO =
        d:
        M.mkOption {
          type = T.raw;
          default = d;
        };
      own = {
        tools.web = { config, ... }: {
          options.extra = rawO { };
          config = {
            nixos.data = [ "W" ];
            extra = X;
          };
        };
      };
      names =
        x: c:
        try (b.attrNames (x.g.aspects.flatten (if x.new then c.namespace.tools.aspects else c.tools)));
      data =
        a:
        try (
          b.sort b.lessThan
            (lib.evalModules {
              modules = [
                {
                  options.data = lib.mkOption {
                    type = lib.types.listOf lib.types.str;
                    default = [ ];
                  };
                }
                a.nixos
              ];
            }).config.data
        );
      ed = v: f: v // { web = v.web // f; };
      P = E: x: (run E x [ ] [ web ]).tools;
      all = f: {
        gen-gen = f gen gen;
        np-np = f np np;
        gen-np = f gen np;
        np-gen = f np gen;
      };
    in
    {
      today-plain = all (
        p: c:
        let
          r = run c o [ (P p o) ] [ ];
        in
        [
          (names o r)
          (data r.tools.web)
        ]
      );
      plain = all (
        p: c:
        let
          r = run c n [ (P p n) ] [ ];
        in
        [
          (names n r)
          (data r.tools.web)
        ]
      );
      added = all (p: c: names n (run c n [ (ed (P p n) { extra = X; }) ] [ ]));
      own = all (
        p: c:
        let
          r = run c n [ (run p n [ ] [ own ]).tools ] [ ];
        in
        [
          (names n r)
          (try r.tools.web.extra.nixos.data)
        ]
      );
      swapped = all (
        p: c:
        let
          r = run c n [ (P p n // { web = (run p n [ ] [ own ]).tools.web; }) ] [ ];
        in
        [
          (names n r)
          (try r.tools.web.extra.nixos.data)
        ]
      );
      null = all (
        p: c:
        let
          r =
            run c n
              [
                (ed
                  (run p n
                    [ ]
                    [
                      web
                      { config.schema.aspect.options.extra = rawO null; }
                    ]
                  ).tools
                  { extra = X; }
                )
              ]
              [ ];
        in
        [
          (names n r)
          (try r.tools.web.extra.nixos.data)
        ]
      );
      two-sources = all (p: c: data (run c n [ (P p n) (P p n) ] [ ]).tools.web);
      extend = all (p: c: data (run c n [ (P p n) ] [ { tools.web.nixos.data = [ "L" ]; } ]).tools.web);
      home = all (
        p: c:
        names n (
          run c n
            [ ]
            [
              {
                tools.web = (P p n).web // {
                  extra = X;
                };
              }
            ]
        )
      );
      reserved = all (p: c: try (b.attrNames (run c n [ ] [ { tools.classes = X; } ]).tools));
      into-old = all (
        p: c:
        let
          r = run c o [ (P p n) ] [ { tools.web.nixos.data = [ "L" ]; } ];
        in
        [
          (names o r)
          (data r.tools.web)
        ]
      );
      # a plain nixpkgs submodule that takes the finished `meta` as a definition, alone and twice
      meta-plain =
        map
          (
            x:
            let
              t =
                c:
                try
                  (b.removeAttrs
                    (lib.evalModules {
                      modules = [
                        {
                          options.m = lib.mkOption {
                            type = lib.types.submodule { freeformType = lib.types.lazyAttrsOf lib.types.raw; };
                          };
                        }
                        { m = (P gen x).web.meta; }
                      ]
                      ++ c;
                    }).config.m
                    [ ]
                  ).aspect-chain;
            in
            [
              (t [ ])
              (t [ { m.owner = "me"; } ])
              (t [ { m = (P gen x).web.meta; } ])
            ]
          )
          [
            o
            n
          ];
      meta-freeform =
        map
          (
            x:
            try (
              b.attrNames
                (lib.evalModules {
                  modules = [
                    { options.m = lib.mkOption { type = lib.types.lazyAttrsOf lib.types.raw; }; }
                    { m = (P gen x).web.meta; }
                  ];
                }).config.m
            )
          )
          [
            o
            n
          ];
      # an old aspect copied by hand, and the size by value, under both engines
      home-old = all (
        p: c:
        names n (
          run c n
            [ ]
            [
              {
                tools.web = (P p o).web // {
                  extra = X;
                };
              }
            ]
        )
      );
      size =
        map
          (
            E:
            let
              v =
                (run E n
                  [ ]
                  [
                    ({ config, ... }: {
                      tools = b.listToAttrs (
                        b.genList (i: {
                          name = "a${toString i}";
                          value = raw i // {
                            includes = if i == 0 then [ ] else [ config.tools."a${toString (i - 1)}" ];
                          };
                        }) 12
                      );
                    })
                  ]
                ).tools.a11;
            in
            b.stringLength (b.toJSON v) < 5000
          )
          [
            gen
            np
          ];
    };

  want = b.fromJSON (b.readFile ./namespace-stock.json) // {
    home-old = b.listToAttrs (
      map
        (name: {
          inherit name;
          value = [ "web" ];
        })
        [
          "gen-gen"
          "np-np"
          "gen-np"
          "np-gen"
        ]
    );
    size = [
      true
      true
    ];
  };
  actual = b.fromJSON (b.toJSON stock);
in
{
  inherit
    publication
    edits
    demand
    evidence
    ;
  inherit metadata;
  mounted = b.mapAttrs (name: expected: is expected actual.${name}) want;
  # 51 more for each aspect than 342: what its type says of it at `meta.__typed` (lib/typed-with.nix)
  size = is [ 393 1572 3144 4728 ] (map (row: b.elemAt row 1) sizes);
}
