# gen-schema integration: mkAspectSchema wraps aspectType for gen-schema's
# kind-level infrastructure (collections, introspection, extension).
# Ported: genSchema is the pure (gen-merge-backed) gen-schema; types/mkOption come from gen-merge.
{
  prelude,
  cnfDoor,
  merge,
  genSchema,
  aspectType,
  schemaRoot,
  keyLawsOf,
  mkIsModuleFn,
  aspectIdentity,
  canTake,
  keyCategory,
  keyedConstruction,
  constructionKey,
  constructionPayload,
}:
let
  t = merge.types;
  inherit (import ./cnf.nix) extendCnf cnfKeys;
  # The two options doors' specs (den-hoag-7gp66 P2 L5: `args:` doors move to `prelude.door`, shape
  # unchanged, contract published), bound once here rather than per `mkAspectSchema cnf`.
  aspectOptionDoor = prelude.door {
    name = "gen-aspects.mkAspectSchema.mkAspectOption";
    optional = [ "providerPrefix" ];
  };
  aspectModuleDoor = prelude.door {
    name = "gen-aspects.mkAspectSchema.mkAspectModule";
    optional = [ "providerPrefix" ];
  };
  # A source's declared origin (ADR-0034) is written at the schema or at a door. Asked only of a
  # schema that has one, by a door that writes one: repeating the schema's agrees, and any other
  # value, `[ ]` included, is refused. A door that omits it takes the schema's unread: compared
  # there, a prefix taken from `name` or `config` would be forced while the option is declared.
  agreedPrefix =
    door: written: opts:
    if (opts.providerPrefix or written) == written then
      written
    else
      throw "gen-aspects: ${door}: `providerPrefix` is written twice and the two differ: ${builtins.toJSON written} at `mkAspectSchema`, ${builtins.toJSON opts.providerPrefix} at this call. Declare it once, or give `mkAspectSchema` none and write each source's own prefix at its call: `${door} { providerPrefix = …; }`.";
  # The entry reservation rides on a functor's record (den-hoag-r05lc), which only a gen-merge
  # publishing it in `moduleSyntax.functorRecord` reads; any other would drop it silently. Bound
  # once, as gen-schema binds its own pairing test.
  mergeReadsRecordReservation = builtins.elem "__reservedKeys" (
    merge.moduleSyntax.functorRecord or [ ]
  );

  # Bound ONCE, outside the per-cnf function: it reads no cnf, and gen-schema's entry type compares
  # it as a sealed component by value, so a per-call lambda would make two schemas over one cnf two
  # constructions (den-hoag-bfc0k).
  mkType =
    {
      kindModule,
      collections,
      defs ? [ ],
      kind,
    }:
    let
      # Build a module from caller-declared defs on the schema kind entry
      # (e.g. options.priority = mkOption {...}). These defs extend each
      # aspect instance with the declared options.
      #
      # A def's TOP-LEVEL key naming an mkAspectSchema construction formal (`cnfKeys`) refuses by
      # name (den-hoag-q17cc): every def here is handed to the instance evaluation whole, so the key
      # would land on every aspect as a nested aspect while the kind's own formal stays what the
      # constructor fixed. gen-schema refuses its own formals first (`collections`, `keySemantics`
      # are in both sets), because its check wraps this whole result. A module the def IMPORTS is
      # reached at gen-merge's collector instead (den-hoag-8x97u): the modules built here carry
      # `reservation`, below, so each write meets exactly one of the two doors.
      formalNamed = prelude.concatMap (
        d: if builtins.isAttrs d.value then builtins.filter (k: d.value ? ${k}) cnfKeys else [ ]
      ) defs;
      # A def that is a function or a path is a MODULE, imported whole as gen-schema's default branch
      # and nixpkgs' submodule type do (den-hoag-ndwvn); only an attrset def can be inspected above.
      defsModules =
        if formalNamed != [ ] then
          throw "gen-aspects: kind '${kind}': declaration key '${builtins.head formalNamed}' is an mkAspectSchema construction formal — it is fixed by `mkAspectSchema { ${builtins.head formalNamed} = …; }`, and written on a kind entry it is not read as one; pass it there, or write `config.${builtins.head formalNamed}` for an instance field of that name, which a `closedKeys` schema must declare or list in `freeformKeys`"
        else
          map
            (
              d:
              if builtins.isAttrs d.value && !(d.value ? __functor || d.value ? imports || d.value ? require) then
                d.value
              else
                {
                  __reservedKeys = reservation;
                  __functionArgs = { };
                  __functor =
                    _: _:
                    if !mergeReadsRecordReservation then
                      throw "gen-aspects: kind '${kind}' reserves its construction formals in every module its entry imports, on the record of the module it wraps each definition in (`__reservedKeys'), and the gen-merge it is evaluated with does not read that record (its `moduleSyntax.functorRecord' does not list `__reservedKeys'). gen-aspects requires a gen-merge reading the reservation off a functor module's record; update the gen-merge input gen-aspects is built with."
                    else if d.value ? __functor || !(builtins.isAttrs d.value) then
                      { imports = [ d.value ]; }
                    else
                      d.value;
                }
            )
            (
              builtins.filter (
                d: builtins.isAttrs d.value || builtins.isFunction d.value || builtins.isPath d.value
              ) defs
            );
      # THE IMPORTS-ROUTE RESERVATION (den-hoag-8x97u). The instance modules here (`__defsModule`
      # and the functor's `allModules`) are built by this library, not gen-schema, so it marks them
      # itself with gen-merge's `__reservedKeys`: `cnfKeys` with this library's text, united with
      # gen-schema's `entryReservation kind` (its formals, its published names, and the kind shape the
      # `inherits` alias reads, exempt), gen-schema's text winning on the shared names as its door
      # does on direct defs. The marker rides on the RECORD of a functor wrapping each def, never in a
      # module's content (den-hoag-r05lc): the kind value is a module a foreign evaluator also imports,
      # and nixpkgs applies the functor and reads only its result. An attrset def is that result; a
      # function, functor or path def is imported by it. An attrset def naming no `imports` or
      # `require` imports nothing, so the reservation has nothing to scope and it is passed as it
      # stands: the wrapper is applied once per instance, and only where it has work.
      reservation =
        let
          r = genSchema.entryReservation kind;
        in
        r
        // {
          names =
            builtins.listToAttrs (
              map (f: {
                name = f;
                value = "gen-aspects: kind '${kind}': declaration key '${f}' is an mkAspectSchema construction formal, written in a module this kind entry imports — it is fixed by `mkAspectSchema { ${f} = …; }`, and written there it is not read as one; pass it there, or write `config.${f}` for an instance field of that name, which a `closedKeys` schema must declare or list in `freeformKeys`";
              }) cnfKeys
            )
            // r.names;
        };
      allModules = defsModules ++ prelude.optional (kindModule != null) kindModule;
    in
    # Return a merged VALUE (not a type). This is what config.schema.aspect
    # evaluates to. __functor makes it importable as a module.
    # __defsModule carries schema-declared options for mkAspectModule to inject.
    {
      __functor =
        _:
        { ... }:
        {
          imports = allModules;
        };
      inherit kind;
    }
    // collections
    // prelude.optionalAttrs (defsModules != [ ]) {
      __defsModule = {
        imports = defsModules;
      };
    };
in
{
  mkAspectSchema = cnfDoor prelude "gen-aspects.mkAspectSchema" (
    cnf:
    let
      aspectsRoot = schemaRoot (keyLawsOf cnf);
      # A collection named for a construction formal would make that formal's key on a kind entry
      # read as a collection, and the door in `mkType` would no longer see it.
      formalCollections = builtins.filter (k: cnf.collections ? ${k}) cnfKeys;
      # A collection named for a key `mkType` writes onto the kind value would be replaced by it, its
      # value lost without a word.
      writtenCollections = builtins.filter (k: cnf.collections ? ${k}) [ "__defsModule" ];
      schemaOpt =
        if formalCollections != [ ] then
          throw "gen-aspects: mkAspectSchema: collection '${builtins.head formalCollections}' is reserved — it is an mkAspectSchema construction formal"
        else if writtenCollections != [ ] then
          throw "gen-aspects: mkAspectSchema: collection '${builtins.head writtenCollections}' is reserved — the aspect kind value writes it"
        else
          genSchema.mkSchemaOption {
            collections = cnf.collections;
            # Record per-key semantics opaquely on each schema entry (load-bearing introspection).
            keySemantics = cnf.keySemantics;
            inherit mkType;
          };
    in
    let
      # ONE builder for the `schemaDefs` term, read by both module doors (den-hoag-nwshf G1).
      schemaDefsOf = config: {
        term = "config.schema.aspect.__defsModule";
        module = {
          imports = prelude.optional (
            config ? schema && config.schema ? aspect && config.schema.aspect ? __defsModule
          ) config.schema.aspect.__defsModule;
        };
      };
    in
    {
      schemaOption = schemaOpt;

      # cnf-closed classification surface: `schema.keyCategory key` reads a key's category against THIS
      # schema's keySemantics (the single-authority read; see lib/types.nix keyCategory).
      keyCategory = keyCategory cnf;

      # Two options doors (every field optional, the set closed), each a `prelude.door` refusing an
      # unknown field by name at the call rather than inside the type, where a native closed formal
      # refused it uncatchably.
      mkAspectOption = aspectOptionDoor (
        opts:
        let
          providerPrefix =
            if !(opts ? providerPrefix) then
              cnf.providerPrefix
            else if cnf.providerPrefix == [ ] then
              opts.providerPrefix
            else
              agreedPrefix "mkAspectOption" cnf.providerPrefix opts;
        in
        # the refusal is the call's, before any aspect is read
        assert !(opts ? providerPrefix) || cnf.providerPrefix == [ ] || providerPrefix != null;
        merge.mkOption {
          description = "Aspects";
          default = { };
          # aspectsRoot (re-rooting container) → nested aspect identity is container-relative (A-IDENT 2b).
          type = aspectsRoot cnf { inherit providerPrefix; };
        }
      );

      # mkAspectModule is a NixOS module that declares options.aspects and
      # options.schema together, lazily threading schema-declared options
      # (e.g. options.priority on schema.aspect) into each aspect instance.
      # Use instead of mkAspectOption when schema extension should propagate
      # to instances.
      mkAspectModule = aspectModuleDoor (
        opts:
        let
          providerPrefix =
            if !(opts ? providerPrefix) then
              cnf.providerPrefix
            else if cnf.providerPrefix == [ ] then
              opts.providerPrefix
            else
              agreedPrefix "mkAspectModule" cnf.providerPrefix opts;
        in
        assert !(opts ? providerPrefix) || cnf.providerPrefix == [ ] || providerPrefix != null;
        # keyed by its construction (the cnf and `providerPrefix`; `schemaDefs` is the one term
        # `schemaDefsOf` states), so one construction imported twice is one module
        # the reference key rides the record only (`__keyEq.key`), so a module that applies this
        # record to its own arguments (a federated redeclaration) states no key a foreign evaluator
        # would dedup by
        (
          let
            payload = constructionPayload "gen-aspects.mkAspectModule" (
              extendCnf cnf { inherit providerPrefix; }
            );
            r = keyedConstruction "gen-aspects-aspect-module" payload;
          in
          f:
          let
            k = r f;
          in
          k
          // {
            __keyEq = k.__keyEq // {
              key = constructionKey "gen-aspects-aspect-module" payload;
            };
          }
        )
          (
            { config, ... }:
            {
              options.aspects = merge.mkOption {
                description = "Aspects";
                default = { };
                # aspectsRoot (re-rooting container) → nested aspect identity is container-relative (A-IDENT 2b).
                type = aspectsRoot cnf {
                  inherit providerPrefix;
                  # Lazily inject schema-declared option modules into every instance.
                  # config.schema.aspect.__defsModule carries the merged module built
                  # from caller defs on the schema kind entry (e.g. options.priority).
                  # Stated as a term, not appended to `aspectModules`: the type relation must
                  # not read `config` (lib/cnf.nix `schemaDefs`).
                  schemaDefs = schemaDefsOf config;
                };
              };
            }
          )
      );

      # `config` is the enclosing evaluation's config: a namespace's aspects are of the one `aspect`
      # kind, so they read that evaluation's kind extensions, the same `schemaDefs` term
      # `mkAspectModule` threads (ADR-0012 clause 1: a kind is one declared datum). POSITIONAL
      # (den-hoag-7gp66 P2 L5, rule 4): the one required field is the operand itself, so its arity is
      # structural and the P1 record check retires.
      mkNamespaceType =
        config:
        let
          defs.schemaDefs = schemaDefsOf config;
        in
        merge.submodule (
          { name, ... }:
          {
            options.schema = merge.mkOption {
              description = "Namespace schema";
              default = { };
              type = merge.submodule {
                freeformType = t.lazyAttrsOf t.deferredModule;
              };
            };
            options.classes = merge.mkOption {
              description = "Class declarations";
              default = { };
              type = t.lazyAttrsOf t.raw;
            };
            # aspectsRoot (re-rooting) → aspect identity is relative to the namespace's aspect root (A-IDENT 2b).
            freeformType = aspectsRoot cnf ({ providerPrefix = [ name ]; } // defs);
          }
        );

      # One constructor for a namespace (lib/namespace.nix): declares it, imports others, joins what is published.
      mkNamespace =
        prelude.door
          {
            name = "gen-aspects.mkAspectSchema.mkNamespace";
            required = [ "name" ];
            optional = [
              "from"
              "fields"
            ];
          }
          (
            import ./namespace.nix {
              inherit merge;
              # the root is built where its construction is extended, in one step
              aspectsRoot = root: root;
              extendCnf = aspectsRoot;
              inherit (import ./walk.nix) isGuardLeaf;
              structuralKeys = (import ./cnf.nix).nativeStructuralKeys;
              # `builtins.warn` where the evaluator has it, a trace otherwise, as in facts.nix
              warn = builtins.warn or (msg: v: builtins.trace "evaluation warning: ${msg}" v);
            } cnf schemaDefsOf
          );

      # Re-exports for convenience
      inherit aspectType;
      inherit (aspectIdentity)
        aspectPath
        pathKey
        aspectKey
        isMeaningfulName
        ;
      inherit canTake;
      inherit mkIsModuleFn;

      # Bundled identity functions for structured access
      identity = {
        inherit (aspectIdentity)
          aspectPath
          pathKey
          aspectKey
          isMeaningfulName
          ;
      };
    }
  );
}
