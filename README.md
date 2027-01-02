# gen-aspects — aspect type system (traits, classification, dispatch)

[![CI](https://github.com/sini/gen-aspects/actions/workflows/ci.yml/badge.svg)](https://github.com/sini/gen-aspects/actions/workflows/ci.yml) [![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](https://opensource.org/licenses/MIT) [![Sponsor](https://img.shields.io/badge/Sponsor-%E2%9D%A4-pink?logo=github)](https://github.com/sponsors/sini)

Aspect-oriented composition types for Nix module systems.

A pure type library: no resolve, no pipeline, no framework. It provides the structural types for defining aspects — composable configuration units with identity, includes, and class-separated content. Consumers (like [Den](https://github.com/denful/den)) bring their own evaluation pipeline.

**nixpkgs-lib-free.** The type system is re-hosted on [gen-merge](https://github.com/sini/gen-merge): `evalModuleTree`, the structural types and `mkOption`/`mkMerge` stand in for `lib.types` and `lib.evalModules`, with leaf checkers arriving from [gen-types](https://github.com/sini/gen-types) through merge. The grammar in `lib/types.nix` produces the aspect node set without `evalModules` at all, and nixpkgs is pulled only in `ci/`, for the harness. Enforced by `ci/tests/purity.nix` rather than by convention.

Sibling dependencies: [gen-identity](https://github.com/sini/gen-identity), [gen-merge](https://github.com/sini/gen-merge), [gen-prelude](https://github.com/sini/gen-prelude) and [gen-schema](https://github.com/sini/gen-schema).

## Table of Contents

- [Terminology](#terminology)
- [Overview](#overview)
- [Gen Ecosystem](#gen-ecosystem)
- [Usage](#usage)
- [Core Concepts](#core-concepts)
- [Cutting an aspect out of a subgraph](#cutting-an-aspect-out-of-a-subgraph)
- [For whom an included aspect is](#for-whom-an-included-aspect-is)
- [A function in a plain aspect's list](#a-function-in-a-plain-aspects-list)
- [Schema Integration](#schema-integration)
- [Flat Registry](#flat-registry)
- [API Reference](#api-reference)
  - [Types](#types)
  - [Configuration (`cnf`)](#configuration-cnf)
  - [Utilities](#utilities)
  - [Schema & Registry](#schema--registry)
- [Demo](#demo)
- [Testing](#testing)
- [Theoretical Foundations](#theoretical-foundations)

## Terminology

| Term        | Definition                                                                                                                                                                                                                                         |
| ----------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Traits      | The aspect type — one type, dispatch in merge (Palmer 2024)                                                                                                                                                                                        |
| Classes     | Output targets (NixOS, darwin, homeManager module systems)                                                                                                                                                                                         |
| Collections | Named data aggregation (aspect keys matching registered collection names)                                                                                                                                                                          |
| Edges       | `includes` (forward I) — the one core structural edge, declared inline on each aspect. `neededBy` (reverse I) — a *consumer-declared, predicate-based* reverse reference; its semantics live in the consumer's dispatch layer, not in these types. |
| Constraints | Pruning rules: meta.guard, meta.drop, meta.substitute                                                                                                                                                                                              |

## Overview

gen-aspects gives you the *types*, not a framework. An **aspect** is a submodule carrying structural identity (`name`, `key`, `meta`, `includes`) plus freeform, class-separated content. You register your target module systems as **classes** (`nixos`, `homeManager`, `darwin`); each class becomes a clean `deferredModule` option so content stays free of the structural keys.

One flat type (`aspectType`) dispatches by value shape at merge time (Palmer 2024): attrsets and module functions become aspect submodules, guard records are checked against their `cnf` (a guard body's undeclared keys are judged as a static body's are, with the same refusal text), a context closure is refused by name (it crosses the gen-rules door, the one closure crossing), a functor-form module function is refused by name (write it as a lambda), and so is a functor whose `__functor` yields a context closure, a refusal value another library returned and a caller forwarded unread is refused by name, and primitives pass through unchanged, except a scalar or list reached below an undeclared key's nested aspect: nothing gave it a meaning, so it is refused by name as an orphan leaf, naming its full key path and the declared class keys. The library computes stable identity keys, and via `graphFacts` publishes the aspect graph's facts — the node set, the parent and include relations, and the node values — for a framework to assemble a graph from. `flatten` renders a flat path-keyed registry. On raw trees it follows shape alone, while `graphFacts` and `projectionFacts` skip declared class, channel and facet keys inside aspects during traversal, so a declared value is neither forced nor read as a nested aspect.

Everything downstream — evaluation, scheduling, conflict resolution, dispatch policy — is the consumer's job. gen-aspects supplies the type surface and the identity keys; the pipeline lives in [gen-scope](https://github.com/sini/gen-scope) / [gen-dispatch](https://github.com/sini/gen-dispatch) / [Den](https://github.com/denful/den).

## Gen Ecosystem

| Library                                              | Role                                                                                                                   |
| ---------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------- |
| [gen-prelude](https://github.com/sini/gen-prelude)   | Pure nixpkgs-lib-free utility base (builtins re-exports + vendored lib utils)                                          |
| [gen-algebra](https://github.com/sini/gen-algebra)   | Pure primitives (record, either, intensional identity)                                                                 |
| [gen-types](https://github.com/sini/gen-types)       | Clean-room MIT structural type checker (leaf/poly checkers; `verify: v → null\|err`)                                   |
| [gen-merge](https://github.com/sini/gen-merge)       | Byte-mode module merge engine (`evalModuleTree`, byte-identical to nixpkgs `lib.evalModules` over the priority subset) |
| [gen-schema](https://github.com/sini/gen-schema)     | Typed registries (kinds, instances, collections, refs); re-hosted on gen-merge                                         |
| [gen-aspects](https://github.com/sini/gen-aspects)   | **This lib** — Aspect type system (traits, classification, dispatch); re-hosted on gen-merge                           |
| [gen-scope](https://github.com/sini/gen-scope)       | HOAG scope-graph evaluator (demand-driven, \_eval memoization, circular attributes)                                    |
| [gen-graph](https://github.com/sini/gen-graph)       | Accessor-based graph query combinators (traversal, condensation, phaseOrder)                                           |
| [gen-select](https://github.com/sini/gen-select)     | Selector algebra (pattern matching over graph positions)                                                               |
| [gen-bind](https://github.com/sini/gen-bind)         | Module binding (inject external args into NixOS modules)                                                               |
| [gen-dispatch](https://github.com/sini/gen-dispatch) | Relational rule dispatch STEP (stratified phases, conflict resolution)                                                 |
| [gen-memo](https://github.com/sini/gen-memo)         | The incremental plane — decides reuse, never evaluates (change propagation, AFFECTED set)                              |

## Usage

The flake exposes a single `.lib` value output (no `__functor`); nixpkgs `lib` and gen-schema are wired in by the flake.

### As a flake input

```nix
# flake.nix
{
  inputs.gen-aspects.url = "github:sini/gen-aspects";
  outputs = { gen-aspects, ... }: {
    # bind the value directly — lib + gen-schema are wired in by the flake
    lib.aspects = gen-aspects.lib;
  };
}
```

### Without flakes

`default.nix` takes `lib` and auto-fetches gen-schema from the pinned `flake.lock`:

```nix
aspects = import gen-aspects { inherit lib; };
```

### Example

```nix
let
  aspects = gen-aspects.lib;
  eval = lib.evalModules {
    modules = [{
      options.aspects = lib.mkOption {
        type = aspects.aspectsType {
          keySemantics = {
            nixos = { category = "class"; };
            homeManager = { category = "class"; };
          };
        };
        default = {};
      };
      config.aspects.networking = {
        nixos.networking.hostName = "myhost";
        nixos.networking.firewall.enable = true;
      };
      config.aspects.desktop = {
        includes = [ eval.config.aspects.fonts ];
        homeManager.programs.alacritty.enable = true;
      };
      config.aspects.fonts = {
        nixos.fonts.packages = [ pkgs.noto-fonts ];
      };
    }];
  };
in
  eval.config.aspects.networking.nixos
  # => { imports = [{ networking.hostName = "myhost"; ... }]; }
  # Clean deferredModule — no structural keys (name, includes, meta, etc.)
```

## Core Concepts

**Aspects** are submodules with structural identity (`name`, `key`, `meta`, `includes`) and freeform content. Every non-structural, non-class key becomes a nested aspect with its own identity.

**Key semantics** declare, per aspect key, a `category ∈ { class, channel, facet, cut }` through `cnf.keySemantics`. `aspectSubmodule` builds each declared key's option generically from this one surface:

- `class` (e.g. `nixos`, `homeManager`, `darwin`) → an explicit `nullOr deferredModule` option defaulting to `null` — clean content buckets with no structural keys injected. A class DECLARED but never given content reads `null`, so absence is representable rather than fabricated: a `{ }` default merges to `{ imports = [ { } ]; }`, shape-indistinguishable from real content, and a consumer projecting classes by shape would realize the mere declaration.
- `channel` → a raw passthrough (`mkOption { type = raw; }`); the value rides verbatim, and is *not* turned into a nested aspect. A channel may supply its own `option` to override the raw default.
- `facet` → the entry's own `option` (a bare `mkOption`) or a full `module` (mounted via `imports`) — for typed instance fields like `neededBy` / `settings` / `id`.
- `cut` → a list of aspects that are not visited below this one ([Cutting an aspect out of a subgraph](#cutting-an-aspect-out-of-a-subgraph)). It takes no `option` and no `module` of its own.

An **undeclared** key falls through the freeform fallback to a nested aspect (it gets identity). This is the module system's own option/freeform separation driven by one declared map, not a custom dispatch mechanism — the bounded category set and its meaning live in gen-aspects; gen-schema records `category` opaquely. There is no hardcoded `classes` arm: a class is simply a `keySemantics` entry with `category = "class"`. The category is validated per key, lazily: a malformed entry throws a named error where that key is read, and never while reading an unrelated aspect. `instancesFor` asks every entry whether it is a cut; an entry that throws there counts as none, and one that fails beyond `tryEval` (a missing attribute, say) ends the evaluation.

The nested names are an open vocabulary, the spellings of this library's own record tags included. A nested aspect named `__guard`, `__keyRef` or `__bodyTerm` is an aspect, declared, included and observed exactly as one named `normal` is: a guard is told by the literal tag `__guard = true`, a reference by `__keyRef = true` on a record that is not a typed aspect (a typed aspect carries both `key` and `id_hash` and no true guard tag; `keyRef` writes a `key` and no `id_hash`), and a typed aspect holding a typed or placed-guard child `__bodyTerm` is content, never a term. The guarantee covers aspect bodies. In a guard's body, gen-algebra's term predicate reads any set holding `__bodyTerm` as a term, so a nested aspect of that name there is refused by name as a hand-spelled term (`term-vocabulary`), catchably, where `normal` is served. A `__bodyTerm` that is neither a string former nor such a child is refused at its include index (`invalid __bodyTerm at includes[<i>].__bodyTerm`).

**Context closures** like `{ thimble, ... }: { nixos = ...; }` are told apart from module functions via `canTake` (a module function's required args are all known module args) and refused by name: a closure crosses the gen-rules door, which lowers it to a door node. A context-dependent aspect is written as a guard record, `guard (pred.has "thimble") { … }`, whose body reads the context through read terms.

**Module functions** like `{ config, ... }: { ... }` or `{ aspect, ... }: { ... }` are definitions of their aspect, as a module is one of a submodule — they have access to `_module.args.aspect` (self-reference) and standard module args. That holds for one that stands alone and for one among several definitions, whatever the others are:

- `config` is the aspect as all its definitions make it. Beside a guard or a context function it is the aspect as the reader of the instance has it: what fired is in it, for each host its own.
- The modules mounted into every aspect run once for the aspect, not once more for the function.
- `config.includes` is the list as it is written. A function at a class key, which stands in the list once it is lowered, is not in what a module function among several definitions reads there.
- Two definitions that write different values for one option are in conflict, a function as well as a set. Inside a class, and for a `description`, who reads it is refused, and the rest of the aspect and the graph are served. So it is for `name`, and for an option that an aspect module declares, one of type `raw` too, also where the value throws, or is a package that throws when it is read: its reader alone is refused, with the value's own error. An option that only the schema declares is no such option here, as the `cnf` does not name it. `flatten`, which takes no `cnf`, knows `name` and `description` alone; another such option it can't tell from a nested aspect, and is refused by it.
- **An option that an aspect module declares may be set to a package**, and so may `meta` or a key of it. The graph carries a derivation (`type = "derivation"` beside `outPath`, a `lib.toDerivation` value too) and an option type whole: neither is a nested aspect, and nothing in it is read. In the body of a guard a package is refused, by name; beside the guard, as a definition of its own, it is served.
  - **An aspect put inside a package is data of the package.** In `aspects.ed.tool = pkg // { inner = config.aspects.x; }` it is no aspect, and who uses `ed` is not told that `x` is broken.
  - To be an aspect it has to stand at a key of an aspect: an undeclared one, or a declared option whose value it is. There it may also stand at a key of a set that has a `name`, so put it beside the package: `{ name = "tools"; package = pkg; inner = config.aspects.x; }`. In a list, or in a set without a `name`, a declared option's value is data too.
  - Another set that has a `name` and holds itself has no end, and stops the graph for every host, which `tryEval` can't catch. Declare its key as a `keySemantics` facet with that `option`: a facet's value is never searched. Without a `name`, as `pkgs` and `lib` are, it is not entered.
- **An option whose declared type holds no aspect is never opened by the graph**: a text, a number, a boolean, a path, an enumeration, a package, a list, and `nullOr` or `either` of such types. So a `description` or a `name` that recurses without end or aborts ends the evaluation of who reads it, and of nobody else. So it is for such an option that an aspect module declares, where the module says without its arguments what it declares. An option of another type (`raw`) may hold an aspect and is opened.
  - Such an option is no place for an aspect. An edit of a finished aspect can put one there, `config.aspects.a // { description = config.aspects.b; }`; the graph does not have it at `a/description`, and an include by that name is refused. Give it a key of its own. Its value is the aspect `b`, and an include of the value is an include of `b`.
- **LIMIT: an undeclared key whose value aborts, or misses an attribute, ends the evaluation for every host**, as in `aspects.a = { lib, ... }: { sub = { }.nope; }`. Only its value can say whether a nested aspect stands there, and `tryEval` can't catch these. Put the value inside a class of the nested aspect, `sub.nixos.marks = [ … ]`: then nobody opens it but its reader.
- **A key that does not open is refused to who uses the aspect.** An undeclared key whose value throws, or is refused by the type as a misspelt class is (`nixso.marks = [ "x" ]`), may be a nested aspect or a class that was meant. So each host or user that the aspect reaches is refused, with the key's own error, and every other one is served, without a warning.
  - That holds for each way to the aspect: listed, included by name, reference or value, by an edited or anonymous copy, as an alias, through a guard that holds or a function. A guard that does not hold, an include that is cut and a copy without the broken key do not lead to it. An include of the broken *nested* aspect itself is refused also where it is cut. A copy of a *nested* aspect must also drop `key`, `id_hash` and `meta`, as by these it still names the key that does not open. Who uses only a sound nested aspect beside the broken key is served.
  - The error stands at the aspect as a whole, so a host that lists it is refused also where it never includes the nested key that throws. Put such a `throw` inside the class or an option of it, or in a context function, `sub = { host, ... }: { nixos = throw "…"; };`.
  - A key below a nested aspect counts for the whole nested aspect: where `ed.mid.nixso` is broken, `ed/mid` and all below it is unknown.
  - **Beside such a key, an aspect written in place answers for its own keys.** A misspelt key of an element in `includes` is silent in a sound tree without `closedKeys`. Nothing tells a copy of a broken aspect from content written in place, so in a tree where some aspect has a key that does not open, such an element is refused too, to who uses it, with its own error. In the list of a guard's or a function's body a misspelt key stays silent, as in a sound tree; a broken key of another aspect is refused there too. So is an aspect, or an element of a list, that is a guard edited to hold such a key (`aspects.b = config.aspects.gd // { nixso = config.aspects.ed.nixso; }`). Written into another definition (the body of a guard, a part of `mkMerge`, the result of a context function), or with the key inside a plain set or at a name of the guard's own record (`__…`, `meta`), such a guard loses the edit without a word today. A sound tree keeps the rule.
  - Stopped as a whole is still: a `key` or `id_hash` written by hand, a name that `closedKeys` refuses, and whatever `tryEval` can't catch (an `abort`, a value that holds itself). Beside a key that throws, an `abort` at a later key of that aspect, or in a later aspect, stops the graph as well; inside one nested aspect it does not, as nothing after the first fault is opened there. Elements in place and edited guards are asked too beside such a key, so an `abort`, or a set that holds itself, at an undeclared key of one ends the evaluation of who uses it, which `tryEval` can't catch. A derivation there is not entered.
- **An aspect that does not open itself is refused to who uses it**, with its own error, and every other host and user is served. So it is where a module function throws or brings an import that throws or is no module, where a function returns a guard beside a set, where a condition beside a guard is no boolean, where the body of a guard standing alone holds a name that is refused, and for `aspects.a = throw "…"`. Its keys are not known, so an include of anything below it is refused with that error too.
  - **`graphFacts` gives no answer about the whole graph then.** Each of its facts is refused with the aspect's error, and it warns. What is known without the aspect stands under `partial.known`, and `partial.because` has an edge `{ at; kind = "unknown"; target; }` for each such aspect, whose `target` gives the error. In `partial.known` an absence proves nothing: what `a` holds and includes is missing there. Where every aspect opens, `partial.because` is `[ ]`. Of `projectionFacts`, which delivery reads, `nodes` and `deadNested` are refused.
  - An `abort`, a missing attribute, a file that is not there and a module that imports itself without a key end the evaluation for every host, which `tryEval` can't catch.
- A nested class whose value throws is its reader's. The explicit `graphFacts` reads it and is refused.
- A module function that returns a guard is refused today, by name, also beside a forced class that would outrank it. Write the guard as a definition of its own, or write a context function.
- What a function says beside a guard is judged as in a set there, where the aspect is used: a misspelt class or another orphan leaf, a key that a closed gate refuses, a context function at an undeclared key. The host that uses the aspect is refused by name; another host and the graph are served. A nested aspect whose value throws is no misspelt name, and nobody reads it there, so it stays unread; a set beside a guard is refused with what it throws. A misspelt name whose own value throws is not seen for the same reason, nor, where no gate refuses the key, one whose value a module function at an undeclared key makes of its own argument: `foo = { name, ... }: { nixso.o = name; };`. What `tryEval` doesn't catch, a missing attribute first of all (`{ a = config.nope; }`) or an `abort`, ends the evaluation for the host that uses the aspect, as it does in a set; so does a module function at an undeclared key that fails in this way or returns itself, which a set there doesn't apply. The instance relation still says who leads where: `reaches`, `vertices`, `instantiates`, `nestedAt` and `outranked` are served, and only the `entry` of that aspect is refused. One case is left: in a set beside a guard, a value of a nested aspect that throws, or a missing attribute there, stops those fields for everybody.
- **Two functions that each read what the other writes have no answer.** Nix stops with "infinite recursion encountered", as it does for two such modules in nixpkgs, and `tryEval` does not catch it. Write one of the two values without reading the other.
- Where the definitions beside it say something else for each of two users, and the function asks for it, a host that reads the aspect for both is refused by name. Each user has its own answer.
- A nested aspect with a guard of its own fires by itself. A function beside a guard that reads its content through `config` is refused by name, with `or` too, where a plain definition or a guard gives that nested aspect; its `name` is there. Where a module function or a module mounted into every aspect writes it, and in an aspect with no guard of its own, `config.sub.description or "none"` gives "none": don't read it that way.
- A context function inside what a module function returns, at a class key or in its list, is registered before any guard fires. Beside a guard it can't read `config`, and is refused by name if it does. Write it as a definition of its own.
- At a nested key of a plain definition beside a guard, a function is a definition of the nested aspect where a module mounted into every aspect can write something. Where none can, it is an element of the nested aspect's `includes`, and reads that element.

## Cutting an aspect out of a subgraph

Sometimes one aspect should bring everything another one includes, except for one thing. A **cut** says so.
Declare a key for it, under the name your framework likes:

```nix
keySemantics.without.category = "cut";
```

and list on an aspect what is not to be visited below it:

```nix
aspects = {
  server = { without = [ "desktop-fonts" ]; includes = [ "base" ]; };
  laptop.includes = [ "base" ];
  base.includes = [ "shell" "desktop-fonts" ];
};
```

A host that lists `server` has `base` and `shell`, and no `desktop-fonts`. A host that lists `laptop` has all
three, and so does a host that lists both: **a cut counts by position.** It closes the ways that lead through
`server`; the way through `laptop` still brings `desktop-fonts`. Four consequences:

- An aspect is gone only when every way to it is cut, be it by a different cut on each.
- What is cut is not visited at all. Its functions are not run, its conditions are not asked, and a list of its
  own cuts nothing.
- A cut names an aspect as it is declared. `also = config.aspects.x` declares an aspect of its own, so cutting `x`
  leaves what `also` brings, and the other way round. If the aspect is a function with an instance for each user, all of them are
  cut below that place.
- A cut acts below the place it is written at. Written on inline content, it acts below that content; in the
  result of a function, below that instance alone, so one user's instance can cut what another's keeps.

The list takes what `includes` takes to name an aspect: its key, its value, or a `keyRef` of this tree. A name
that no aspect has is refused, with the aspect and the position. Every enabled definition of the list counts,
after the priorities of the module system: two modules that each cut something cut both, a definition under
`mkIf false` does not count, and `mkForce [ ]` takes the ordinary ones back. The same holds in a function's result.
One case is refused by name: definitions of one aspect that are functions of different things (`{ host, ... }:` and
`{ user, ... }:`) are applied apart, so if they write the list under different priorities no place could rank them.

**For a whole scope**, a host for example, hand the ids to `instancesFor`:
`cuts.<scope> = [ <aspect id> ]`. It acts in that scope alone. `cuts` is always written, `{ }` when there is
nothing to cut, so a misspelt one is refused instead of being ignored.

**For one scope, inside an aspect that others share**, hand a map from places to lists instead of a list:

```nix
cuts.laptop1 = {
  base = [ "desktop-fonts" ];          # below `base`, for this host alone
  "base/includes/2" = [ "shell" ];     # below content written in place, were it the third entry of `base`'s list
  "" = [ "printing" ];                 # the scope itself, what a plain list means
};
```

`laptop1` loses the fonts that `base` brings and keeps those it lists itself; every other host has `base` whole. The
rule is the one above, as if the aspect had written the list itself, for this scope only. A place is one of:

- `""`, the scope itself;
- the id of an aspect that is no function and no guard;
- the id of an instance, for one that is: its own id, not the aspect's name;
- one of the last two, followed by `/includes/<i>` for each level of content written in place. `<i>` counts from 0 in
  the *merged* list, so a module that adds an entry can move it.

These are the names `cut.<scope>.decided` uses. Every other spelling is refused by name as soon as the scope's cuts are
read, visited or not: a misspelt aspect, the name of a function or a guard, the node id that `graphFacts` gives content written in place
(the refusal says how its place is written). A position the aspect does not have is refused when the scope visits
the aspect. A list is opened only when its place is visited. A question about one scope never reads another scope's map; the class
content of a delivery reads every scope, as it does with a list.

A cut at a place acts on every way to it: at `base` it holds whoever brought `base`. To act on one holder's way only, cut at
the holder. Two listings in ONE list share one way, so a cut there acts on both; to tell them apart, each stands in an inline part of its own.

**The id of an instance** is known only from a relation: `instanceOf` gives another one. Ask first without the cut, find
the instance in `byNode.<scope>`, and hand its id to a second call, which applies the function once more ("applied once"
holds within one relation). Three things to know:

- One aspect can stand in several instances, one for each user, or one for each of several definitions. A cut at one of them
  leaves what the others bring, so name each.
- The id depends on where the function's arguments come from. If the second call hands the scope an entity under
  another identity, the instance has another id, the cut stands nowhere, and **nothing is refused**: the library cannot tell a stale id from one
  of another scope. The check is `byNode.<scope>.instantiates ? <id>` on the relation you use.
- A function written in what another returns is an instance too, and is cut at its own id.

To *bring* something at a place for one scope, no cut key is needed: write a function of one of the scope's coordinates into the list.

**What it does not tell you.** A cut decides what a scope *has*. The relation's edges, and everything built on
them, are the union of all ways: with both `server` and `laptop` on a host, `base` leads to `desktop-fonts`,
although nothing came to it from `server` that way. Following the edges from the scope's own members gives
exactly what the scope has. Following them from one aspect does not say what that aspect alone would bring.

**Two ways to one function, with unlike cuts.** Each way brings what it does not cut itself. Say the scope's own way to a
function in a plain aspect's list cuts `fonts`, and a second way to the same function, through an instance made for one user,
does not: then `fonts` is there, by the second way, and for the scope it is missing only where both cut it.

**A cut that is not decided yet.** While you do not know whether a cut will apply, ask twice, with it and
without. What is there with every possible cut is there; what is missing without any of them is missing; the rest
is open. An aspect you cannot name yet as a possible target has to be treated as open too. A yes from the
reading with every possible cut stays a yes with fewer of them.

**What it costs.** Nothing that grows, where no cut key is declared. A cut that a scope hands for a place costs what the same cut written
in the tree costs in one scope; over several, the handed one is joined for each scope. A tree that declares one and never uses it pays one
question for each aspect and each instance, a few percent of a build. Below a cut, a shared aspect is visited once for each *set* of cuts that makes a difference below it, so
roles that share a base, diamonds and long chains stay cheap, and a cut that names nothing below costs no further
visit of a plain aspect. One shape is expensive: a row of forks, one after the other, whose two sides each cut
something different that matters at the end. Every fork then doubles the visits, 256 for eight of them. No other
way to decide such a tree is known to be cheaper, so it is not limited or approximated; write the cut where the
sides meet again if you can.

## For whom an included aspect is

```nix
aspects.shell = { user, ... }: { includes = if user.name == "ann" then [ "tools" ] else [ ]; };
aspects.tools = { host, ... }: { includes = [ "greeting" ]; };
aspects.greeting = { user, ... }: { nixos.users.motd = [ user.name ]; };
```

A host with the users ann and bob lists `shell`. Only ann includes `tools`, so `greeting` is there for ann alone. It makes no
difference that `tools` never mentions a user, nor whether it is a plain aspect, a function of the host, a `{ }:` or a
guard, nor whether `greeting` is named or written in its list. If the host lists `tools` itself, `greeting` is for everybody.

- **A name is looked up in the scope that holds it; what it brings belongs to the occurrence that includes it.** An
  occurrence is an instance and the entities it stands for: those it received, and those of the occurrence that includes it.
- Before any cut, an edge depends only on the reading node's own coordinates and on the identity of the occurrence that
  includes it, which is its instance and the entities it stands for, and never on the path by which that occurrence was
  reached; a cut acts on the way it stands on.
- An instance stays one vertex for all who include it, and its function is applied once. `nestedAt` is the union over all of
  its occurrences, which is what content is delivered by.
- `byNode.<scope>.occurrences` says it for each one: `<key> = { instance; leads; parts; follows; }`, and under `""` what the scope
  asked for itself. `leads.<aspect>` are the keys of the occurrences it leads to, `parts.<place>` those of the functions written at a
  place of its body, and `follows.<place>` the targets that it follows there: `null` where it follows all, and `{ }` where its
  list was lost to another definition's priority. One that kept only what was written at a class key names no target. `leads` names a function in a plain aspect's list as well. Ids and keys alone, in no order that means anything, made when read. A key is opaque
  and holds within one relation. Delivered content is asked through gen-delivery's `occurrenceAt`.
- **Each definition of an aspect is a part of its own.** It is there once for each set of entities that it takes, whoever
  asks. What one user forces or cuts counts for that user alone: if bob's definition of `tools` forces its list, ann keeps
  the host's. A cut that one definition writes holds for the lists of the others where a user asks, and not where the host
  asks: there the definitions stand apart.
- **A function written at a class key is content of its class**, although it stands in `includes` once it is lowered. It stays
  where another definition forces the list, and a definition that writes only such a function makes no list. It ranks at
  its class key: who forces that key takes it away. Among plain definitions alone it is otherwise. The function stays where
  the list is forced if one of the definitions is a module function, or if the framework says `retainsLifts = true` at the
  aspects' path (gen-rules), and in neither case does a forced class key take it away.
- **A condition that nothing decides for one who asks is refused**, also where it is true for another one. One that is false
  for somebody changes nothing for the others.

## A function in a plain aspect's list

```nix
aspects.greeting.includes = [ ({ host, ... }: { nixos.networking.hostName = host.name; }) ];
aspects.server = { host, ... }: { includes = [ "greeting" ]; };
aspects.shell = { host, user, ... }: { includes = [ "greeting" ]; };
```

It is for whom the one who includes `greeting` is, as the same function listed by name would be.

- Listed by a host, or by a plain aspect that the host lists, it is for that host. `server` received only the host, so what stands
  below it is for the host too.
- `shell` was made for one user, so the function is there for that user. What it includes is for that user as well, and where it
  takes a coordinate below the user, it is for those below that user.
- Reached both ways it is there for both. Where it received the same, that is one instance, applied once.

`byNode.<scope>` says one of three things of such a function: an edge in `reaches`, an entry in `declined.reaches` where its
condition is false, or, where nothing decides its condition and the scope itself asks for it through an instance, a reason in
`undecided.reaches`: `function-undecided`, with the names it tests.

## Aspect identity (A-IDENT)

Every aspect carries an **intrinsic path identity** — its `.key` is a function of *where it sits in the aspect tree*, computed at merge and never reconstructed downstream. The top aspect container (`aspectsRoot`) re-roots its children so that below it the `_prefix` gen-merge threads into every module body is **container-relative** (the module-system mount segment is dropped); `aspectSubmodule` reads that `_prefix` and stamps it as `meta.loc`, the **declared path**; `key` then computes `pathKey(meta.loc) = pathKey(_prefix)`. `name` (`last _prefix`) and `meta.aspect-chain` (`init _prefix`) are stamped beside it as its **renderings**, never identity inputs (identity design §1): a caller may set `name`, which moves no identity, and a `meta.aspect-chain` that contradicts the declared path refuses by name at `aspectKey` (Q4). The type is the one writer of `meta.loc`, `key` and `id_hash`: a caller's write that differs from the type's own value refuses by name where it is read (a write equal to it mints nothing and is accepted), and a typed value carried to a second position (an include by value, an alias) is a reference, passed through unmerged.

**The path is a structured value; `pathKey` is its one rendering.** `pathKey` escapes `%` (as `%25`) and then `/` (as `%2F`) in each segment before joining with `/`, so `aspects."f/x"` keys `f%2Fx` and `aspects.f.x` keys `f/x`: two declarations, never one. A segment holding neither renders byte-identically to the raw join. `parsePath` is the inverse. `aspectId` mints a declaration over its declared path as a LIST (`[ "origin" "path" ]`), never its rendering.

The rule (VERBATIM):

> **A-IDENT (intrinsic path identity).** Let an aspect container hold a tree of nested aspects. For every nested aspect `a` at container-relative path `p = [k₀ … kₙ]` (the sequence of freeform keys from the container root down to `a`, EXCLUDING the module-system mount prefix and EXCLUDING registered class/structural keys), gen-aspects stamps, intrinsically on the value: `a.name = kₙ` and `a.meta.aspect-chain = [k₀ … kₙ₋₁]`. Its identity key is `key(a) = pathKey(a.meta.aspect-chain ++ [a.name]) = pathKey(p)`.
> **Collision law:** two aspects share a key **iff** they occupy the same container-relative path.
> **Corollary (no name-only collapse):** distinct paths ⇒ distinct keys; in particular `key(hardware.cpu.intel) = "hardware/cpu/intel" ≠ "hardware/gpu/intel" = key(hardware.gpu.intel)`.
> **Guards share the discipline:** a guard placed at an aspect position is a declaration, identified by origin + declared path (identity design §1): its `key` is its `meta.loc`, stamped by placement, and its instances add the sources of what it reads. Its TERM is identified by the mint over its condition and body (`guardKey`), which is never a declaration's key: the class payload is outside that mint, so two declarations one payload apart would otherwise be one.

The formula's middle term is a rendering, and the stamp is `meta.loc`: `key(a) = pathKey(a.meta.loc) = pathKey(p)`, and `pathKey(a.meta.aspect-chain ++ [a.name])` equals it only while neither rendering is set by a caller. An element written in an `includes` list is never keyed by its merge position (`[definition N-entry M]`), which moves with module order: identity is the declaring position, and each element's tree is evaluated at its declared position, so everything keyed below it is too. A NAMED element is keyed at its enclosing element's declared loc ++ `includes` ++ `<name>@<line>:<column>:<file>`, the source position of its `name` attribute (the name's `%` and `@` escaped; at depth 1 the enclosing loc is the owner's, `<owner>/includes/<name>@…`), so two elements sharing a name at two positions are two declarations, and a reformat that moves the `name` moves the key (internal addressing). In gen's engine, reordering moves no key whose ancestors are declared by a path or a keyed module; below an unnamed ancestor declared in an inline unkeyed module, the key moves with that ancestor. **Mounted through unmodified nixpkgs `lib.evalModules`, an unnamed element has no ID guarantee across a module reorder:** nixpkgs hands each definition over as `{ file; value; }` and drops the module's `key`, so the element is addressed by its definition's position in that hand-over order, keyed and path modules included, and its key, `id_hash`, `meta.loc` and default `name` move when the modules are reordered; within one evaluation they stay distinct. There the stable route is a named element, keyed alike by both engines: its key survives a module reorder for as long as its `name`'s source position does not change, and an arbitrary source edit that moves the `name` moves it (`ci/tests/foreign-include-order.nix`). The key carries a source path, so assert relations between keys, never a literal. An UNNAMED element (an aspect literal, a module function, or a bare `{ imports = [ … ]; }` module) is keyed by its declaration address (see [Published facts](#published-facts)), and its default `name` and `description` (`Aspect <name>`) render that address, one JSON segment (starting `[[` for a labelled guard, `["` for a string anchor, or `[{` where the address opens on an option default's or an open child's marker) that `isMeaningfulName` reads as no name; an element handed no address has no declaring position and refuses by name. `id` is reserved on an include element, as an authored `id` would key nothing: it refuses by name at every include member (a named or unnamed literal, under `mkIf`, `mkMerge` or `mkForce`, and a bare module), and data the type never stamped (a guard's fired body, a handed or context-routed instance body, a raw tree) refuses where it is read, at `includesDoor`. The word is reserved whole, so a nested aspect named `id` in an include element refuses too; a literal module's `config.id`, a reference, a keyRef and a guard element's body are not include-element writes and are served.

A caller’s bare `prefix` is ordinary data. Explicitly supplying `specialArgs._prefix` overrides the structural argument and can change the aspect’s key and identity.

**Key form — container-RELATIVE.** The stamped `_prefix` is the merge `loc` *re-rooted at the aspect container*: the top container `aspectsRoot` merges each first-level aspect with `_prefix = [key]` (dropping the module-system mount segment the container is mounted under — `aspects` in these tests, `den/aspects` in [Den](https://github.com/denful/den)), and descendants accumulate relative from there. So `key(apps.media.spicetify) = "apps/media/spicetify"`, no mount. This form was chosen (over mount-absolute) because:

- **It is origin-invariant.** An aspect's key is a function of its position *within its aspect tree*, independent of where the consumer mounts that tree. This is the property the future aspect-registry / cross-flake origin work needs (an imported aspect keys by its definition origin, not the consumer's mount point — spec §3a north-star): the container root IS the proto-namespace root, and an origin qualifier prepends *additively* (`pathKey(origin ++ path)`).
- **It matches den-hoag's identity form.** den-hoag's `__provider` reconstruction is already root-relative (`apps/media/spicetify`), so consuming the native relative `.key` is byte-for-byte the same key — the lowest-churn path to retiring the shadow layer.
- **It keeps plain and guard unified.** The re-root is a *uniform* reset applied to every value the container merges (not a depth-based strip), so a guard record placed at a path (its `meta.loc`, also re-rooted) lands in the SAME relative namespace as plain aspects.

**One identity, two views — modulo the origin qualifier, for plain aspects only, and not at an alias position.** For a plain aspect under an empty origin, `flatten`'s walk key and `.key` are literally equal: both are container-relative (`flatten` walks from the container root; `.key` is re-rooted there), so `key(a) == flattenKey(a)` (e.g. both `"apps/media/spicetify"`). Three scopes on that, all load-bearing:

- **The origin qualifier moves one side and not the other.** A published node id is `pathKey(origin ++ path)`, while `.key` takes no origin at all — its arms are a placed declaration's `pathKey(meta.loc)` (static or guard), an unplaced guard's `guardKey` and a record with no declared path's `pathKey(aspectPath)`, none of which sees one. The two agree only after the qualifier is stripped, and coincide exactly when `cnf.providerPrefix` is `[ ]`.
- **Guard records and wrapped fns are outside the claim.** They are bare records rather than submodule instances, so they carry no `key` option at all — a placed guard's `identity.aspectKey` renders its declared path (`meta.loc`), but only an unplaced one's falls back to `guardKey`, which content-addresses the term (`"guard:<hash>"`). Their positions are answered by the published `parentOf` (see [Flat Registry](#flat-registry)), never by `.key`.
- **An alias position is outside the claim.** A typed value carried to a second tree position keeps the identity it carries, so at that position the walk key and `.key` differ: `other = config.aspects.parent` walks as `other` and keys as `parent`. Where such a value sits below its own declared node, carrying that node's identity and its attribute-name set (the alias closing a cycle, `parent.loop = config.aspects.parent`, or a same-shape copy), the walk records an `alias` edge to that ancestor in `graphFacts.treeEdgesOf`, and no node. Other cycles in a tree (a raw self-referential value, an `mkForce`-injected cycle) are still outside the walk's domain: see AGENTS.md, `collectEntries`.

Unit-tested in `flat-registry` `test-node-id-agrees-with-key-modulo-origin`, which enumerates over the published `nodes`, names the guard-record and wrapped-fn exclusions rather than filtering them away, and asserts the fixture actually carried one of each.

## Schema Integration

gen-aspects depends on [gen-schema](https://github.com/sini/gen-schema) and provides `mkAspectSchema` to bridge aspect types with gen-schema's kind-level infrastructure (collections, introspection, schema extensions).

```nix
aspects = gen-aspects.lib;
schema = aspects.mkAspectSchema cnf;
```

`mkAspectSchema cnf` returns:

| Field                                             | Description                                                                                                                                                                                                                 |
| ------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `schemaOption`                                    | gen-schema option wrapping `aspectType` as the custom entry type                                                                                                                                                            |
| `mkAspectOption { providerPrefix? }`              | Declares `options.aspects` with `lazyAttrsOf aspectType`                                                                                                                                                                    |
| `mkAspectModule { providerPrefix? }`              | NixOS module declaring both `options.aspects` and `options.schema`, lazily threading schema-declared options into every aspect instance                                                                                     |
| `mkNamespace { name; from ? [ ]; fields ? { }; }` | Module declaring a flat namespace with separate writes for shared fields.                                                                                                                                                   |
| `mkNamespaceType config`                          | Submodule type for namespace composition — includes `schema`, `classes`, and freeform aspect content. `config` (positional) is the enclosing evaluation's config: a namespace's aspects read its `schema.aspect` extensions |
| `aspectType`                                      | Re-exported aspect type                                                                                                                                                                                                     |
| `identity`                                        | Bundled identity functions (`aspectPath`, `pathKey`, `aspectKey`, `isMeaningfulName`)                                                                                                                                       |
| `canTake`                                         | Re-exported function arg introspection                                                                                                                                                                                      |
| `mkIsModuleFn`                                    | Re-exported module function predicate                                                                                                                                                                                       |

The constructors take a closed options set: a field outside the ones shown is refused by name, catchably, naming the constructor (`gen-aspects.mkAspectSchema.<name>`) and the accepted set.

**Redeclaration.** The per-cnf types are built per construction, so a container declared twice (two `mkAspectModule` calls, or `mkAspectModule` beside `mkAspectOption`) meets two records of one name. They state their merge relation through gen-schema's `constructionRelation`, read off `lib/cnf.nix` `cnfConstruction`, by each key's regime in `cnfVocabulary`: one construction (one cnf, reached through one slot) merges, and two are refused by name. The module lists `aspectModules` and `metaModules` are not identity: as a nixpkgs submodule's `modules` do, two declarations' lists concatenate and the merged type is built over both, so each side's options reach the aspect. `ref`, the framework's door, is read by no type and distinguishes nothing. Stated limits: module content is outside the relation's `records` — a module in `collections`, or a facet entry's `module`, declaring an option typed by a per-call `mkOptionType` aborts when two constructions are compared in the order that interns `functor` first, and in every order when that type has a `description` back-edge; a function in a compared key reached by a selection written at each site is two slots, refused on Nix and Determinate and merged on Lix; and a module list is concatenated, so an anonymous module in both declarations is never deduplicated and is imported twice (a list option it defines holds its definition twice), while a keyed or path module is imported once, as in nixpkgs.

### Sharing a namespace

Import the constructor once. Write aspects directly under the chosen name and put
the classes and kinds they share under `namespace.<name>`.

```nix
{ config, ... }:
{
  imports = [ (schema.mkNamespace { name = "tools"; }) ];
  tools.web.nixos.services.nginx.enable = true;
  namespace.tools.classes.box.description = "Box";
  namespace.tools.schema.entity = { };
}
```

Publish `config.tools` whole. It still has `web`, `classes` and `schema` side by side.
A consumer imports `(schema.mkNamespace { name = "tools"; from = [ provider.tools ]; })`.
For just the aspects, read the read-only view at `config.namespace.tools.aspects`. A framework can declare
more shared options in `fields`. The names `aspects` and `_module` are reserved there. A declaration at `fields.classes` replaces the built-in option. Their names, `classes`, `schema` and `_module` cannot
also name aspects here. The older `mkNamespaceType` cannot distinguish those writes.

An edit with `//` can replace class content or add a finished aspect. Write a fresh
nested aspect in a module, or declare an option in `schema.aspect.options` before
adding its data. The constructor refuses an ambiguous new entry. For an old publication
or a hand copy with incomplete evidence, it warns when the entry is read. In the
published aspect's `meta._module.args."gen-aspects finished"`, true identifies data,
false identifies an aspect and null means the publisher could not tell. Leave this
internal field intact. This constructor does not change nested `meta` handling.

### Schema extensions

Schema-declared options propagate to aspect instances via `mkAspectModule`. When a schema kind entry declares options (e.g., `priority`, `tier`), those options become available on every aspect:

```nix
{ config, ... }:
{
  imports = [ (schema.mkAspectModule { }) ];

  # Collections and extensions declared on the schema kind
  schema.aspect = {
    settings = { };  # collection
    tags = { };      # collection
    # options.priority = lib.mkOption { ... };  # schema extension
  };

  # Every aspect now has access to schema-declared options
  aspects.networking.priority = 10;
}
```

`mkAspectModule` lazily injects `config.schema.aspect.__defsModule` into each aspect's `aspectModules`, so schema extensions are available without manual wiring. This `__defsModule` seam is why `aspectSubmodule` mounts `imports = facetModules ++ cnf.aspectModules` — `aspectModules` must stay live even though per-key channels are now declared through `keySemantics` rather than injected as modules.

A construction formal written at the kind entry's top level is refused by name, because there it
would land on every aspect as a nested aspect while the schema's own formal stayed what the
constructor fixed: `schema.aspect.keySemantics = …` (meant to widen the class vocabulary) or
`schema.aspect.providerPrefix = …`. The names are the `mkAspectSchema` cnf keys (`aspects.cnfKeys`)
and gen-schema's own formals, and a cnf collection named for a cnf key is refused the same way. Pass
a formal to `mkAspectSchema`; an aspect field of the same name is written on the aspect, or as
`schema.aspect.config.<name>` (under `closedKeys` it must be declared or listed in `freeformKeys`; `freeformKeys` also lists node ids, a second grammar read by `graphFacts`' dead-nested warning only: a `/`-bearing entry names a node and opens no gate for any ordinary attribute name; only a body key spelled with that exact `/`-bearing string would be admitted, and its own node id is the escaped form, so it is still said). The id carries the `providerPrefix` of the `cnf` the facts are read with.
The refusal covers every route into the entry: a formal at the top level of a module the entry
imports (nested `imports`, `require`, a function or path module, a whole-module `mkIf`) is refused by
gen-merge's collector with the same text, saying it was written in a module the kind entry imports and
naming the module. The reservation rides on the record of a functor module wrapping each def that
imports anything, so `config.schema.aspect` mounted in a nixpkgs `lib.evalModules` carries no marker,
and a def writing its own `__reservedKeys` beside an imported formal is still refused (the record is
read first). Over a gen-merge whose `moduleSyntax.functorRecord` does not list `__reservedKeys` the
kind refuses by name; that guard sees only the gen-merge gen-aspects is built with, so a kind value
evaluated by another, older gen-merge in the same evaluation never reads the record, and an imported
formal lands there silently.

**Where `providerPrefix` is written.** It is a source's declared origin, and either place declares it:
`mkAspectSchema { providerPrefix = [ "them" ]; }`, or the call,
`mkAspectOption { providerPrefix = [ "them" ]; }` and `mkAspectModule { providerPrefix = [ "them" ]; }`.
A call that omits it takes the schema's, and a call that repeats it is accepted. Where the schema's is
non-empty, a call that writes anything else, `[ ]` included, is refused by name: declare it once, or,
to build several sources from one vocabulary, give `mkAspectSchema` none and write each source's own
prefix at its call. Write a prefix computed from `name` or `config` in one place only: written in both,
even equal, the two are compared while the option is being declared, where reading them is refused.
`graphFacts`, `projectionFacts`, `childrenOf`, `childBundle` and `instancesFor` read
`cnf.providerPrefix`, so the cnf they are handed has to state the prefix the tree was built under,
whether that was written only at the call, or at the schema and the reader's cnf is written apart from
it. A namespace's origin is its name, whatever the schema's prefix.

## Importing guards from independent trees

When two trees declare guards at the same address, importing both without an origin can make their guards indistinguishable. Give each independent tree its own prefix at declaration time, for example `(aspects.mkAspectSchema cnf).mkAspectOption { providerPrefix = [ "north" ]; }`. A prefix on the receiving graph alone cannot tell the sources apart. Sharing a nonempty `providerPrefix` asserts one source. If two independent trees reuse that prefix at the same guard address, the first guard wins.

For one shared occurrence, declare `w` once and use `includes = [ "w" ];` on both routes. This needs no labels. When the same unlabelled placed guard is imported under two names, demanding the colliding record raises the ambiguous cross-tree refusal.

An addressed guard's final position segment encodes `[providerPrefix, declarationAddress]` for a labelled source and `declarationAddress` for an unlabelled source. To find the guard at the first include position of `q`, read the target from the declaring owner's sites.

```nix
let
  facts = aspects.graphFacts cnf tree;
  owner = facts.nodeIdOf.q;
in
(builtins.elemAt facts.includeSitesOf.${owner} 0).target
```

Run [both examples](ci/guard-example.nix) with the same arguments as the CI cell. The results are `separate = [ "warm" ]` and `together = [ "once" ]`.

```nix
import ./ci/guard-example.nix { inherit aspects genMerge; }
```

## Flat Registry

The `flatten` function walks the recursive aspect tree and produces a flat attrset keyed by path identity:

```nix
aspects = gen-aspects.lib;

flat = aspects.flatten eval.config.aspects;
# => { "networking" = ...; "networking/firewall" = ...; }
```

Entries are the aspect values unchanged — `flatten` does not inject any fields. Guard records (`__guard`) are included as entries but never recursed into.

**The path key is a RENDERING of a parent edge, not the edge. Do not split it.** `"networking/firewall"` looks like it says its parent is `"networking"`, and for a plain aspect it happens to agree — but a nested guard leaf is in the registry carrying no `meta.aspect-chain` at all, so the two derivations a consumer might reach for disagree on it, and the `meta.aspect-chain or [ ]` one answers *root* for a node whose parent is its container. Worse, that wrong answer is indistinguishable from a right one: a genuine root aspect yields `[ ]` through the same accessor, so absence and root are the same value. Read `graphFacts` instead.

Detection is structural rather than relying on a hardcoded key list:

- Nested aspects are attrsets with a `name` field (from `aspectSubmodule`)
- Class content (`deferredModule`) lacks `name` and is skipped
- Primitives (strings, lists) are skipped

### Published facts

Use `projectionFacts cnf aspects` for delivery. It returns the same graph without running the dead-nested warning. For explicit validation, force `graphFacts cnf aspects`. That read checks nested class definitions across the registry, says each key that does not open (`unknown` below), and honors `abort-on-warn`.

`graphFacts` publishes what a graph is built FROM — the node set, the edge relations and the node values — as plain data. gen-aspects imports no query library for this: the query libraries are needed to *query* a graph, never to *state* one, and every fact here is an attrset, a list or a string.

```nix
facts = aspects.graphFacts cnf eval.config.aspects;
# => { nodes                = [ "networking" "networking/firewall" … ];
#      parentOf             = { "networking" = null; "networking/firewall" = "networking"; … };
#      includeSitesOf       = { "networking" = [ ]; … };
#      includesOf           = { "networking" = [ ]; … };
#      foreignIncludesOf    = { "networking" = [ ]; … };
#      unresolvedIncludesOf = { "networking" = [ ]; … };
#      nodeIdOf             = { "networking" = "networking"; … };
#      nodeData             = { "networking" = <the aspect value, unchanged>; … }; }
```

- **A node id is `pathKey(cnf.providerPrefix ++ walkPath)`** — the walk position the registry already keys on, qualified by origin. It is deliberately *not* `identity.aspectKey`: that function content-addresses a guard record, which would move every guard node's name off its position.
- **`parentOf` is the node's own WALK POSITION, and the id and the parent come from one source.** A framework holding only the registry and the values would have to join on `meta`, and that join is wrong rather than merely redundant — a nested guard leaf carries no `meta.aspect-chain` at all, so `meta.aspect-chain or [ ]` answers root for it, indistinguishably from a genuine root. That is why the relation is published here. It is *not* why it should be computed from `meta` here: this library holds the walk, and reading a position out of `meta` instead is wrong on values this library accepts — a guard built by the public `guard` in a tree no aspect type stamped carries no `meta.loc`, and a guard carried by value from another tree carries the `meta.loc` of where it was placed there.
- **`parentOf` is total, and `null` means root and only root.** Every node has an answer. Totality holds *by construction* rather than by a check: the walk descends only into values it also emits, so a non-root node's parent is necessarily already a node — there is no dangling case for a refusal to guard.
- **`includesOf` carries the edges this library CHECKED, and every target it emits is in `nodes`** — universally, with no exception and at every provider-prefix length. It resolves the include elements that reference a *local* node, and it lists every *anonymous declaration* written at an include position as an edge to that declaration's own node (below).
- **`foreignIncludesOf` carries the references it could NOT check.** A **foreign** `keyRef` names a node in a fixpoint gen-aspects does not hold, so it is not an edge of this graph; it is published as a reference in the declaration's own `{ origin; path; key; }` shape, and the framework — which unions providers — is what resolves it. That is what `keyRef` is for. **Which keyRefs are foreign is decided by the origin, and the string sugar takes its origin from the FIRST SEGMENT** — `keyRef "prov/a/b"` has origin `[ "prov" ]`, always exactly one element, by construction. So the sugar can name a local node only when `cnf.providerPrefix` is itself one segment long: under the default `[ ]` — gen-link's `self`, the state of a corpus whose origin is assigned at federation — **every** string-sugar keyRef is foreign and contributes no edge to `includesOf`. Use the structured form (`keyRef { origin = [ ]; path = [ … ]; }`) for a reference you want checked locally. The shape is structured rather than a rendered `"origin/path"` string on purpose: a rendering has to be re-split downstream to recover the qualifier, and that re-split is a second source for a fact the declaration already stated. The two relations are **exclusive**, which is the point — left together, an unchecked reference is spelled exactly like a checked edge, and a consumer unioning edge targets into a node set widens the graph past its own membership predicate on a value nothing refused.
- **Inline content is an anonymous declaration, and an anonymous declaration is a node.** An aspect literal or a module written at an include position (and, recursively, inline content inside it) enters `nodes`, `nodeData`, `parentOf` (its declaring node, or the enclosing anonymous node) and `includeSitesOf` like every node. Its id is its owner, `includes`, and its **declaration address** rendered as one segment: the declaring module (`k<key>` for a keyed or path module, `a:<i>` for an anonymous one, by its position in its importer), the option path and the structural path the definition took, as JSON with `%` and `@` escaped (`app/includes/["kmA","aspects","app","includes",0]`). The address is where the element was *declared*, never where it was merged: in gen's engine it does not move when keyed or path modules are reordered or a sibling's `mkIf` is discharged, and an anonymous module's elements move with that module's own position. Mounted through nixpkgs' `lib.evalModules`, the declaring module is the definition's position in nixpkgs' hand-over order (`a:<i>`, keyed and path modules included), so there the id moves on any module reorder (see [Aspect identity](#aspect-identity-a-ident) on the stable route). It is an injective rendering, never a hash. One literal included at two places is two nodes, and a typed content value copied to a second position (edited or not, from this tree or another) is re-declared there with that site's id, its content unchanged. `nodes` is in `attrNames` order, so `attrNames` of any relation equals it. **Named inline content is one node per class of its sightings** (identity design §2). A raw value with a positioned `name` is keyed by its §2 key, the position of its `name` and the name (`<name>@<line>:<column>:<file>`). The sightings at one §2 key are one node when the rung says so over their authored values (`meta.sighting.value`): two exact constructor outputs of gen-algebra's `mkIntensional` by its `conservativeEq`, any other pair by Nix `==`. The classes are the connected components, so they do not depend on order: one value at two takers is one node, and a factory called with two different contents is two. A class's id is `@/includes/<§2 key>`, qualified by origin, and when one §2 key holds several classes, that plus `/` and the class's least inclusion site as one segment. Its `parentOf` is `null`, the content inside it is keyed under it (`<class id>/includes/<i>`), and a named value reached again on its own path is a back edge to its class. The `==` comparison forces the authored content; one that throws (a lazy `throw` no reader demands, an unfree package's `outPath`) is not the same, so the sightings stay two classes, and named content whose comparison does not terminate (a cycle or an infinite unfolding) aborts the evaluation (identity design §4 row 4). **Named content and string context: a stated boundary.** `==` does not see string context, and a class keeps its least sighting's value without walking the others, so when two sightings differ only in context, the class drops the other sightings' store dependencies silently: a reader of `nodeData` receives the value without it. gen-delivery hands each host its own sighting, so there the loss is confined to one host that holds both. This is a declared exception to the rule that a result is "a value or a named refusal", beside gen-view's stated boundaries. Carrying the loss would need a walk that collects every sighting's context. `==` forces the content but collects no context, and it shortcuts on a pointer-shared value, so it is not that walk: an edge walk overflows uncatchably on a self-referential value shared by two takers (which is a class today, and a value), and a walk bounded so that it refuses past its bound would refuse deep valid input, and gen admits no bound invented to limit cost. It retires when store dependencies become graph edges, unless that lands by walking values. Pinned by `…-static-collapse-drops-the-twins-context-the-stated-boundary` and `…-shared-self-referential-class-is-a-value`. Named content in an applied body (an instance's fired entry, `includeSitesOfInstance`) is keyed by its §2 key and its own sighting. A sighting gen-identity's mint takes that the rung identifies with a static member at its key the mint also takes joins that member's class and names its id, so no static id moves, whatever the class's other members are. A class can mix the two only on the float domain the mint excludes, because above `2^53` Nix's `==` is not an equivalence relation, so the mint takes a float only when its magnitude is strictly below `2^53`: an int beyond `2^53` is `==` to a float the mint refuses (`{ v = 9007199254740993; } == { v = 9007199254740992.0; }`), so the static pair is one class and an applied sighting of the int joins it. Content the mint refuses never joins a static class. Otherwise, content the mint takes is keyed by its content, `@/includes/<§2 key>/<digest>` (`hashIdentity "aspect-content"`), so its id is the same whichever instance or host reads it, and a value every instance fires from one declaration is digested once, at the declaration. Content the mint refuses (a value holding a function, a path or a derivation, or past the mint's bounds) is keyed per instance: its class is the rung's component among that instance's own refused sightings at the key, and its id is that component's least instance-relative site (`<iid>/includes/<i>…`). So one refused value fired by two instances is two nodes, whatever is declared statically, and a sighting the mint takes never shares a class with one it refuses. A reader forces only the comparisons its own answer is made of, and reads a `name` only at its own `name`'s position. An applied named content site carries `info`, its sighting's record: `id`, the §2 key `k2`, and `joined` (whether it joins a static class, decided by the rung without a digest). `info` is lazy, so a reader that needs no id, one that holds no second sighting at the key, never forces the digest. A value whose digest aborts (an `abort`, a missing attribute) aborts the readers of its id and any reader deduplicating it beside a second sighting at its key, and no other reader. The string-context boundary above holds for these classes too. Two kinds of inline content are **not** nodes and stay positions: content nested 256 levels deep or more (a literal that includes itself is 256 nodes, and only a reader descending past them is refused), and a parametric declaration's members, whose unnamed content is keyed per instance (`includeSitesOfInstance`).
- **`unresolvedIncludesOf` lists target-less content, sealed sites and deferred positions.** A declared element already resolves to an `element` site and has no node reference to resolve. Other include entries can be a *reference* (a `keyRef`, a by-value aspect whose key is a node, or a bare string — never a bare string as content; see below), or *inline content* written at the include position (a wrapped fn, a guard record, a deferred closure or policy record, an aspect literal). An anonymous declaration (an aspect literal, or a guard record placed at a static include position, an anonymous parametric node) is an edge in `includesOf`; every other inline position — content past the depth budget, a guard carrier or a guard in an instance body, a function, a deferred member — is published here rather than dropped: index back into `nodeData.<id>.includes` for the element itself. A *keyed* value is inline content only when it was written at an include position — its `.key` and its `meta.aspect-chain` both carry `includes` past their first segment. A bare string is always a reference (a use-site name is a reference, never a declaration), resolved locally against this tree's own registry exactly like a by-value element's `.key`; it is never published here as unresolved content, and one naming no node is refused by name, catchably. A *term* (`readCtx`, `lit`, `list`, `attrs`, …) is not inline content: at a static include position (a node's own `includes`, an applied body's, a multi-definition carrier's unconditional fragment) it is refused by name, catchably, as `unsafe-read` for `ReadCtx` and `Default` and as `static-term` for every other former, naming the aspect and the include position; a term belongs in a `guard` body or a parametric declaration.
- **`includeSitesOf` is every include position of a node, in declared order, classified — and the three relations above are its projections.** Each site is `{ kind = "local"; target; }`, `{ kind = "foreign"; ref; }`, `{ kind = "content"; target; sites; }` (`target` names the content's node, absent where the content is no node; a named content site in an applied body also carries the lazy `info`, its sighting's record, above), `{ kind = "sealed"; }`, `{ kind = "deferred"; }`, or `{ kind = "element"; tag; pos; }`. An element names no node and appears in none of the three projections. Its payload stays lazy. *Content* is a keyed aspect literal written at the include position, or a key-less attrset that is not a guard leaf — the literal in a guard's fired body, which the aspect type never merged — and its `sites` are that element's own includes, classified by the same rule. A key-less literal writing `id` refuses by name where it is read, at its site and at its node's data ([A-IDENT](#aspect-identity-a-ident)). A guard record placed at a static include position is an anonymous parametric declaration: a node keyed at its [source-qualified declaration address](#importing-guards-from-independent-trees), whose site is `local` to it; a named guard's value placed there is `local` to that guard when its declared path, term mint and field set are the guard's, and is refused by name otherwise. *Sealed* is every other inline element: a guard carrier placed by value or a guard in an instance body, whose content exists only once a context is supplied, and a function (a module function in an applied body is sealed, a defaulted, reversible choice pending an owner reading). The rule is one for a node's value and an applied body (`includeSitesOfInstance`). `includesOf` is the top-level `local` and targeted `content` targets, `foreignIncludesOf` the `foreign` refs, `unresolvedIncludesOf` the target-less `content`, `sealed` and `deferred` positions: one classification pass feeds all four, so they cannot disagree. A position is a list index (at depth, a path of them); nothing is minted for inline content. *A parametric declaration publishes its members without firing* (van Antwerpen 2018's instantiation scopes: a declaration's members stay reachable from its instances): its checked body term's `includes` elements, each context-free one resolved once at the declaration (one that refuses there is refused by name, naming the aspect and the include position, wherever the declaration's sites are read, even if nothing instantiates it), and each context-dependent one *deferred* — its target exists only per instance, so it is classified there. A whole `includes` that reads the context, a door body, and a carrier whose record fragments carry sites publish one `deferred`. A `content` site's `sites` is lazy, so a bad reference inside inline content refuses only for a reader that descends into it, and content nested past 256 levels (almost always a literal that includes itself) refuses by name there rather than growing without end.
- **`nodeIdOf` maps the local key a member is named by to its node id.** A consumer naming an aspect by its key reads the id here rather than re-rendering `providerPrefix ++ [ key ]`, which would be a second source for it.
- **`registry` is the cnf-aware flat registry: `flatten` without the misread.** It maps each node's container-relative walk key to its node value, over the same walk the node set comes from, which skips `includes` and every declared class, channel and facet key. So a declared value carrying `name` is not a node here, and a declared value that throws is not forced (`flatten` takes no cnf and does both). Its spine forces the walk only, never an entry value or an `includes` list, so through `projectionFacts` a name is looked up here and in `nodeIdOf` even where another aspect's `includes` throws (`nodes`, `nodeData` and `includeSitesOf` read every list and refuse, as does the whole `graphFacts` record); it is an attrset and carries no walk order. It is the registry the include references resolve against, so every key in it is a key of `nodeIdOf`.
- **`references` is how a consumer resolves a value by the include position's own verdict.** It is this library's instance of `gen-prelude`'s `identifierOf` as data, `{ options; registry = { entries; isCanonical; }; }`, the options it is applied with and the registry it resolves over in gen-prelude's own shape. Bind the resolver once per facts record, `resolve = prelude.identifierOf facts.references.options facts.references.registry;`, and apply `resolve door ref` to get the local key (read the id through `nodeIdOf`); gen-prelude builds its by-hint index in that binding, so an application per call rebuilds it on every miss. The include positions read the same binding, so a value resolves here exactly as it does in `includes`: a member by name or by value, edited or not, resolves to its node, and a re-keyed value, a stampless one and a name naming nothing are refused by name (see "References resolve by identity" below). Nothing is forced until the resolver is applied.
- **`isGuardLeaf v`** (top level, beside `graphFacts`) answers whether a node value is a guard leaf — a `__guard` record, the node shape whose content exists only in a context. It is the predicate the walk itself stops at, so a consumer reading `nodeData` asks it here rather than re-deriving the shape test.
- **`isWrappedElem elem`** (top level, beside `isGuardLeaf`) classifies an aspect element (an `includes` element), a wrapper the aspect type never discharged: it answers true exactly when the element is an attrset whose `_type` is one of `if`, `merge`, `override`, `order` (the records `mkIf`, `mkMerge`, `mkOverride` and `mkOrder` build). `definition` and every other `_type` answer false, as do an attrset with no `_type`, a list and a functor. It forces the element to WHNF and forces its `_type` value, and nothing else, so a wrapper's content is never forced. It is the classification `graphFacts` refuses a wrapper by (`wrapped-include-element`) in a fired body the aspect type never merged, so a consumer classifying aspect elements asks it here rather than re-deriving it. It is that classification only; no generic wrapper or property test is offered.
- **References resolve by identity, never by the key field alone.** A by-value element that is not inline content, and a bare string, resolve through `gen-prelude`'s `identifierOf` against this tree's nodes: a bare string must name a node by its local key, and a by-value element is the node whose stamp (`id_hash`) and `key` it carries — the key only *locates* the candidate, and the verdict compares the canonical entry, minting nothing. So a member resolves whether written by name or by value (including one whose `name` moved its key off its walk id), and each of these is refused by name, catchably, at `gen-aspects.includes (aspect '<id>', include position <i>)`: a key naming no node (a value from another tree, a key set by hand), a member edited off its canonical entry (`base // { key = "app"; }` keeps base's stamp and so is not `app`), a value carrying no stamp, and a bare string naming nothing. A `keyRef` carrying *this* tree's own origin is checked the same way against the walk and refused when it names no node; a genuinely foreign origin names a node in a fixpoint this library does not hold and is not checkable here. A refusal surfaces in every include relation of that node (`includesOf`, `foreignIncludesOf`, `unresolvedIncludesOf`) and in no other node's. The scope is keyed values: a *key-less* node value (a guard leaf, a wrapped fn) from another tree is still read as content.
- **Equal origin and key resolve to the same address.** Another tree with the same origin and key carries the same
  stamp, and a by-value inclusion resolves to the local id. `nodeData` still reports the registered local declaration.
  Give distinct trees distinct `providerPrefix`es to keep their addresses separate, and use `keyRef` for cross-tree
  references.

#### Edited copies of registered aspects

An inclusion such as `config.aspects.role // { nixos.marks = [ "new" ]; }` supplies a body for the
registered `role` address. A second name for this value keeps that address. A member, string or
`keyRef` uses the registered body. Each receiver walks its written static includes in preorder,
then takes new addresses from each firing round in order. The first body at an address supplies its
classes and its children. A later arrival compares its keys and resolved include positions with the
first body. The comparison reads the losing list without opening its children's lists or class values.

A visible difference refuses with both places: other keys, or a list of other targets. So a copy that only takes
includes away is refused beside its source too. What differs in class values alone is not seen, and the first body
counts: a class written anew, or one written where the source leaves that declared class empty. Neither is an edit
inside a losing copy with the same include targets. The copy's list can hold the elements of
its source's list in any arrangement: moved, left out, repeated, or changed themselves, as in
`map (e: e // { nixos.marks = [ "new" ]; }) role.includes`. A value with a `name` that the copy changed is another value
than the one its source has. A new inline aspect or function there, or in the list of an element there, needs its own
declaration. What the list of another aspect holds is written already, so it can stand there. An edit of a function or a
guard in the list is refused, unless it only adds an empty field. The same holds for `aspects.b = config.aspects.a // { … }`
where `a` is a guard or a function, or has one beside plain definitions: write what `b` adds as a definition beside it,
`aspects.b = mkMerge [ config.aspects.a { … } ]`.

A function at a class key, which gen-rules moves into the list, is part of its class. A copy that keeps both has both.
One that writes that class anew or takes it away and keeps the list, or writes the list anew and keeps the class, is refused by name
when the class is asked (gen-delivery). `role.includes ++ [ … ]` keeps it.

Where something can be cut, by a declared cut key or by `cuts` of any scope in the call, the cuts are decided from the
registered lists. So a visible edit and an edit of the copy's own cuts are refused there, where an include of the copy is
followed. A copy that a cut stops is not compared.

A guard has no field of an aspect, and a context function is one once it is lowered. So whatever an edit writes on one,
`aspects.b = config.aspects.f // { … };` or `guard c body // { … }`, a right class as well as a misspelt one, is refused by
name where the aspect is used, whether the guard holds or not, and wherever the edited guard is then put: under a second
name, among other definitions, in another guard's body, in a list, or as what a function returns. Write what it adds as a
definition beside it, `aspects.b = mkMerge [ config.aspects.f { … } ];`. An edit that says nothing, `// { includes = [ ]; }`, is none.
Two edits are not seen: a `condition` or `body` written over a guard that stands in a list, which still names the guard it
was made of, and one of a guard among other definitions that a context function returns.

What an edit writes on a copy of a plain aspect is judged as in a definition: a misspelt class or another orphan leaf, a
key that a closed gate refuses, a context function at an undeclared key. Under `closedKeys` and `recursiveClosed` a copy in
a list, and an element of a copy's list, are refused by who visits them; with no gate an undeclared key of an element is
not seen, in a copy or written in place. A module function that an edit writes at an undeclared key is applied by nobody,
so a misspelling in it is not seen. An aspect that is taken as it is says nothing new,
wherever it is put: one from below a key that `freeformKeys` lists keeps its nested aspects, and only what an edit adds is
asked for. Each aspect says at `meta.__typed` with which options it was typed, those of a module of its own included, and what its
type left at other keys. So an option that only it declares, or only the tree or the namespace that it comes from, stays one here,
and a misspelling in an edit of it is refused as in any other. An aspect whose `meta` was taken away, `removeAttrs config.aspects.a [ "meta" ]`,
is judged by the options of this tree alone, and the refusal says so. One that was made by a gen-aspects without `meta.__typed` is
served, and an edit of it is not seen.

An edited guard that is put at an undeclared key inside another guard, or beside one, is refused to who uses the aspect above it,
since nothing below a guard is an aspect of its own. A package that an edit puts at a listed key of a copy in a list stays there.

Beside other definitions of a second name, `aspects.b = config.aspects.a;` adds what `a` says to `b`, whose place, `key` and
generated `name` and `description` stay its own. Alone it stays a reference to `a`. An edit of a plain `a` adds what the edit
says, and is refused where the same text in two definitions is.

What `a` says of a class or a list is settled in `a`, and a priority on the whole of one ends there. So `b` gets what including
`a` by name gives: `null`, under `mkForce` too, is that `a` gives the class nothing, and what `b` writes stays. A channel
without an option of its own reads the same. To empty a class of `b`, write `mkForce null` in `b`. nixpkgs refuses a `null`
beside content here, also one that nobody wrote. Two things are not as by name. What `b` takes is content of `b`: a host with
both `a` and `b` gets it twice, and by name once. And a force or a default of `b` on the class or the list acts on the `a` that
it takes, and not on one that it includes.

The default of an option that an aspect module declares counts as written, so another value for it in `b` is in conflict: force
one with `mkForce`. Where `b` takes `a`, `a.includes = [ config.aspects.b ]` stops with "infinite recursion encountered": write
`a.includes = [ "b" ]`.

Declare a changed aspect separately, for example `aspects.fresh.nixos.marks = [ "new" ];`, then include
`config.aspects.fresh`.

#### A node's children as one include

`childrenOf cnf aspects path` is a node's children as include elements, and `childBundle cnf aspects path` is the named include value over them, so "include every nested child of X" is one include element with one identity:

```nix
p.includes = [ (aspects.childBundle cnf config.aspects [ "loom" ]) ];
# childrenOf cnf config.aspects [ "loom" ]
# => [ { origin = [ ]; path = [ "loom" "gate" ]; … } { …"loom" "warp"… } { …"loom" "weft"… } ]
```

- **A child is exactly a walk node whose `parentOf` is the parent**: a nested aspect or a guard leaf directly below it, in `attrNames` order. Class content, structural options and primitives are not children. The predicate is the walk's own (`lib/walk.nix`), read one level down.
- **Each child is a structured `keyRef` under the tree's origin**, so an include site with the same origin checks it (a dangling one refuses by name there), and one with another origin publishes it in `foreignIncludesOf`.
- **The origin and the coordinate are the tree's, checked, never the caller's claim.** The parent's stamp is re-derived under `cnf.providerPrefix` and compared with the one it carries, and its declared path is compared with `path`. A tree stamped under another origin, a stampless one, or a node handed in at a path it was not declared at refuses by name. An absent parent, a guard leaf, class content, the container `[ ]` and a path that is not a list of strings refuse by name too, so no refusal reads as a childless node.
- **`childBundle` is ONE node wherever it is included from one gen-aspects source in one evaluation.** It is a raw named value: its `name` is `toJSON { origin; path; }` (injective over the pair) and its value carries the children's references, so two parents are two nodes, and two trees with one origin and parent path but different children are two classes. The bundle node is a root, as every named include node is.
- **Only the node's attribute names, each value's shape and the parent's stamp are read.** No child content and no `includes` are forced, so a bundle may be written inside the tree it enumerates.
- **Bind `childBundle cnf` once per `cnf`.** The door is taken per call, so an unbound call pays it each time.

A framework builds the graph from these with `gen-graph.fromRegistry`, or lifts them into a `gen-scope` evaluated scope read by `resolve`, and expresses its named views over `gen-select`'s algebra; the registry above is one such view.

## API Reference

The `.lib` value exposes the five aspect types (incl. `aspectsRoot`, the re-rooting container), the value-shape introspection (`canTake`), the instance mint and relation (`instanceOf`, `instancesFor`), the identity/introspection utilities plus `guardKey` and `keyRef`, the schema-and-registry entry points (`mkAspectSchema`, `flatten`, `graphFacts`, `projectionFacts`, `includeSitesOfInstance`, `isGuardLeaf`, `isWrappedElem`, `keyCategory`, `structuralKeys`, `cnfKeys`), and the guard vocabulary (`mkGuardVocab`, `applyGuard`, `pred`, `guard`). The roster itself is the binding, not a count restated in prose — read `lib/default.nix`.

```nix
aspects = gen-aspects.lib;
```

### Types

- **`aspectsType cnf`** — top-level container. Submodule with `freeformType = lazyAttrsOf (aspectType cnf)` and fixpoint (`_module.args.aspects = config`).

- **`aspectSubmodule cnf`** — aspect entry. Submodule with structural options (`name`, `description`, `key`, `id_hash`, `meta`, `includes`; a `cnf.keySemantics` key naming one, or naming a key the module engine owns in every aspect's option tree (`_module`, `_freeformOptions`), is refused by name at the `cnf` door), one option per declared `cnf.keySemantics` key built generically from its category (class → `nullOr deferredModule` defaulting to `null`, channel → `raw`, facet → the entry's `option`/`module`, cut → `listOf raw`), and freeform for undeclared (nested) aspects. A nested aspect whose every definition is switched off (`mkIf false`, `mkMerge [ ]`) is the aspect `{ }` gives at that key: its own name, path, `key` and `id_hash`, and no content. Listing the key reads no condition. Below a switched-off aspect, where only modules of the aspect write, a switched-off key is refused by name: a module that writes a nested key under a condition writes it there again, without end. One written under a priority (`mkForce (mkIf …)`) by an aspect module still has no end: the evaluation overflows, as before.

- **`aspectType cnf`** — Palmer flat dispatch. One type, dispatch in merge. Attrsets and module functions → `aspectSubmodule`. Guard records → checked against the `cnf`. A guard body's undeclared keys get the static body's judgement (the closed-key gate, the orphan leaf): a plain-data body where the record is checked, and a body whose keys exist only once fired (a context read, a door's output) at its firing, by key name only, so no fired field is forced. Under `closedKeys` an element of an `includes` list, written in an aspect or fired by a body, is refused by name where it is visited if it has a key that is not declared or listed, and the value under that key is not read; under `recursiveClosed` the value decides, so it is read. A value under `mkForce`, `mkIf` and the other properties is judged as what it comes to. Known residues, served unjudged: a fired value's orphan leaf, a fired key of the aspect itself below a listed `freeformKeys` key or under `recursiveClosed`, and, in open mode, a guard body's empty nested aspect, which `graphFacts`' dead-nested warning does not reach. A context closure → refused by name, naming the gen-rules door. A functor-form module function (an attrset with `__functor` whose `__functionArgs` are satisfiable by `cnf.moduleArgs`) → refused by name, telling the author to write a lambda; a functor with malformed formals is not one (`canTake` is total on it). A functor context closure (an attrset whose `__functor` yields a closure that is not a module function) → refused by name, as a lambda closure is: the submodule would read it as config, and gen-rules' lowering does not lower a functor at an aspect position. Both functor refusals also meet a functor at a nested key of a plain definition beside a guard record, which is coerced into that key's `includes` as a lambda is. A refusal value at any aspect position → refused by name, naming its encoding, its code and the gen-rules door. The encodings are recognised by exact shape: gen-program's record `{ refused = true; code; … }`, the Either left `{ left = { code; witness; }; }` (gen-algebra, gen-rules), the failure-list left `{ left = [ failure … ]; }` (gen-types and gen-schema `runValidators`, gen-algebra `collectErrors`), and gen-bind's crossing refusal. An encoding whose keys the aspect type declares is the author's aspect and is not recognised. Primitives → passthrough.

  A whole package such as `pkgs.hello` belongs in a class option such as `nixos.environment.systemPackages = [ pkgs.hello ];` or in a datum declared by `keySemantics` or listed in `freeformKeys`. Each record in `includes` is subject to the rules for include elements.

- **A guard carrier folds surviving definitions by the law of each key.** A single guard can pass a property such as `mkIf` on as data for the consumer to discharge: at a channel, a facet, `includes` or a nested key. Its `name` and `description`, and a `key` or `id_hash` it writes, at any depth, pass the same law as with several definitions, each where it is read. The body of a guard that stands at a key of another guard's body is handed on as it is written. A class keeps each definition and its file in the same order as an unguarded aspect. `includes` keeps survivor order. A raw channel stays opaque. An undeclared key starts another aspect position, where properties on a winning definition pass down to its keys. Reading a class can still force a sibling that throws.

- **What an aspect's modules say holds for every instance of it.** A module that is mounted into every aspect (`cnf.aspectModules`, a facet's `module`, the schema's `schema.aspect`) writes its `includes`, a channel's value, an option's setting or a class into a guarded aspect as it does into a plain one. Where the guard fires, the definitions that hold and the modules meet in the aspect's own submodule, once for each instance and by priority like any other definitions, and `config` is that instance.

  ```nix
  cnf.aspectModules = [ ({ name, ... }: { thread.marks = [ name ]; }) ];

  aspects.hem = guard (pred.has "loom") { thread.marks = [ "tacked" ]; };   # at a loom: "tacked" and "hem"
  ```

  - *A guard decides whether the aspect is there.* With no definition that holds there is none, and no module writes into it. `mkIf false` over the only definition is not the same: it leaves an empty aspect, which the modules do write into. Beside a guard or a function it counts for nothing. An off guard beside a plain definition takes nothing away.
  - *The modules speak once, where the aspect stands.* Where some definitions hold at a node and others are functions for the entities below it, the modules are in the part that is held at the node, and the parts below carry none. Where nothing is held there and the aspect is one function of the entities below, what the modules write is there once for who reads it too. What they write is found for each entity below by itself: all definitions that hold for it are folded as in a plain aspect, and what survives of the modules' content is kept. Two users' values never meet, a `mkForce` or a `mkIf` counts as it does in a plain aspect, and content that a definition outranks is in no answer. A definition of a module that adds nothing to what an entity has, and takes nothing away from it, counts as not written for that entity: an empty list or class, or a reference that the entity's list holds already, whichever way each names the aspect. An empty value with a `mkForce` counts where there is something to take away. Only the head of a class is looked at, so `{ marks = [ ]; }` is content. The value of any other key is compared as it is written. The aspect holds one content for all of them: nothing, or what the modules write for one of the entities, less the references it holds already. Where none of these gives every entity what its own fold gives it, reading that key is refused by name, and the keys that do not depend on it are served: make the definition say the same for all, or list the aspect at each entity. An aspect that arrives only through another one in the list, or a guard that is false here, still counts as added. With no entity below, the definitions held at the node decide. A class of one reader is one contest, so what a single user's definition outranks is there for none. Several functions with nothing held are refused (`instancesFor`, below). What a module cuts is cut for the whole aspect.
  - *A conflict is one.* A module and a guard that set one scalar to different values are refused, as with no guard.
  - *A function written at a class key is a part of its aspect.* No module is applied to it. It is content of its class and only stands in the list: what a module writes into the list never takes it away, and it is there once for each who asks. A module that forces its class does take it away, and a module's default class yields to it. A module that asks sees the class as written, and the list without the function.
  - *Places.* An aspect written in the list of a guarded one is an aspect too, and is keyed under the instance; one with a name keeps its id. Where a module may write something, the list of an aspect with several definitions has the order of the plain aspect, and what a module writes into it takes a position, so an inline aspect there can be counted at another one. The part held at a node with parts below it is an instance of that node alone, so those ids differ from the ids of the same tree without modules. A module, or a module function of the aspect, that writes `includes` or a nested key makes the places of a guarded aspect's list known only where it fires, so `includesOf` lists none of its references.
  - *A guard that a module writes into the list* is decided for each who reads it, as in a plain aspect: nothing where it is false, its body where it is true, and one for each user where it asks for a user.

- **Consume a typed channel or facet at its option.** One guarded definition supplies the written value. A carrier supplies `mkMerge` of definition records with their original files. For a nixpkgs submodule option that destructures definitions as `{ value, file }`, convert records to `{ _file = file; config = value; }` before placement.

- **Import a module-declared key into the evaluation that declares it.** This includes module facets, `meta` and options declared by aspect modules. One or more surviving contributions yield a module with `imports`, each contribution setting the key under its original `_file`. This also applies to a single placed guard. For example, read `meta.tag` from the receiving evaluation after importing `fired.meta`.

- **Two lists at one undeclared key are joined, under guards as without.** Several definitions that hold at such a key join their lists, as the aspect type does where no guard stands; a list beside anything else is refused by name. The order of the joined list is not promised.

- **A plain definition beside a guard is judged as it is alone.** An undeclared key of it that the freeform slot refuses (the closed-key gate, the recursive gate, an orphan leaf, a guard body below an undeclared key) is refused with the same text, whether the guard fires or not. A definition of another aspect carried by value beside one of its guards (an alias, a copy of one, another tree's aspect) is judged the same way, under the priority the two have together. Discovery lists such a part without judging it, and reading it refuses: the node list of `graphFacts`, its `includeSitesOf` and `flatten`'s keys refuse nothing for it, while `instancesFor` for a node that selects the aspect (and so a delivery over it) and a firing of the value `flatten` hands out meet the refusal. A direct read of the applied instance of the tree's own value (`instanceOf`) meets it at the bad key only, and a declared key beside it is served, as it is with no guard there. A definition that loses by priority to another plain one is not judged; one that only a guard's content overrides is.

- **`aspectOrFn cnf`** — `either aspectType aspectSubmodule`. Recursion-safe binding for `includes` and nested aspect positions.

- **A context closure** crosses the gen-rules door, which lowers it to a door node, so declare the aspect through the framework's surface or write it as a guard term (`guard (pred.has <coordinate>) <body>`). The refusal naming that door meets a context closure anywhere a gen-aspects type reads one (an aspect, an `includes` element, a definition beside others), and `applyGuard` handed a closure. A closure inside the result of a module function written at an aspect position is refused the same way; the message says the lowering does not enter that result.

  **The declared set and the node kinds.** A framework declares its coordinates as `cnf.nodeKinds`: `null`, the default, is the open world; a list declares its names, all of them node kinds (`[ ]` is a closed world with no coordinates); an attrset `{ <name> = <bool>; }` declares its names and marks a node kind `true`. Any other value is refused by name. A context key *is* the name of the node kind whose value it carries (node kinds are the framework's to declare). A guard's condition is a term, not an aspect: it reads the context unnarrowed, and a read of a coordinate outside the declared set (with this library's own `class` and `tags`) is refused when the guard is checked. A function that takes `class` or `tags` without a default is refused by name when you ask what the node receives and nothing in `suppliers` holds that name, however the function is written; once something holds it, the function gives nothing where it is absent. A framework that lists the name in `cnf.nodeKinds` makes it its own, and such a function then gives nothing where nobody supplies it.

  *What the declaration means for a class module.* A function written at a class key (`nixos = { user, env, config, ... }: …`) is content of its class, and the declaration says what a name its reader lacks is. A **node kind** is something to fan over: where the reader has no entity of it, there is nothing to fan over and the module gives nothing, read or unread. An **argument** is a value the module is handed: where the reader lacks it, the module is still delivered, and the argument is a refusal by name (`class-argument-absent`) at the place that reads it.

  | `cnf.nodeKinds`        | a missing name is a node kind                                                                                | a missing name is an argument                                                                                             |
  | ---------------------- | ------------------------------------------------------------------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------- |
  | `{ <name> = <bool>; }` | declared `true`                                                                                              | declared `false`                                                                                                          |
  | a list                 | always                                                                                                       | never                                                                                                                     |
  | `null`                 | an entity below the reader has it as its `key`, or some supplier holds it and the next column does not apply | no entity below has it as its `key`, and an entity the module fans out to has it in its `bindings`, or nobody supplies it |

  A declaration decides alone: under a list or an attrset, whether some entity or supplier holds the name is never asked. Only `null`, which declares nothing, reads the records.

  So a framework that wants a missing argument refused declares it `false`:

  ```nix
  nodeKinds = { host = true; user = true; env = false; };

  # on a host with no users: nothing, since there is no user to fan over
  # on a host with users and no `env`: delivered for each user; reading `env` refuses by name
  nixos = { user, env, config, ... }: { … };
  ```

  Under `nodeKinds = [ "host" "user" "env" ]` the same module gives nothing on every host without an `env`, and nothing says so: the list says that `env` is a kind, and there is no entity of it. That holds on a host whose user `ann` binds an `env` of its own too. The cure is `env = false`: there the module is delivered for each user, and `env` refuses where it is read, since a value bound below the reader is not read from above. The answer is one for a function in a plain aspect and for one inside a function. Four edges of it:

  - A name with a default is no demand: its absence decides nothing, and the module takes the default. The kinds without a default still decide who gets it, so `{ user ? D, vm, ... }` on a host with two vms is delivered once for each vm.
  - Mark an entity's own kind `true`. Marked `false`, a name that is some entity's `key` contradicts the records: where one entity the module fans out to has such an entity and another has none, only the copies that lack the fewest names are delivered, and the others are left out without a word.
  - A module that names kinds whose entities stand beside each other (`{ user, vm, ... }` on a host with both) asks for their product, which no entity holds. Its class is refused by name (`class-kinds-separated`). The product takes one entity of every kind the module names, all agreeing on the entities above them: `{ user, dot, vm, ... }` has one where a user has a `dot` and the host has a `vm`. Where it has no member the module gives nothing: no `vm` on the host, a `dot` only on another host, or, at a cluster, `{ host, user, vm, ... }` when no host has both.
  - An argument that the class's own module system has, in `specialArgs` or `_module.args`, is read there. This holds for an argument only: a kind that is missing gives nothing all the same.

  **`null` and the suppliers.** Under `null`, `instancesFor` takes the declared set from its `suppliers`: the names are the keys their entries hold. A `pred.has` over a coordinate the scope lacks is then

  | the name                          | the test                                                                                   |
  | --------------------------------- | ------------------------------------------------------------------------------------------ |
  | held by some entry of `suppliers` | false, and `pred.not` of it true                                                           |
  | held by no entry                  | refused: no instance, and not in `declined`, so a reader of the relation refuses the reach |

  A condition testing a name no entry holds is refused as a whole, wherever the name stands in it, unless a test before it already decided the condition (`pred.any [ pred.always … ]`). The same holds for the condition of an `If` in a body, where the field refuses when it is read. The answer therefore depends on the whole fleet's data: while one host supplies `port`, a guard testing it is off on every other host; once no scope supplies it, the same guard is refused there. A framework that wants "off" in both cases states the name, in an entry no scope uses as a source (`suppliers."<any name>".port = null;`, whose value is never read). A framework cannot ask `instancesFor` to refuse every absent coordinate. `instanceOf` and the guard vocabulary (`applyGuard`, `applyGuardWith`) hold no suppliers, so under `null` they do refuse it.

  **What the caller owes under `null`.** Neither half can be checked, because the relation cannot tell a missing value from an absent one:

  1. *Every name is in `suppliers`.* A name left out is refused, never read as false.
  2. *Every handed scope is complete.* When the relation is built, a scope's `sources` hold everything bound on it, the bindings of its own containment record and of every ancestor's included. A value bound and left out reads as **false** there: `pred.has` drops the aspect without a word, and `pred.not` turns it **on**. So a relation is never built before a policy that may still bind a value on one of its scopes.

  *The names are known before the relation.* A test of an absent coordinate reads the names of **every** entry of `suppliers` (never a value), not only of the entries the scopes use. An entry whose names depend on this relation's own answer recurses without end, and Nix does not say where. Where one relation's answer decides what is bound next, build two: the first over the suppliers known then, with a name a later stage may bind stated as above, and the second over `suppliers // { <the later entry> }`.

- **`instanceOf cnf { scope ? { }; } { aspect; context; sources; } value`** — the instance mint. A parametric aspect (a first-order guard, or a guard carrier) applied to a context is a node of its own, the instance: `{ id; entry; formals; scope; }`. A first-order guard receives its DERIVED READS, the coordinates its condition and body terms read, so it is keyed on what it reads and not on the whole context. `formals` maps each key the aspect receives at `context` to its entry in `sources`, the identity of the entity or argument binding that supplied it, and `id` is `hashIdentity "aspect-instance"` over `{ aspect; formals; }`. So two contexts handing the aspect different values are two instances, two that differ only in keys it never reads are one, and a guard that reads nothing is one instance everywhere. `entry` is the guard fired at `context`, and `scope` its instantiation scope: the closures of the door nodes its firing left in `entry` unfired. Such a node fired later through `instanceOf` handed that `scope` reads its closure there; handed none, the door re-applies the outer to recover it, the same value at one outer application per firing. Each class value of `entry` (its own class keys, and those of its key-less unnamed plain inline elements, recursively) is placed and labelled where it stands. A class-root `mkIf` is discharged as the static class option discharges it: `true` gives its content (through nested root `mkIf`), `false` gives `null`, and a non-Boolean condition refuses, catchably, with gen-merge's text, `‘mkIf’ called with a non-Boolean condition`. A class-root `mkOverride` or `mkOrder` gives its content, and a root `mkMerge` in which a piece has a priority or an order folds its definitions through the class option type, which reads its conditions. A `mkMerge` in which none has is left as written, and its conditions stay for the terminal, so one may ask what the host itself came to. nixpkgs takes no `mkMerge` for a module, so gen-delivery hands such a value on as its parts; whoever reads an entry without it calls `classModuleAt file value`, which gives the module, labelled `file`, and returns anything else as it is. A priority on a whole class ranks what one aspect says of that class, and ends there. For example, if a guard gives `nixos = mkForce { packages = [ "a" ]; }` and another aspect gives `nixos.packages = [ "b" ];`, both packages reach the host. To force the package list across aspects, write `nixos.packages = mkForce [ "a" ];`. Properties inside the module, including those returned by a module function, still reach the terminal. A function of the user gives one instance for each user, and those rank against each other at the host that receives them: `nixos = (if user.name == "ann" then mkForce else lib.id) { … };` leaves ann's value there and bob's only at bob. One instance alone cannot show that, so `instancesFor` leaves the priority on the value, and gen-delivery's `project` ranks the values and takes it off. Whoever reads the relation's entries without gen-delivery sees the priority act on everything beside it. The value carries the static fold's label, `<file>, via option <loc>.<class>` (an inline element's `<loc>.includes.<i>.<class>`). A plain attrset gains `_file` in place, an authored `_file` stays, and a lambda becomes a functor that keeps its formals and labels its result (`builtins.isFunction` is false of it). The discharge reaches every applied class-root `mkIf`, not only a lifted closure's: one over a body with `imports` or `options`, or over a module function, which module-level push-down refused, now reads as its static twin. Named content, guards, references, terms and keyed elements are left as authored, because named content is identified by its value; gen-delivery takes a class priority off named content where it delivers it. So a named include whose class value is a `mkIf` over `imports` is still refused at the terminal. A lifted node's label names where the node lands (`<aspect>.includes.<n>.<class>` on the door path), not the class key the closure was written at. `id` reads none of this, and the condition is forced when the class value is read to WHNF (`hasClassContent` forces it), where the static class option forces it. `scope` never enters the id, and it is the caller's to hand the right one: it is checked only by key. A key with no source and a source that is a value rather than an identity are each refused by name. So is a guard, or a carrier's fragment, checked under a declared set other than `cnf`'s (`one-declared-set`, the text its firing refuses with), where only `formals` or `id` is read too. No source is refused by its kind tag, since a framework names its own kinds: holding no graph, the mint admits any identity, an aspect's or an instance's included (`instancesFor` refuses its own nodes').

- **`instancesFor cnf aspects { suppliers; containment; cuts; } scopes`**: the instance relation, `{ byNode; vertices; instantiates; reaches; nestedAt; declined; undecided; cut; containment; innermost; outranked; }`. An aspect of several definitions is resolved per definition: those that hold at a node are one instance there, and those that hold only for entities below it are one for each of those. `outranked.<node>.<class>` names the instances whose value of that class is dropped at the node, because another definition of the same aspect defines it under a stronger priority; the instance's `entry` still holds the value, and a reader leaves it out (gen-delivery's `project` does). `undecided` gives the reason where a function lacks `class` or `tags`, and for [a function in a plain aspect's list](#a-function-in-a-plain-aspects-list) that an instance leads to: a reach in none of `reaches`, `declined` and `undecided` is undecided too, and gen-delivery's graph `undecided` lists them all. Each node supplies `members` and `sources` and can also supply `lookup`. Both maps name arguments through `suppliers.<source>.<key> = <value>`. Only `sources` holds entities for descendant searches, including at a nested vertex. For example, `sources.spool = s; lookup.loom = l;` lets the aspects read `loom` directly without visiting its descendants, while still reaching the descendants of `spool`. To require descent from both entities, place both in `sources`. An agreeing overlap keeps the hold. Conflicting source identities for one key cause a named refusal. `containment.<identifier> = { parent; key; identity; marked; bindings; }` is the entity graph's one-step containment, handed as data and required (`{ }` when there is none): gen derives each entity's coordinate (its key and argument bindings and every ancestor's; an argument binding re-declared below shadows the ancestor's for what is asked for there or below, as a new binding id, and an entity key is bound once along a chain) and its descendants (never through a marked entity). A node's members are walked through static aspects to the parametric ones they reach, and each is minted at the node's own tuple, or, where that tuple does not satisfy its condition, once per descendant whose coordinate does and whose crossed levels below the node's entities the aspect takes (a `{spool}` aspect at a thimble fans over its spools; a `{dot}` aspect at the thimble does not reach through the spool level, a `{spool, dot}` one fans over the pairs; a descendant brings its entity keys alone, and the arguments are the asking entity's, its own else the nearest above it, with whatever the node itself binds or looks up, so a value set only below the asker is not read): `reaches.<node>.<aspect>` lists those instance ids, each once at its first occurrence, siblings in the descendants' identifier order; never in id order, since an instance id is internal addressing that nothing durable may depend on, and it moves when its aspect is renamed. The order is canonical by construction (ruling 13). Every instance is one vertex, `vertices.<id> = { formals; entry; scope; }`, however many nodes reach it (with `parts = true` where a node is served its inner parts, below), and `instantiates.<id> = [ <aspect> ]` is its edge to its declaration (van Antwerpen 2018's `I` edge): following `instantiates` then `includes` from an instance answers the declaration's resolved members, and the substitution is the vertex's `formals`, applied to each field of `entry` where that field is read, so one member that refuses refuses at its own read, named by aspect and field, and nothing else does. The parametric aspects among its members are minted, per node and [per occurrence of it there](#for-whom-an-included-aspect-is), at the meet of what the occurrence stands for and that node's tuple, fanning out the same way; `nestedAt.<node>.<id>.<aspect>` is the union over its occurrences; the vertex itself is shared, one id and one application. A function written in an instance's `includes` that reads a coordinate the instance does not take is an INNER PART, unless every node that can reach the instance binds that coordinate to one source; then the nodes read it alike and it is content of the shared `entry`. An inner part is an instance of its own: `entry.includes` holds it unfired, and it is one more instance of the declaration it is written in, minted per reaching node by the rule of a part included by name, under `nestedAt.<node>.<id>.<that aspect>`. A part whose condition is decided false everywhere is no edge, and where no part of the instance is served the declaration is listed in `declined`; one that is undecided (an absent coordinate with no declared coordinate set) leaves all the parts of that instance out at that node, so a reader refuses them there and nowhere else. An inner part that carries `writtenAtClassKey = "<class>"` was written as a function at that class key and moved into `includes` (gen-rules sets the mark). It is content of its class, so it is delivered even where its reader lacks an argument it names, and the argument is then a refusal by name (`class-argument-absent`: the argument, the class key, the aspect and the node): a module that never reads it is served, and one that does is refused where it reads it. Where the reader lacks a node kind it names, it gives nothing; which name is which, the declared set says (above). A guard placed in a plain aspect under the same mark is read by the same rule. An argument the class's own module system has, in `specialArgs` or `_module.args`, is read there instead. In the instance's `formals` the absent argument has a source of its own, minted over its name, the function's declared position and the asking node. The same function written in `includes` gives nothing there. A static aspect inside a body resolves at the reaching node's scope. A pair no tuple supplies has no edge. `declined = { reaches.<node>; nestedAt.<node>.<id>; }` publishes the decision beside the edges: an entry per handed scope and per (node, vertex) listing, ascending, the walked first-order guards with no edge whose condition was decided FALSE at every tuple tried (an `eq` that does not match, or, under a declared coordinate set, an absent coordinate). A guard whose condition the evaluator refused (`has` over a coordinate the scope lacks under the open world) and a guard never walked there are in neither, so a consumer that finds a reach in neither refuses it; a function written at a class key is always decided, so one that gives nothing is declined; a declined reach is no edge, and `declined` only tells a consumer that, never what to fold, count or order. Malformed scopes and containment records refuse by name, and so does a node binding an argument against the coordinate of an entity it binds (the override belongs on the containment record, where it shadows). A source that is a node of the relation's own graph, an aspect node's id or one of its vertices, supplies no argument and is refused by name; the test is membership, never the kind tag, so a framework node kind spelled `aspect` is admitted, and so is an instance id minted by an earlier relation. The relation carries the `containment` it was handed, unchanged, and publishes `innermost.<node> = [ <identifier> ]` per handed scope, in identifier order: the containment entities whose identity the node's sources bind (by identity, never by the node's name) that no other bound entity is contained in. A reader of the relation (gen-delivery's `forward`, through `project`) takes the entity graph from that one value, never a second time.

  **What was cut.** `cut` is `null` when the declaration has no key of category `"cut"` and `cuts` is `{ }`. Otherwise `cut.<node>` is `{ decided; pending; }`, both `{ <place> = [ <aspect id> ]; }`, and reading it opens that node alone. `decided` holds, for each place that was visited, the includes that no visit followed because each of them had a cut on the target. `pending` says the same of what stands behind a guard that nothing decided, as if every function there ran, so a reader can answer "no" for a target that no outcome could bring; the guard's own list does not count there, since it comes only with the guard. A place is an aspect's or an instance's id, with `/includes/<i>` for each level of inline content below it, and `""` is the node itself; `cuts.<node>` takes the same names. `reaches`, `nestedAt` and `declined` hold only what was asked for, so a target that is cut everywhere is in none of them. gen-delivery reads both sets and applies nothing itself.

  **Three demands.** A membership question reads `byNode.<node>` and checks what that receiver reaches.
  Its row holds `vertices`, `instantiates`, classified `sites`, `reaches`, `nestedAt`, `declined`,
  `undecided`, `openParts`, `outranked` and `supplied`. The last view maps addresses whose winning body
  was supplied by value to `{ holder; pos; sites; }`. The holder is a selected static address or fired instance id.
  The position is the list of include indices from that holder's selected entry to the supplied value.
  The sites classify its children. A local reference there carries its address with no supplied body or list.
  Supplier and containment checks still apply to the relation.
  A row rejects sources that name an aspect of the tree or an instance that the receiver reaches.
  Reading the whole `vertices` map also checks sources that name instances reached only by peers.
  Fleet fields such as `reaches`, `nestedAt` and `vertices` walk all receivers, even when followed
  by a lookup. Where a guard is among the definitions of an aspect that is refused they are served, and its vertex too, but for its
  `entry`; a mistake in an aspect without a guard, or in a copy of one, is refused to who reads them, as it is to who reads the aspect.
  `formals`, `scope` and `parts` say what the aspect was applied to, not that it is right, so read
  `entry` before you act on them. Asking for an element id can require peers to establish the copy number. Exact open
  evidence can depend on another receiver reaching the same holder. Fleet reads can also check
  duplicate names across roots.

  A nested function such as `{ host, ... }: { sub = { user, ... }: { description = user.name; }; }` has one field on the shared host entry. Readers reaching that entry must supply the same source for each argument the function reads. Identical display names do not establish agreement. An optional argument can be omitted by every reader. Missing required arguments and disagreements are reported when the field is read. Removing a reader can change that answer without changing the host's id.

  A generated nested guard for an open pattern may carry `__openDomain`. This records the names admitted by the door's `declared` and `nodeKinds` restrictions, beside the placement information supplied by `writtenAtClassKey`. Without it the reader assumes the whole context is visible. The domain is used for the agreement check only. It is absent from the id and from the published field.

  Supply every required argument at the reader first. For delivery to each user, put the function in the enclosing aspect’s list (`g.includes` for a field under `g.sub`). A function that reads only captured arguments needs no surviving reader. A class function written at `g.sub.nixos` belongs at `g.nixos` for per-user delivery. If each user needs a separate field, declare a separate aspect taking `user` and list it at the user.

  An `includes` priority compares definitions at the same receiver and occurrence. A list on a parent competes at a child where it applies. A child's force or empty list leaves the parent's own list and its siblings' lists intact. An independently listed route still reaches its target. Cut it to close that route ([Cutting an aspect out of a subgraph](#cutting-an-aspect-out-of-a-subgraph)). Classes still resolve in the receiving module evaluation.

  When all of several definitions need a descendant, a list added by a mounted aspect module has no instance at the listing scope. Reading a class there refuses if the module's ordinary or stronger list would be lost, even when a descendant forces an empty list. A weaker list such as `mkDefault` or `mkOptionDefault` may still be outranked by a stronger descendant list. In that case the read succeeds and the listing scope loses the default. Put the list in a plain definition of the aspect at the listing scope, or in an aspect listed directly by the descendant.

  A vertex's `entry` depends on its id within one relation only: two relations over one tree can hold the same id with different content, so never join the vertices of two relations by id.

  ```nix
  one = instancesFor cnf aspects tensionTaut scopes;    # one.vertices.<id>: the text "tension-taut"
  two = instancesFor cnf aspects tensionSlack scopes;   # two.vertices.<id>, the same <id>: "tension-slack"
  ```

### Configuration (`cnf`)

`cnf` is a **closed vocabulary**, not an open attrset. Every entry point that takes one constructs it
through a single `checkedCnf`, so a key outside the recognised set is **refused by name** — the
refusal lists the offending keys and renders the recognised set; a key the library no longer reads
is refused like any other unknown key (a class is a `keySemantics` entry,
`keySemantics.<class>.category = "class"`, never a `classes` key). The refusal is a `throw`, catchable with `tryEval`, and reachable by forcing
the entry point's own result. The recognised set is `aspects.cnfKeys`; read it from there rather than
restating it. The default behind each key stays internal — the question a consumer asks of this
surface is whether a key is recognised, not what it falls back to.

This closes a silent failure mode rather than adding a strictness. Under the previous `cnf.<key> or <default>` reads nothing ever inspected the key SET, so an unrecognised key was not reinterpreted —
it was **inert**, and whatever it meant to declare stayed undeclared and fell through the aspect
submodule's freeform fallback into a nested aspect tree. `mkAspectSchema { classes = …; }` computed
exactly `mkAspectSchema { }`.

```nix
aspectsType {
  # Per-key semantics — one surface for class/channel/facet dispatch.
  # class  → nullOr deferredModule, default null (clean content buckets; unset reads null)
  # channel → raw passthrough (value rides verbatim; may carry its own `option`)
  # facet  → the entry's `option` (bare mkOption) or `module` (mounted via imports)
  keySemantics = {
    nixos    = { category = "class"; };
    firewall = { category = "channel"; };
    neededBy = { category = "facet"; option = lib.mkOption { type = lib.types.listOf lib.types.str; default = []; }; };
  };

  # Known module args for module/guard function detection
  # Default: { lib, config, options, pkgs, modulesPath, aspect }
  moduleArgs = { lib = true; config = true; /* ... */ };

  # Additional NixOS modules imported into every aspect entry.
  # Use for pipeline-specific options (excludes, policies, etc.).
  # ALSO the `__defsModule` seam: mkAspectModule injects
  # config.schema.aspect.__defsModule here, so schema-declared instance
  # options propagate — keep aspectModules mounted (see Schema extensions).
  aspectModules = [
    ({ config, ... }: {
      options.excludes = lib.mkOption { default = []; type = lib.types.listOf lib.types.str; };
    })
  ];

  # List of NixOS modules imported into each aspect's `meta` submodule.
  # Allows consumers to declare typed meta options (e.g., `meta.guard`,
  # `meta.priority`) alongside the freeform attrs.
  metaModules = [ ];

  # Declare each include tag with an empty attribute set.
  elementSemantics = { stitch = { }; };
}
```

**`elementSemantics`** declares the framework’s include tags. It defaults to `{ }`.
The vocabulary has no effect on the merged aspect value or its identity.
It can change how a site is classified and delivered, so a projection cache
must account for the vocabulary.

### Utilities

- **`mkIncludeElement cnf tag payload`** — constructs `{ __includeElement = true; inherit tag payload; }`. Supply a plain string declared in `cnf.elementSemantics`. For example, `stitch = aspects.mkIncludeElement cnf "stitch";` builds a reusable constructor. Invalid configurations and tags raise catchable errors. Classification leaves the payload lazy.
- **`handledElements`** — in gen-delivery’s `project` options, set `handledElements.stitch = true;` when the framework has handled the declared tag. A reached element without acknowledgment raises an error.

Only the literal Boolean `__includeElement = true` at an include position is reserved.
This changes the interpretation of older data containing that literal. A nested
aspect named `__includeElement` or a non-true value keeps its ordinary meaning.
Classification forces the value of `__includeElement`, just as it forces `__guard`. If that value throws, its error surfaces.
An explicitly marked record must contain exactly the marker, a declared `tag` and
a `payload`. A malformed record raises an error naming its source and position.
Read the classification from `includeSitesOf`.

- **`canTake`** — function arg introspection. `canTake.upTo params fn` checks if all required args of `fn` are satisfiable by `params`.
- **`mkIsModuleFn cnf`** — `canTake.upTo cnf.moduleArgs`. Returns a predicate that classifies functions as module fns or guard fns.
- **`aspectKey`**, **`aspectPath`**, **`pathKey`**, **`parsePath`**, **`isMeaningfulName`**, **`guardKey`** — identity computation from `meta`; `pathKey` is the one escaping rendering of a path and `parsePath` its inverse. `aspectKey` routes two ways: static aspects (via `meta.loc`, the declared path stamped intrinsically at merge from the option path — [A-IDENT](#aspect-identity-a-ident); `name` and `meta.aspect-chain` are its renderings and a contradicting chain refuses by name; a named element written in an `includes` list keys by its declaring site and an unnamed one by its declaration address, both stamped as its `meta.loc`) and first-order guard records (`__guard`: a placed guard keys by its declared path, `meta.loc`, stamped by placement, so two declarations one payload apart are two keys; an unplaced guard answers `guardKey`, its TERM's identity — the mint over the condition and body terms, defined once the guard is checked against its cnf; a module function in the body is a slot keyed by its position, never its payload, and there is no source-position fallback). Both are container-relative (re-rooted by `aspectsRoot`), so plain and guard keys share one namespace.

### Schema & Registry

- **`mkAspectSchema cnf`** — bridges aspect types to gen-schema kind-level infrastructure. Returns `schemaOption`, `mkAspectOption`, `mkAspectModule`, `mkNamespaceType`, plus re-exports (`aspectType`, `identity`, `canTake`, `mkIsModuleFn`). See [Schema Integration](#schema-integration).
- **`flatten aspects`** — walks the recursive aspect tree into a flat attrset keyed by `path` identity (`"parent/child"`), detecting nested aspects by shape. It receives no `cnf`, so a raw class value shaped like a node can also appear here. The key is a rendering of a parent edge, never the edge; read `graphFacts` for parenthood. See [Flat Registry](#flat-registry).
- **`projectionFacts cnf aspects`** returns the facts below without automatically inspecting `deadNested`. Reading that field still demands the lint inputs.
- **`graphFacts cnf aspects`** — the aspect graph's facts as plain data: `{ nodes; parentOf; includeSitesOf; includeDigestsOf; includesOf; foreignIncludesOf; unresolvedIncludesOf; nodeIdOf; nodeData; treeEdgesOf; deliversOf; deadNested; partial; registry; references; }`, keyed by origin-qualified node id (`nodeIdOf` by local key). `treeEdgesOf` maps each node id to the edges held below it, `{ at; kind; target; }`, and `[ ]` where there are none (total over `nodes`). An `alias` edge names the ancestor that stands there again. An `unknown` edge is a key that does not open: it is in no other relation, `target` gives the key's own error, and so does the key where it is asked for by name. In `projectionFacts` the `includeSitesOf` of an aspect with such an undeclared key gives that error too, which is how a receiver of the aspect is refused; `graphFacts` shows the sites and warns. `parentOf` is the walk position and is total by construction; `includeSitesOf` classifies every include position in order and the three include relations project from it; inline include content is published as positions, and a reference whose target is missing refuses by name. `deliversOf` says whether a node's subtree delivers (declared class content, includes, a guard leaf, or a delivering child), and `deadNested` is the nested nodes whose subtree does not; the record warns once each time it is forced while `deadNested` holds a node whose node id is not listed in `cnf.freeformKeys` (a misspelt class key warns; intended placeholder taxonomy is declared by listing its id, e.g. `"hemline/placket/eyelet"`, which silences it for that node only). See [Published facts](#published-facts).
- **`sameCopy a b`**: whether two copies of one named include value are the same, by the comparison its classes are made of; each is `{ elem; applied; digest; }`. A class is a closure over the whole tree, so a reader holding several copies of one class compares its own by this. `graphFacts`' `includeDigestsOf.<declaring node>.<toJSON position>` is a static copy's digest (null where the mint refuses it), apart from `includeSitesOf` because reading one opens the value.
- **`includeSitesOfInstance cnf aspects instances iid`**: the include sites of the vertex `iid` of the instance relation `instances` (`instancesFor`'s), by the classification `graphFacts` publishes as `includeSitesOf`, so the relation and its reader classify a body with one rule. It reads the vertex's entry itself, and a vertex with no entry has no sites. The inner parts of an instance share one edge, so the first of them is a `local` site on the declaration they are written in and each other is a `content` site with no `target` and no sites. Anonymous content is keyed under `iid`, each content site's `target` `<iid>/includes/<i>`, recursively; a named value's `target` is its class: the static class it joins, its content digest, or, for content the identity mint refuses, a class within its instance, and its site carries `info`, the sighting's record (see [Published facts](#published-facts)). Partially applied to `instances`, the classes are computed once. A non-attrset where the relation goes (the earlier `iid entry` call) is refused by name.
- **`isGuardLeaf v`** — whether an aspect value is a guard leaf (a wrapped fn or a guard record), the node shape `flatten` and `graphFacts` stop at.
- **`isWrappedElem elem`** — whether an aspect element is a module-system wrapper: `_type` exactly one of `if`, `merge`, `override`, `order`; `definition` and every other `_type` answer false. Forces the element to WHNF and forces its `_type` value, and nothing else; not a generic wrapper test. See [Published facts](#published-facts).

## Demo

The `examples/demo/` directory exercises nine gen libraries together: gen-algebra, gen-schema, gen-aspects, gen-graph, gen-scope, gen-select, gen-bind, gen-dispatch, and gen-delivery. It demonstrates entities, aspects, namespaces, policies, queries, bindings, composition, settings, and delivery-class realization in a single integrated flake, over invented node kinds: gen names no domain entities, and a framework supplies its own names.

## Testing

```bash
nix develop ./ci --command ci
```

`ci` refuses when anything under a declared read root is unknown to git — any extension or name,
`_`-prefixed included — and the remedy is `git add` or a move. The bare `nix-unit --flake ./ci#tests`
and `nix flake check ./ci` are unguarded: they read a git-filtered copy of the tree, so an untracked
cell is silently absent and the run stays green.

1180 cells on the value plane and 280 on the error plane (`nix develop ./ci --command ci` ⇒ `1180/1180 successful`, `ci --tests-error` ⇒ `280/280 successful`) — one file per suite under `ci/tests/`, which is the count's own source rather than a list restated here, since the last three restatements (`115/17`, `236/33`, then `247/34`) each went stale by the next landing. Coverage spans class content cleanliness, nested aspect identity, includes fixpoint, module vs guard function dispatch, first-order guards over gen-algebra's term algebra (`ci/tests/first-order-guards.nix`: the condition vocabulary, the declared set, identity, instance keys, the door and its totality, nested guards and the depth budget behind a cyclic body), lazy classification, parametric aspects, multi-def merging, reserved keys, nested aspects named like record markers, primitive passthrough, deep nesting, extensions, `meta` modules, `canTake` introspection, schema integration, and the flat registry.

## Theoretical Foundations

| Paper                                                                                              | Relationship | Mechanism                                                                                                                                                                                                                                                                                                                                                                               |
| -------------------------------------------------------------------------------------------------- | ------------ | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Palmer et al. (2024) "Intensional Functions"                                                       | Implements   | Flat dispatch via one type in merge §2, identity §2.2; identity keys enable consumer-side dedup                                                                                                                                                                                                                                                                                         |
| Lorenzen et al. (2025) "First-Order Laziness"                                                      | Informed by  | `deferredModule` inspectable before forcing (via Nix native laziness, not Lorenzen's mechanism) §1-2.3                                                                                                                                                                                                                                                                                  |
| Reynolds (1972) "Definitional Interpreters" · Danvy & Nielsen (2001) "Defunctionalization at Work" | Implements   | §6 "Elimination of Higher-Order Functions" for guards (`mkGuardVocab`/`pred`/`applyGuard`/`guardKey`): a guard is a condition term and a body term of gen-algebra's one first-order algebra, interpreted by its one resolver through this library's read environment, keyed by the mint over the two. A raw `{ thimble, … }:` closure is refused by name: it crosses the gen-rules door |

**Palmer et al. (2024) "Intensional Functions"** — One type dispatches by value shape in merge (§2). Guard functions are defunctionalized as callable first-order data with inspectable args (§5.1). Identity keys enable consumer-side diamond dedup (Lemma 5.12 + Theorem 1, closure consistency); gen-aspects supplies the keys, the dedup lives in the consumer.

**Lorenzen et al. (2025) "First-Order Laziness"** (informed by) — Class content as `deferredModule` is inspectable before forcing, evaluated only when the consuming NixOS evaluation imports it (§1-2.3). This property comes from Nix native laziness plus nixpkgs `deferredModule`, NOT from Lorenzen's mechanism (first-order named constructors, defunctionalized deferred operations, in-place memoization). The citation is provenance for the laziness idea, not an implementation of the paper.

**Reynolds (1972) "Definitional Interpreters" + Danvy & Nielsen (2001) "Defunctionalization at Work"** — a guard is `{ __guard; condition; body; }`, a condition term and a body term of gen-algebra's ONE first-order algebra (`lib/guard-term.nix` is this library's instance of it). The condition vocabulary (`pred.class`/`tagEq`/`eq`/`has`/`all`/`any`/`always`/`not`) is constructors emitting core terms, so there is one interpreter, the core's resolver (Reynolds' `apply`), whose read environment gen-aspects supplies. A custom condition is a Nix function that builds a term at declaration: a new interpreted atom would need a case in the one apply function, a closure held beside it, which is what defunctionalization removes. A body is a term or first-order data, lifted to its term where the guard meets its `cnf` and checked there (shape, declared names, safety); a class key's value is a declared module slot, carried opaque, and a module function at another position of the body is a slot keyed by its position. A guard's identity is the mint over (condition, body), defined once it is checked, with no source-position fallback. A guard nested in a body stays a guard: it is checked as its own clause and fires at its own firing. A guard whose WHOLE body is a guard or an `mkIf` is one guard chain instead: it checks, keys and fires as the one flat conjunction of the chain's tests, outer test first (`guard A (guard B b)` is `guard (all [ A B ]) b`), and a chain a function returns is walked where it fires, reading only the coordinates its instance takes; a whole-body `mkMerge`, `mkForce` or `mkOrder` is refused by name, and so is any of these, or an `mkIf`, listed in a fired body's `includes`. The lift spends one depth budget, so a cyclic body is refused by name (`guard-depth`), catchably, rather than aborting the evaluator. **Honest boundary:** arbitrary `{ thimble, … }: { … }` closures cannot be auto-defunctionalized in pure Nix (function equality is undecidable — the closure wall), so gen-aspects holds none: a context closure is refused by name, naming the gen-rules door, the one closure crossing (design Q8 (c′)), which lowers it to a door node.

## License

MIT — see `LICENSE`.
