# Symbol order and process lifetime

A symbol has a spelling and an identity. The interner assigns a numeric ID to each identity. Equality and hashing use this ID inside the process. The ID must never determine the order of two different spellings in an artifact.

## Ordered collections

The single implementation of `Sym::cmp` orders distinct spellings by string order. This covers direct comparisons, tuple keys, derived order, `BTreeMap`, `BTreeSet`, persistent ordered maps and sets, and sorts that use `Ord`. IDs break ties only between distinct binders with identical spelling. Removing that tie break would let one binder silently replace another in an environment. The ID field is private. No numeric accessor is part of the public API.

| Consumer                                                                 | Ordering contract                                                                                                                       |
| ------------------------------------------------------------------------ | --------------------------------------------------------------------------------------------------------------------------------------- |
| Type environments, substitutions, evidence, liveness and verifier locals | Lookup and membership preserve identity, including same-spelling skolems. Scope and traversal determine the binding.                    |
| Class cycles and instance diagnostics in `src/tc/classes.rs`             | Explicit spelling order chooses among multiple errors.                                                                                  |
| Implicit constructor arguments in `src/tc/env.rs`                        | Declaration, first distinct constructor application and omitted slot determine the quantified name. Repeated applications share a fill. |
| Checked HIR, resolved syntax and checker JSON in `src/driver/dump.rs`    | Declaration and node order come from the program and node IDs. Named effect sets render in spelling order.                              |
| Group hashes and shapes in `prism-core/src/core/{hash,shape}.rs`         | Binding positions and content digests carry identity across processes. Anonymous store members receive fresh IDs on decode.             |
| Prepared prelude and namespace layers in `src/driver/identity.rs`        | Layer entries explicitly sort by spelling.                                                                                              |
| Effect operation IDs, closure slots, typed and erased RC insertion       | Explicit name order pins numbering and instruction order even when the input iterator is unordered.                                     |

## Unordered collections and fresh identities

The prelude filters in `src/driver/{mod,diff,dump}.rs` use hash sets for membership only. The store encoder's member map in `src/store/codec.rs` looks up positions assigned by the group's slice order. None of these collections supplies an output iterator. A new unordered output path needs an explicit order at its boundary.

`Sym::fresh_named` is used to distinguish equal-spelling binders during inference and subsumption. Serialization refuses these noncanonical identities. Fresh placeholders in substitution and anonymous store decoding remain private to the computation. Never render a process counter as a public quantifier. The store round-trip test checks both fresh identity and equal content digest.

## Lifetime and regression tests

Spellings and identities accumulate until process exit. Reclaiming them while a worker still holds a symbol would invalidate that symbol. A patch server counts new identities from session start, finishes the current response and exits after one million additions. This is a restart threshold between requests, not a per-request byte limit. Clients reopen the process after EOF. Previously interned names may reduce lookup cost. They must not change a request's output.

The interner keeps the original ID of a spelling across requests. To exercise reverse allocation order even when the spellings are already interned, `symbol_order_preserves_spelling_and_binder_identity` creates fresh binders in the order `z, a, a` and checks that an ordered set returns `a, a, z`. This catches both ordering by ID and merging distinct binders.

Run `just bootstrap-history` to compare each available dump and diagnostic on the sentinel corpus after two different warm-ups in one process. The smaller `dumps_and_diagnostics_survive_prior_requests` test covers an invalid input, polymorphism and implicit map parameters without a corpus run.
