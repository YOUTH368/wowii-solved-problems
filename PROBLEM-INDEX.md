<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Lean mathematics results by problem

This catalogue distinguishes independent repositories from verified artifacts still in the staging repository. The links below point to the current location of each result; no historical priority is implied. Lean versions, source hashes, and replay instructions are documented in the linked proof packages.

## Independent repositories

| Problem | Scope |
| --- | --- |
| [WOWII #354](https://github.com/YOUTH368/wowii-354/tree/742268c9dce395fc02b83019616db3813be2f76c) | Lean-verified 57-vertex tree counterexample to the current open-neighborhood statement. Submitted for catalogue review; not a claim of acceptance or minimality. |
| [WOWII #393b and #393c](https://github.com/YOUTH368/wowii-393b-and-393c) | Related two-domination statements, retained together as an existing repository. Independent re-proofs; see [prior formalization](https://github.com/google-deepmind/formal-conjectures/pull/7380). |
| [WOWII #178](https://github.com/YOUTH368/WOWII-178) | Formal verification of a result already on record, not a first solution. |

| [Steinerberger §28: variance of pairwise Euclidean distance](https://github.com/YOUTH368/steinerberger-28-distance-variance) | Fixed-volume sharp values and optimal shapes in all dimensions; separate Lean packages provide dimension-specific certificates. Additional convex and local results are labeled separately. [Original staging snapshot](https://github.com/YOUTH368/wowii-solved-problems/blob/1f1ab2b17ddf10470c9c956d0d390df5f19c48ee/STEINERBERGER-28.md). |

## Verified research artifacts awaiting dedicated repositories

| Problem | Scope and reproducible source |
| --- | --- |
| [Steinerberger §61: harmonic sine sums](https://github.com/YOUTH368/wowii-solved-problems/commit/6a789f793dd5f14db1fa5651a552e11959c2ce11) | Exact leading integrated-error coefficient expressed by a zeta series at positive integer arguments, not a complete resolution of every related question. |
| [REGS Circular Nim: integer scaling](regs-circular-nim-scaling/) | Counterexamples for at least six heaps: factors 2 and 4 and positive integer factors that are not powers of 2. Higher powers of 2 and the full losing-position classification are not covered. [Earlier snapshot](https://github.com/YOUTH368/wowii-solved-problems/tree/132387bec463f5848cefbaa69256bb96f2ed3ea0/regs-circular-nim-scaling). |

[WOWII #384b](https://github.com/YOUTH368/wowii-solved-problems/tree/104015bc18d8bfc4f8239d79fd802024855af57b/wowii-384b-maxcut-swaps) remains open in this catalogue: the linked maximum-cut lemmas are partial results, not a resolution. [Additional result packages](README.md) remain available in staging.

## Release convention

One repository per mathematical problem, with related versions and extensions kept together. Record the original statement, exact theorem scope, prior work, proof source and immutable revision, Lean and Mathlib versions, reproducible checking commands, and independent review scope. Preserve existing citations when adding a dedicated repository. Proof prose is CC BY 4.0 and Lean code MIT where indicated by the individual package licenses. AI assistance is disclosed in the result packages.
