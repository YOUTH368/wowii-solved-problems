<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Lean mathematics results by problem

This catalogue distinguishes independent repositories from artifacts still in the staging repository. The links below point to the current location of each result; no historical priority is implied. Lean versions, source hashes, and replay instructions are documented in the linked proof packages.

## Independent repositories

| Problem | Scope |
| --- | --- |
| [WOWII #354](https://github.com/YOUTH368/wowii-354/tree/742268c9dce395fc02b83019616db3813be2f76c) | Lean-verified 57-vertex tree counterexample to the current open-neighborhood statement. Submitted for catalogue review; not a claim of acceptance or minimality. |
| [WOWII #393b and #393c](https://github.com/YOUTH368/wowii-393b-and-393c) | Related two-domination statements, retained together as an existing repository. Independent re-proofs; see [prior formalization](https://github.com/google-deepmind/formal-conjectures/pull/7380). |
| [WOWII #178](https://github.com/YOUTH368/WOWII-178) | Formal verification of a result already on record, not a first solution. |
| [Steinerberger §28: variance of pairwise Euclidean distance](https://github.com/YOUTH368/steinerberger-28-distance-variance) | Fixed-volume sharp values and optimal shapes in all dimensions; separate Lean packages provide dimension-specific certificates. Additional convex and local results are labeled separately. [Original staging snapshot](https://github.com/YOUTH368/wowii-solved-problems/blob/1f1ab2b17ddf10470c9c956d0d390df5f19c48ee/STEINERBERGER-28.md). |
| [Steinerberger §61: harmonic sine sums](https://github.com/YOUTH368/steinerberger-61-sine-sums) | Weak limit of the scaled absolute error with rational atoms and an exact leading integrated-error coefficient. Not a compact-manifold generalization. [Staging coefficient snapshot](https://github.com/YOUTH368/wowii-solved-problems/commit/6a789f793dd5f14db1fa5651a552e11959c2ce11). |
| [REGS Circular Nim: integer scaling](https://github.com/YOUTH368/regs-circular-nim) | For at least six heaps, factors 2 and 4 and non-powers of 2 fail to preserve all losing positions. For higher powers of 2, the documented transfer remains conditional in Lean. [Fourfold staging snapshot](https://github.com/YOUTH368/wowii-solved-problems/tree/4e8f9f3e9db01e3ae6bc91afeba89c32b26b2666/regs-circular-nim-scaling) · [Earlier snapshot](https://github.com/YOUTH368/wowii-solved-problems/tree/132387bec463f5848cefbaa69256bb96f2ed3ea0/regs-circular-nim-scaling). |
| [REGS caterpillar twins](https://github.com/YOUTH368/regs-caterpillar-twins) | Matching order of growth for twins in caterpillars, with further asymptotic bounds; no exact limiting constant claimed. |
| [REGS hypergraph switches](https://github.com/YOUTH368/regs-hypergraph-switches) | Degree-preserving switch obstructions for simple uniform hypergraphs (Q1), with a weighted-cube construction. Does not address the separate codegree question. |
| [REGS cycle-game ladder](https://github.com/YOUTH368/regs-c4-ladder) | Partial analysis for the C4 ladder; not a general even-width winner classification. |
| [WOWII #180](https://github.com/YOUTH368/wowii-180) | Restricted-diameter work; a [separate public counterexample](https://github.com/google-deepmind/formal-conjectures/issues/10504) refutes the general conjecture. |
| [WOWII #232](https://github.com/YOUTH368/wowii-232) | Lean proof of the tree bound; see the package for the scope of refinements. |
| [WOWII #247](https://github.com/YOUTH368/wowii-247) | Formal counterexamples and an unbounded-gap family; not a claim to the first refutation. |
| [WOWII #325](https://github.com/YOUTH368/wowii-325) | Lean proof for the closed-neighborhood reading and a counterexample for the open-neighborhood reading. |
| [WOWII #436c](https://github.com/YOUTH368/wowii-436c) | Lean proof of the bound involving Havel–Hakimi's first zero and the Welsh–Powell invariant. |

## Partial research in staging

[Horák–Rosa extended Petersen graphs: prescribed prime-order families](extended-petersen-odd-prime/README.md): actual chromatic index 2k+1 and one-factorization for the explicit odd k≥3 and even k≥2 admissible independent/dependent-swap families with prime n=4k+1. 47 Lean modules, 266 independently replayed declaration checks, including the exact literal connection-set cardinal and numerical excess over the old balanced-family bound for h≥1000; the original 31-module odd-family prefix additionally passed a full fresh source build. Separate odd-orbit separation and actual conditional Hamilton assembly are verified without primality; unconditional composite-order decomposition existence and arbitrary S are outside the theorem. No claim of historical priority. Pending dedicated repository.

[Caro–Tuza block-structure extension](caro-tuza-parity-orderings/block-structure/README.md): exact Hall-deficiency minimum and literal graph-order one-sum gluing, twelve modules/63 independently replayed checks; the first ten passed a full clean source replay matching all 10 author and neutral artifacts. Exact clique costs, common-separator gluing/signature joins and cyclic order realization are verified; the full block algorithm and linear/parameterized running-time conclusions remain paper-level. Not unrestricted graph ordering.

[Caro–Tuza neighborhood-diversity extension](caro-tuza-parity-orderings/neighborhood-diversity/README.md): fixed-parameter recognition and exact defect minimization for both order types; 11 Lean modules, 67 independent checks for the graph-to-integer-formulation equivalence; running time is a paper-level consequence of the cited standard Parikh theorem. Same problem, not a general solution.

[Caro–Tuza parity vertex orderings](caro-tuza-parity-orderings/README.md): exact A/B existence and minimum-violation formulas for all finite complete multipartite graphs; seven independently replayed Lean modules, 38 checked declarations. This is a verified special case, not a solution for arbitrary graphs. Initial staging snapshot pending dedicated repository.

[WOWII #384b](https://github.com/YOUTH368/wowii-solved-problems/tree/104015bc18d8bfc4f8239d79fd802024855af57b/wowii-384b-maxcut-swaps): our linked maximum-cut lemmas are independent partial results, not a resolution. An external complete Lean proof is available at [shuo44345-hub/wowii-384b-proof, pinned commit 26bed061](https://github.com/shuo44345-hub/wowii-384b-proof/tree/26bed06175449a587d8eba338254d859a3f31b8c); the [Formal Conjectures status PR #10928](https://github.com/google-deepmind/formal-conjectures/pull/10928) remains open pending proof registration (checked 22 December 2026). We have paused duplicate work. [Additional result packages](README.md) remain available in staging.

## Release convention

One repository per mathematical problem, with related versions and extensions kept together. Record the original statement, exact theorem scope, prior work, proof source and immutable revision, Lean and Mathlib versions, reproducible checking commands, and independent review scope. Preserve existing citations when adding a dedicated repository. Proof prose is CC BY 4.0 and Lean code MIT where indicated by the individual package licenses. AI assistance is disclosed in the result packages.
