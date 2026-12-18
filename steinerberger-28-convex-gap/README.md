<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: a strict variance gap for convex regions

Let `d` be an integer at least 5 and fix volume `v > 0`. For each measurable region of volume `v`, take two independent uniform points and consider the variance of their Euclidean distance. A positive-hole spherical shell attains the unrestricted minimum `m`. There is a single `δ > 0`, depending on the dimension and volume but not on the convex competitor, such that every measurable convex region of volume `v` has variance at least `m + δ`.

This is stronger than nonattainment among convex regions: their variances cannot even approach the unrestricted minimum. The exact convex infimum and a numerical value of `δ` are not asserted. The prescribed-volume Lean endpoint uses Mathlib's extended variance directly and includes competitors with infinite squared-distance moment, whose variance is infinity. A second endpoint gives the finite-moment real-variance core. This package does not assert whole-sequence Wasserstein stability.

## Proof

If there were no gap, take a minimizing sequence of convex regions and center their uniform laws. The existing mean-distance coercivity bound controls the second moments. Weak extraction retains the density cap, and a joint lower-semicontinuity argument identifies the weak limit, after translating it, as an optimizer. The positive-hole theorem forces this optimizer to be uniform on a spherical shell. Weak convergence to the open-shell representative gives convergence in normalized symmetric-difference volume. This is impossible for convex sets: take two equal open balls inside opposite parts of the shell and their midpoint ball inside the hole. Convexity forces a measurable discrepancy in at least one of these three pairwise disjoint balls, giving a fixed positive volume lower bound.

## Replaying the proof

Use a checkout containing the pinned donor commit `f38815bd10adf2fbd94ca605d636e46217411673`. From this folder, run `lake update`, `lake exe cache get`, then `sh replay.sh`. The script checks the exact source bytes and checks the assembled Lean file with warnings treated as errors. The new source is a suffix, not an independently importable file; the script supplies its checked declaration context.

Main declaration: `Steinerberger28Stability.prescribed_volume_extended_convex_gap_dim_ge_five`. It takes the physical volume directly, defines the distance on a pair of independent uniform samples using the product measure, and gives a finite attained optimum and the uniform convex-class bound. The real-variance core is `Steinerberger28Stability.attained_minimum_and_convex_gap_dim_ge_five`. The formulation is for arbitrary finite-dimensional real inner-product spaces of dimension at least 5. The exact Lean source was checked by the author and an independent reviewer using Lean 4.33.1 and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The main declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.

[Original problem, §28](https://faculty.washington.edu/steinerb/openproblems.pdf) · [All-dimensional sharp classification](../STEINERBERGER-28.md). AI assistance was used. No priority claim.

Lean code: [MIT](LICENSE). Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
