<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: common shell-variance formula and reduction

For every real Euclidean inner-product space of finite dimension d≥3, the endpoint `VarianceShellSeries.actual_shell_variance_explicit_ambient` expresses the variance of the distance between two independent uniform points of a centered spherical shell as an exact, absolutely convergent series. The shell has normalized volume coordinates [u,u+1] with u>0: its actual volume is that of the unit ball. The full variance formula here does not include u=0.

If t is the inner radius divided by the outer radius, let Q=1−t^d. The shell variance is
`[2d/(d+2)·(1−t^(d+2))·Q³ − W(t)²]·Q^(−4−2/d)`.
Here W(t) is the explicit series `VarianceRadialSeries.seriesW`. Its coefficients begin at 1 and satisfy
`a_(j+1) = a_j (j−1/2)(j−(d−1)/2)/[(j+1)(j+d/2)]`.
The integration weights and normalization are defined in `MiddleShellGeometry.lean`. The angular expansion, summability, diagonal exclusion, and termwise radial integration are all proved without input coefficient or summability assumptions.

For d≥5, `VarianceShellReduction.centered_minimizer_ratio_stationary` turns any global minimizer over normalized centered density-capped probability laws into an interior stationary shell ratio, provided the chosen scalar objective agrees with actual shell variance throughout the positive shell family. The companion theorem lifts uniqueness of the scalar derivative zero to uniqueness of the centered law. **This package does not prove that stationary-zero uniqueness for a new dimension, give new ratio brackets, or classify arbitrary fixed-volume Borel optimizers in the middle dimensions.**

The [original problem](https://faculty.washington.edu/steinerb/openproblems.pdf#page=30) is §28. AI assistance was used; no priority claim is made.

## Exact replay

In a checkout of the full repository, run `lake update`, `lake exe cache get`, then `sh replay.sh` from this directory. Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` are pinned. The script checks all 14 source hashes and rebuilds every local module with warnings treated as errors, without reusing any local compiled proof object. Five source files are reconstructed from the sibling [positive-hole](https://github.com/YOUTH368/wowii-solved-problems/tree/e1c5c5b7ebe4a0e426d2e387aac4384ddfef48ef/steinerberger-28-positive-hole) and [dimension-at-least-33](https://github.com/YOUTH368/wowii-solved-problems/tree/2142420e8bdc6fbf74cec985de4e4fdd44bcc804/steinerberger-28-ge33-canonical) packages.

Independent review checked all 14 hashes, separately rebuilt the nine new modules with the five byte-matched public predecessor modules from an independent earlier replay, and checked the arithmetic and theorem scope. The final source SHA-256 is `e9155f810a0160f6c1b771437080ae8c9084cd37c2070d483f7cee9c9a88b3e7`. All 20 endpoint declarations printed there use only `propext`, `Classical.choice`, and `Quot.sound`.

[Proof prose: CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); [Lean code: MIT](LICENSE).
