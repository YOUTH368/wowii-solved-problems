<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: exact eleven-dimensional minimum

For each positive finite volume \(v\), a spherical shell minimizes the extended variance of the distance between two independent uniform points among all Borel regions of volume \(v\) in eleven-dimensional Euclidean space. Every minimizer agrees almost everywhere with a translate of the same shell, which has positive inner radius. No optimizer has a convex representative. The minimum is exactly \(c_{11}v^{2/11}\), and the optimal inner-to-outer radius ratio lies strictly between **0.74308223** and **0.74308224**. The Lean space is the concrete Euclidean product `WithLp 2 (EuclideanSpace ℝ (Fin 10) × ℝ)`.

Let
```text
W(t) = 123904/96577 − (11/6)t^11 − (11/13)t^13 + (11/78)t^15
       − (22/663)t^17 + (55/8398)t^19 − (11/12597)t^21 + (19063/14858)t^23.
Q(t) = 1 − t^11.
N(t) = (22/13)(1 − t^13)Q(t)^3 − W(t)^2.
c₁₁ = (64π⁵/10395)^(−2/11) N(t*) Q(t*)^(−46/11).
```
Here \(t_*\) is the unique stationary ratio in \((0,1)\). The proof derives the angular polynomial from the sphere height density and obtains \(W\) by radial integration. A Möbius transform of the degree-40 derivative factor has 32 strictly negative coefficients followed by nine strictly positive coefficients; an appropriate power division proves it has at most one positive zero. The bracket is exact. The theorem includes competitors with infinite pair-distance second moment and states canonical attainment and optimizer-implies-classification, not a literal converse binder.

The [original problem](https://faculty.washington.edu/steinerb/openproblems.pdf#page=30) is §28. [Bakó–Szabó and Fodor (2026)](https://doi.org/10.30757/ALEA.v23-21) study distance distributions in prescribed shells; this work instead optimizes across arbitrary regions of fixed volume. AI assistance was used. No priority claim.

Final theorem: `VarianceDEleven.prescribed_volume_dim_eleven_canonical_shell_evariance`; ratio bracket: `VarianceDEleven.optimalRatioEleven_bracket`. Lean 4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Proof text CC BY 4.0; Lean code MIT.

## Exact replay

Run `lake update`, `lake exe cache get`, and `sh replay.sh` in this directory. The script checks all 15 source hashes and builds the closure with warnings as errors, including the exact sibling dependencies used by the [dimension-seven package](https://github.com/YOUTH368/wowii-solved-problems/tree/1ed44d639eedd107a37e017d2b0c9ed829c24c47/steinerberger-28-dim7). The five new files were independently rebuilt from source using only exact, independently verified prerequisites. The angular and radial formulas, polynomial coefficients and root signs were independently checked; all final endpoints depend only on `propext`, `Classical.choice` and `Quot.sound`. Final source SHA-256: `60ba9a6a4093e6d90fa88e53bf00908f52fd6c7b2d384be187db1c907fb87b0f`.

[Proof prose: CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); [Lean source: MIT](LICENSE).
