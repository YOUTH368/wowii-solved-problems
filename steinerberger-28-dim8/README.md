<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: exact eight-dimensional minimum

For each positive finite volume v, a spherical shell minimizes the extended variance of the distance between two independent uniform points among all Borel regions of volume v in eight-dimensional Euclidean space. Every minimizer agrees almost everywhere with a translate of the same shell, which has positive inner radius. No optimizer has a convex representative. The minimum is exactly c₈·v¹ᐟ⁴, and the optimal ratio of inner to outer **radius** lies strictly between **0.6264** and **0.6265**. The Lean model is `WithLp 2 (EuclideanSpace ℝ (Fin 7) × ℝ)`.

Let a₀ = 1 and aⱼ₊₁ = aⱼ(2j−1)(2j−7)/[4(j+4)(j+1)]. Define
- W(t) = ∑ⱼ₌₀^∞ aⱼ·128/(8+2j)·[(1−t¹⁷)/17 − (t^(8+2j)−t¹⁷)/(9−2j)].
- Q(t) = 1−t⁸, and N(t) = (8/5)(1−t¹⁰)Q(t)³ − W(t)².
- c₈ = (π⁴/24)^(−1/4) · N(t*) · Q(t*)^(−17/4).

Here t* is the unique root on [0,0.85] of the continuous stationary expression obtained from Q(t)N′(t)/t⁷+34N(t) for positive t. The bracket is exact, not a rounding claim for c₈. The proof uses exact trigonometric coefficients, radial integration, a uniform derivative tail bound, kernel-checked interval polynomial signs, and a separate comparison for ratios at least 0.85. The Borel theorem states canonical attainment and optimizer-implies-classification, not a literal converse binder.

The [original problem](https://faculty.washington.edu/steinerb/openproblems.pdf) is §28. Bakó–Szabó and Fodor study distance distributions in prescribed shells [ALEA 23 (2026), DOI 10.30757/ALEA.v23-21](https://doi.org/10.30757/ALEA.v23-21). The assertion here optimizes across arbitrary Borel competitors. No priority claim. AI assistance was used.

Exact named endpoints: `VarianceDEight.prescribed_volume_dim_eight_canonical_shell_evariance`, `VarianceDEight.optimalRatioEight_bracket`. Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474; warnings as errors; no sorryAx. Follow the exact dependency and replay instructions. Proof prose CC BY 4.0; Lean code MIT.

## Exact replay

From this directory run `lake update`, `lake exe cache get`, and `sh replay.sh`. The script checks all 41 exact source hashes before compiling the complete closure in a clean directory. It uses sibling packages for [positive inner radius](https://github.com/YOUTH368/wowii-solved-problems/tree/e1c5c5b7ebe4a0e426d2e387aac4384ddfef48ef/steinerberger-28-positive-hole), [dimension at least 33](https://github.com/YOUTH368/wowii-solved-problems/tree/2142420e8bdc6fbf74cec985de4e4fdd44bcc804/steinerberger-28-ge33-canonical), [dimension seven](https://github.com/YOUTH368/wowii-solved-problems/tree/1ed44d639eedd107a37e017d2b0c9ed829c24c47/steinerberger-28-dim7), and [dimension six](https://github.com/YOUTH368/wowii-solved-problems/tree/ae04e8ec1eda593013169157d1972bd77fce2dad/steinerberger-28-dim6). The final theorem source has SHA-256 `2fed18b4c074ee900e12b8de5db0c4c5af5a7967fde0f9b1f594b7befd27411f`.

An independent reviewer checked the original optimization scope, independently recomputed the exact coefficient and sign certificates, verified all source bytes, and rebuilt all 17 new modules using only independently verified predecessors. The final endpoints use only `propext`, `Classical.choice`, and `Quot.sound`.

[Proof prose: CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); [Lean code: MIT](LICENSE).
