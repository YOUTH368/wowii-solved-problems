<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: exact nine-dimensional minimum

For each positive finite volume v, a spherical shell with positive inner radius minimizes the extended variance of the distance between two independent uniform points among Borel regions of volume v in nine dimensions. Every minimizer is almost everywhere a translate of the same shell and has no convex representative. The minimum is exactly c₉·v^(2/9), and the ratio of inner to outer **radius** lies strictly between **0.67609820** and **0.67609821**. The Lean model is `WithLp 2 (EuclideanSpace ℝ (Fin 8) × ℝ)`.

Let W(t) = 290304/230945 − 9t⁹/5 − 9t¹¹/11 + 18t¹³/143 − 18t¹⁵/715 + 9t¹⁷/2431 + 17073t¹⁹/13585, Q(t) = 1−t⁹, and N(t) = (18/11)(1−t¹¹)Q(t)³ − W(t)². For t* the unique stationary root in (0,1), the exact constant is c₉ = (32π⁴/945)^(−2/9) · N(t*) · Q(t*)^(−38/9). Formal arithmetic checks the bracket, not a rounded value for c₉.

The original [problem list](https://faculty.washington.edu/steinerb/openproblems.pdf) is §28. For related distribution formulas, see Bakó–Szabó and Fodor [ALEA 23 (2026), DOI 10.30757/ALEA.v23-21](https://doi.org/10.30757/ALEA.v23-21); the assertion here optimizes over arbitrary Borel competitors, rather than taking the shell as prescribed. No priority claim. AI assistance was used.

The Borel theorem `VarianceDNine.prescribed_volume_dim_nine_canonical_shell_evariance` asserts canonical attainment and optimizer-implies-classification, not a literal biconditional binder. Ratio bracket `VarianceDNine.optimalRatioNine_bracket`. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, warnings as errors; only standard axioms. See the exact dependency/replay files. Proof prose CC BY 4.0; Lean code MIT.

## Exact replay

From this directory run `lake update`, `lake exe cache get`, and `sh replay.sh`. The script checks and rebuilds all 15 pinned modules, using the same exact siblings as the [dimension-seven package](https://github.com/YOUTH368/wowii-solved-problems/tree/1ed44d639eedd107a37e017d2b0c9ed829c24c47/steinerberger-28-dim7), together with [positive inner radius](https://github.com/YOUTH368/wowii-solved-problems/tree/e1c5c5b7ebe4a0e426d2e387aac4384ddfef48ef/steinerberger-28-positive-hole) and [the high-dimensional package](https://github.com/YOUTH368/wowii-solved-problems/tree/2142420e8bdc6fbf74cec985de4e4fdd44bcc804/steinerberger-28-ge33-canonical). It does not require the dimension-six or dimension-eight files.

An independent reviewer checked the source scope, recomputed the exact coefficients and Möbius sign change, and rebuilt all five new modules over exact independently verified predecessors. Final source SHA-256 `ead02167685d3788ebf2380735523774f142b4129d942e092bbd734f95ed21e7`, with only the standard axioms. [Proof prose: CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); [Lean code: MIT](LICENSE).
