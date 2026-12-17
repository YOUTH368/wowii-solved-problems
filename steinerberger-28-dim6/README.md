<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: the sharp six-dimensional result

For each positive finite volume v, a spherical shell of that volume minimizes the extended variance of the distance between two independent uniform points over all Borel competitors in six-dimensional Euclidean space. The shell has positive inner radius. Every minimizer agrees almost everywhere with a translate of the same shell, and no minimizer has a convex representative. The minimum is exactly c₆·v¹ᐟ³. The optimal inner-to-outer **radius** ratio t* is the unique stationarity root on [0,3/4] and lies strictly between **0.44872** and **0.44874**. The result uses the concrete Euclidean model `WithLp 2 (EuclideanSpace ℝ (Fin 5) × ℝ)`.

The exact constant can be written using these convergent series:
- a₀ = 1, and aⱼ₊₁ = aⱼ(2j−1)(2j−5)/((12+4j)(j+1)).
- W(t) = ∑ⱼ₌₀^∞ aⱼ·72/(6+2j)·[(1−t¹³)/13 − (t^(6+2j)−t¹³)/(7−2j)].
- N(t) = (3/2)(1−t⁸)(1−t⁶)³ − W(t)².
- c₆ = (π³/6)^(−1/3) · N(t*) · (1−(t*)⁶)^(−13/3).

For 0 < t < 3/4, the stationarity function is (1−t⁶)N′(t)/t⁵ + 26N(t); the Lean expression extends continuously to t=0. Lean checks the interval, not a rounded value of c₆.

The [original problem](https://faculty.washington.edu/steinerb/openproblems.pdf) is §28. Bakó–Szabó and Fodor study distance distributions in prescribed shells [ALEA 23 (2026), DOI 10.30757/ALEA.v23-21](https://doi.org/10.30757/ALEA.v23-21); here the assertion is an optimization and classification among arbitrary Borel competitors. No priority claim.

Final theorem `VarianceDSix.prescribed_volume_dim_six_canonical_shell_evariance`; exact root bracket `VarianceDSix.optimalRatioSix_bracket`. The final theorem asserts canonical attainment and optimizer-implies-classification, not a literal converse binder. Files use Lean 4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, warnings as errors, and only standard axioms. Independent source and proof review confirmed the original optimization scope and verified the rational coefficient and sign calculations. A non-author rebuilt all 29 exact sources with warnings as errors, independently of the author outputs. AI assistance was used. Proof prose is CC BY 4.0, Lean source MIT.

## Exact replay

From this directory run `lake update`, `lake exe cache get`, and `sh replay.sh`. The script rebuilds all 29 sources in a clean directory after checking the full hash manifest. Use the sibling packages [positive-hole](https://github.com/YOUTH368/wowii-solved-problems/tree/e1c5c5b7ebe4a0e426d2e387aac4384ddfef48ef/steinerberger-28-positive-hole), [dimensions at least 33](https://github.com/YOUTH368/wowii-solved-problems/tree/2142420e8bdc6fbf74cec985de4e4fdd44bcc804/steinerberger-28-ge33-canonical), and [dimension seven](https://github.com/YOUTH368/wowii-solved-problems/tree/1ed44d639eedd107a37e017d2b0c9ed829c24c47/steinerberger-28-dim7); exact source hashes in the manifest take precedence. Final file SHA-256: `db0dbe0c7a1b9887954699821bbca6e554261a6e7112adc46a2c662796c3de4a`. [Proof prose: CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); [Lean code: MIT](LICENSE).
