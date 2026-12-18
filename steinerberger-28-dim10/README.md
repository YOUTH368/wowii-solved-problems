<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: exact ten-dimensional minimum

For each positive finite volume v, a spherical shell minimizes the extended variance of the distance between two independent uniform points among all Borel regions of volume v in ten-dimensional Euclidean space. The sharp value is **c₁₀ · v^(1/5)**. Every minimizer agrees almost everywhere with a translate of the same shell. Its inner radius is positive, and no optimizer has a convex representative. The optimal ratio of inner to outer **radius** lies strictly between **0.71361551** and **0.71361552**. The Lean space is `WithLp 2 (EuclideanSpace ℝ (Fin 9) × ℝ)`.

Let a₀ = 1 and aⱼ₊₁ = aⱼ(2j−1)(2j−9)/[4(j+5)(j+1)]. Define
- W(t) = ∑ⱼ₌₀^∞ aⱼ·200/(10+2j)·[(1−t²¹)/21 − (t^(10+2j)−t²¹)/(11−2j)].
- Q(t) = 1−t¹⁰, and N(t) = (5/3)(1−t¹²)Q(t)³ − W(t)².
- c₁₀ = (π⁵/120)^(−1/5) · N(t*) · Q(t*)^(−21/5).

Here t* is the unique root on [0,43/50] of the continuous stationary expression that equals Q(t)N′(t)/t⁹+42N(t) for positive t. Ratios at least 43/50 are excluded as global optimizers by a separate geometric comparison with the ball, not by a claim about all stationary roots there. The ratio bracket is exact, not a numerical estimate for c₁₀. The Borel theorem states attainment and optimizer-implies-classification; it is not phrased as a literal biconditional. The extended objective assigns infinity to regions without a finite second moment of the pair distance.

Exact Lean endpoints: `VarianceDTen.prescribed_volume_dim_ten_canonical_shell_evariance`, `VarianceDTen.optimalRatioTen_bracket`. The final theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. Its source SHA-256 is `550284f19f3491cb33c3b033a80235e31a4dcb8ee4791e165f38e5f43193666c`.

The [original problem](https://faculty.washington.edu/steinerb/openproblems.pdf) is §28. Bakó–Szabó and Fodor study distance distributions in prescribed shells [ALEA 23 (2026), DOI 10.30757/ALEA.v23-21](https://doi.org/10.30757/ALEA.v23-21); the result here optimizes across arbitrary fixed-volume Borel regions. No priority claim. AI assistance was used.

Independent review checked the source against §28 and replayed all 17 new modules with strict Lean, using only independently replayed proof objects for the 27 unchanged dependencies. All 44 source hashes were checked.

## Exact replay

Use a checkout of the full repository. From this directory run `lake update`, `lake exe cache get`, and `sh replay.sh`. This checks the 44 exact source hashes before compiling the closure in a fresh temporary directory, with Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and warnings treated as errors. The replay does not reuse precompiled local proof objects. The exact predecessor file map and concatenation order appear in `replay.sh`. The checked-in `CLOSURE_SHA256SUMS` is also the build order. The predecessors are the sibling [positive-hole](https://github.com/YOUTH368/wowii-solved-problems/tree/e1c5c5b7ebe4a0e426d2e387aac4384ddfef48ef/steinerberger-28-positive-hole), [dimension at least 33](https://github.com/YOUTH368/wowii-solved-problems/tree/2142420e8bdc6fbf74cec985de4e4fdd44bcc804/steinerberger-28-ge33-canonical), [dimension six](https://github.com/YOUTH368/wowii-solved-problems/tree/ae04e8ec1eda593013169157d1972bd77fce2dad/steinerberger-28-dim6), [dimension seven](https://github.com/YOUTH368/wowii-solved-problems/tree/1ed44d639eedd107a37e017d2b0c9ed829c24c47/steinerberger-28-dim7), and [dimension eight](https://github.com/YOUTH368/wowii-solved-problems/tree/f314b054a65c1660b18cfc0e35d60e7386c31ab3/steinerberger-28-dim8) releases.

[Proof prose: CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); [Lean code: MIT](LICENSE).
