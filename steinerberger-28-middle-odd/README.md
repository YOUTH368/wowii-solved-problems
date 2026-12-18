<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: exact fixed-volume minima in odd dimensions 13–31

For every odd dimension d = 13, 15, …, 31 and every positive finite volume v, the extended variance of the Euclidean distance between two independently uniform points is minimized by a spherical shell with a nonzero inner radius. Among all Borel regions of that volume, every optimizer agrees almost everywhere with a translate of that same shell, and no optimizer has a convex representative. The theorem states attainment and optimizer-implies-classification; it is not phrased as a literal biconditional. The objective assigns infinity when the pair-distance second moment is not integrable.

The minimum is exactly c_d · v^(2/d). If ω_d is the volume of the unit ball, c_d = ω_d^(-2/d) times the explicit normalized ratio objective evaluated at its unique stationary ratio t*. This objective uses the finite exact polynomial `wExact` defined in the [odd scalar certificate](https://github.com/YOUTH368/wowii-solved-problems/tree/f8ae7c2601c5aa49c306133a8600e9200fc3e434/steinerberger-28-middle-odd-scalar). The endpoint in this release identifies it with the true geometric outcome, not just an abstract polynomial. Each t* is an inner-to-outer **radius** ratio; its certified bracket is strict.

| d | lower endpoint | upper endpoint |
|---:|---:|---:|
| 13 | 0.78659715 | 0.78659716 |
| 15 | 0.81731501 | 0.81731502 |
| 17 | 0.84021818 | 0.84021819 |
| 19 | 0.85797683 | 0.85797684 |
| 21 | 0.87216046 | 0.87216047 |
| 23 | 0.88375542 | 0.88375543 |
| 25 | 0.89341412 | 0.89341413 |
| 27 | 0.90158587 | 0.90158588 |
| 29 | 0.90859051 | 0.90859052 |
| 31 | 0.91466202 | 0.91466203 |

The theorem is `VarianceShellSeries.prescribed_volume_middle_odd_canonical_shell_evariance`. Its sole dimension parameter is d = 2k+1 with 6 ≤ k ≤ 15, and the ambient space is any finite-dimensional real inner-product space of that dimension. The source SHA-256 is `2c2ab33e0d94c3a1014b1b0f6637ef9eba3d95a87f01c6d82ad9d4f522115166`.

The [original problem](https://faculty.washington.edu/steinerb/openproblems.pdf) is §28. Bakó–Szabó and Fodor study distance distributions in prescribed shells [ALEA 23 (2026), DOI 10.30757/ALEA.v23-21](https://doi.org/10.30757/ALEA.v23-21); in contrast the optimization here ranges over arbitrary fixed-volume Borel regions. No priority claim. AI assistance was used.

## Reproducing the proof

From this directory in a checkout of the full repository, run:

```sh
lake update
lake exe cache get
sh replay.sh
```

Replay checks all 22 source hashes before compiling them in the listed order in a fresh directory, with Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Warnings are errors. The proof's only axioms are `propext`, `Classical.choice`, and `Quot.sound`. Replay uses source files from the sibling [common shell geometry](../steinerberger-28-shell-geometry/) and [scalar certificates](../steinerberger-28-middle-odd-scalar/); no precompiled local proof objects are reused.

An independent reviewer checked the geometric identification, fixed-volume scope, and all 22 source hashes, and strictly rebuilt the final theorem over 21 independently compiled dependencies. All ten printed endpoints use only the standard axioms above.

[Proof prose: CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); [Lean code: MIT](LICENSE).
