<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: exact fixed-volume minima in even dimensions 10–32

For every even dimension d = 10, 12, …, 32 and every positive finite volume v, a spherical shell with a nonzero inner radius minimizes the extended variance of the Euclidean distance between two independent uniform points. Among all Borel regions of volume v, every optimizer agrees almost everywhere with a translate of the same shell. No optimizer has a convex representative. The theorem states attainment and optimizer-implies-classification, not a literal biconditional. The objective assigns infinity when the pair-distance second moment is not integrable.

The sharp minimum is exactly c_d · v^(2/d). If ω_d is the volume of the unit ball, c_d is ω_d^(-2/d) times the actual normalized shell-variance expression evaluated at t*, its minimizing inner-to-outer radius ratio. The expression is a convergent radial series determined by the angular recurrence, not by a truncated polynomial. The Lean proof computes exact bounds on the stationarity and derivative errors of the 25-term truncation, applies the published rational certificates below a cutoff, and uses a separate strict geometric comparison to rule out every ratio at or above the cutoff.

| d | lower ratio endpoint | upper ratio endpoint |
|---:|---:|---:|
| 10 | 700/1000 | 728/1000 |
| 12 | 753/1000 | 781/1000 |
| 14 | 789/1000 | 818/1000 |
| 16 | 815/1000 | 844/1000 |
| 18 | 835/1000 | 864/1000 |
| 20 | 851/1000 | 880/1000 |
| 22 | 864/1000 | 893/1000 |
| 24 | 874/1000 | 903/1000 |
| 26 | 883/1000 | 912/1000 |
| 28 | 891/1000 | 920/1000 |
| 30 | 897/1000 | 926/1000 |
| 32 | 903/1000 | 932/1000 |

The exact Lean endpoint is `VarianceShellSeries.prescribed_volume_middle_even_canonical_shell_evariance`. It applies to any finite-dimensional real inner-product space with d even and 10 ≤ d ≤ 32. Final source SHA-256: `85a7f935d9558728b23917643e63a6c406e85fdfc95f629cc5824e1a97592c57`. The endpoint only uses `propext`, `Classical.choice`, and `Quot.sound`.

The [original problem](https://faculty.washington.edu/steinerb/openproblems.pdf) is §28. Bakó–Szabó and Fodor study distance distributions in prescribed shells [ALEA 23 (2026), DOI 10.30757/ALEA.v23-21](https://doi.org/10.30757/ALEA.v23-21); this result optimizes across arbitrary fixed-volume Borel regions. No priority claim. AI assistance was used.

## Exact replay

Use a checkout of the complete repository. From this directory run:

```sh
lake update
lake exe cache get
sh replay.sh
```

The script reconstructs and hashes all 32 input sources from the listed sibling releases and the six Lean files here. It then compiles the closure in a fresh directory with Lean 4.33.1, pinned Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and warnings treated as errors. It does not reuse precompiled local proof objects. See the sibling [common geometry](../steinerberger-28-shell-geometry/), [even scalar certificates](../steinerberger-28-middle-even-scalar/), and [odd fixed-volume theorem](../steinerberger-28-middle-odd/) for the reused components.

[Proof prose: CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); [Lean code: MIT](LICENSE).

Independent review checked scope and all 32 source hashes, reproduced the exact coefficient and tail bounds, and freshly recompiled the five unchecked modules in strict mode using only independently compiled dependencies. The exact high-ratio cutoff was also independently replayed in its standalone package.
