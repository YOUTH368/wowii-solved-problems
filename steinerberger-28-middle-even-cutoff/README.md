<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: even-dimensional high-ratio cutoff

For every even dimension **10 to 32**, a centered spherical shell whose inner-to-outer **radius** ratio is at least the cutoff below has strictly greater pair-distance variance than the ball of the same volume. The Lean theorem compares the actual uniform probability laws of the shell and ball in an arbitrary finite-dimensional real inner-product space. It uses the unit-ball volume normalization, with shell radial-volume coordinates `[u,u+1]`.

| Dimension | Cutoff |
| ---: | ---: |
| 10 | 0.860 |
| 12 | 0.895 |
| 14 | 0.915 |
| 16 | 0.930 |
| 18 | 0.940 |
| 20 | 0.950 |
| 22 | 0.960 |
| 24 | 0.965 |
| 26 | 0.970 |
| 28 | 0.975 |
| 30 | 0.975 |
| 32 | 0.980 |

All thresholds above are exact rationals. The proof evaluates the unit-sphere mean by normalizing scaled Beta integrals and the unit-ball mean via its Gamma formula. A sphere bound at fixed second moment and monotonicity of the shell's second moment reduce the claim to 12 exact rational comparisons, using certified bounds on π.

Main endpoint: `VarianceMiddleEvenCut.even_middle_actual_shell_above_ball`. **This is only the high-ratio comparison.** It does not identify a stationary point below the cutoff, establish uniqueness there, or classify fixed-volume Borel optimizers in the middle dimensions.

The [original problem](https://faculty.washington.edu/steinerb/openproblems.pdf#page=30) is §28. AI assistance was used; no priority claim is made.

## Exact replay

In a checkout of the full repository, from this directory run `lake update`, `lake exe cache get`, and `sh replay.sh`. Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` are pinned. The script checks the full 17-source closure and rebuilds it with warnings treated as errors, without reusing local compiled proof objects.

The first 14 sources are the [common shell-geometry closure](https://github.com/YOUTH368/wowii-solved-problems/tree/845ea48fd47eae8fcbf6ba34eddaa784dad58f23/steinerberger-28-shell-geometry), including the five source files reconstructed from its sibling packages. The next two files are from the [dimension-six package](https://github.com/YOUTH368/wowii-solved-problems/tree/ae04e8ec1eda593013169157d1972bd77fce2dad/steinerberger-28-dim6). The final source, `MiddleEvenHighCutoff.lean`, has SHA-256 `89f513a544cc5e200048f8052f474b68a78675de68dc37fbcd3557faa9c922af`. Independent review checked the comparisons and replayed that exact module with previously independently checked predecessor sources. Its ten printed endpoints depend only on `propext`, `Classical.choice`, and `Quot.sound`.

[Proof prose: CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); [Lean code: MIT](LICENSE).
