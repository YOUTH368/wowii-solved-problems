<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: canonical optimal shells in dimension at least 33

[Steinerberger §28](https://faculty.washington.edu/steinerb/openproblems.pdf#page=30) asks for the minimum variance of the Euclidean distance between two independent uniform points in a region of prescribed volume, and the shape of the minimizing regions. The [previous result](../steinerberger-28-positive-hole/) shows that every optimizer in dimensions at least five is a positive-hole shell up to translation and null sets; it does not identify a common shell.

The new exact Lean theorem `DistanceVarianceSet.prescribed_volume_dim_ge33_canonical_shell_evariance` proves that in every real Euclidean dimension **d≥33** and for every positive finite volume, **one positive-hole concentric spherical shell attains the infimum, and every optimizer agrees almost everywhere with a translate of that very shell**. In particular, there is no convex representative, even after changes on null sets. The competitors are all Borel regions of that volume, not only regions with finite second distance moment: extended variance is used.

The normalized proof rules out stationarity for thin shells and proves that every stationary shell in the remaining regime is a strict local minimum. Attainment and the separate positive-hole theorem then give the unique normalized minimizing law and shell parameter. The set statement transfers this by centering and dilation, comparing to the actual optimum shell as an admissible equal-volume set. This is a uniqueness and equality-classification result, not an explicit formula for the sharp variance or optimal radii. Dimensions 6–32 are not addressed by this theorem. See the separate [exact five-dimensional result](../steinerberger-28-dim5-exact/) for d=5.

## Exact replay

Use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory, run `lake update`, `lake exe cache get`, and `sh replay.sh`. The script reassembles the exact predecessor sources from the sibling [positive-hole release](https://github.com/YOUTH368/wowii-solved-problems/tree/e1c5c5b7ebe4a0e426d2e387aac4384ddfef48ef/steinerberger-28-positive-hole), checks all module hashes, and compiles in order using a clean directory with warnings as errors. Both primary results were independently replayed, with only `propext`, `Classical.choice`, and `Quot.sound`.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [MIT](LICENSE). The work used AI assistance and makes no claim of priority.
