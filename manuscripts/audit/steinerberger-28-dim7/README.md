<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: the exact seven-dimensional minimum

[Steinerberger §28](https://faculty.washington.edu/steinerb/openproblems.pdf#page=30) asks what minimizes the variance of the Euclidean distance between two independent uniform points in a region of prescribed volume. `VarianceDSeven.prescribed_volume_dim_seven_canonical_shell_evariance` treats arbitrary positive finite volume v in an explicit real Euclidean seven-space, the ℓ² product of six-space and the real line. The minimum extended distance variance is **c₇·v^(2/7)**. It is attained by a positive-hole shell; every optimizer agrees, up to translation and a null set, with this same shell. None admits a convex representative modulo null sets. Borel competitors with infinite second distance moment are included. The Lean statement gives attainment and the optimizer-to-common-shell classification, not an additional abstract isometry transfer theorem.

The optimal ratio `optimalRatioSeven` of inner radius to outer radius is the unique root in (0,1) of the explicit stationary polynomial in `Dim7Scalar.lean`. It lies strictly between **0.556684400 and 0.556684401**. With t denoting that root, Q=1−t⁷, P=6272−9009t⁷−4004t⁹+546t¹¹−84t¹³+6279t¹⁵, and V₇=16π³/105, the minimum coefficient is
```text
c₇ = [14(1−t⁹)/(9Q) − (P/(5148Q²))^2] / (V₇Q)^(2/7).
```

The proof derives the height law of the unit sphere S⁶, computes the actual angular and radial shell moments, checks the polynomial derivative and unique scalar root, then transports the normalized optimizer to the Borel fixed-volume problem. See [prior work on prescribed-shell distance distributions](https://doi.org/10.30757/alea.v23-21) for background. This result does not determine other missing dimensions or claim priority.

## Exact replay

Use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory run `lake update`, `lake exe cache get`, and `sh replay.sh`. The script obtains the pinned exact precursor modules from sibling projects, checks module hashes, and rebuilds in a clean directory with warnings as errors. The exact theorem was independently replayed; it uses only `propext`, `Classical.choice`, and `Quot.sound`.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [MIT](LICENSE). AI assistance was used.
