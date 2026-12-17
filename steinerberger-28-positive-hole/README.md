<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: all minimizers have a positive inner radius in dimension at least five

[The original problem](https://faculty.washington.edu/steinerb/openproblems.pdf#page=30) asks what minimizes the variance of the Euclidean distance between two independent uniformly sampled points at fixed positive volume, and in particular whether an optimal region is convex.

The Lean theorem `DistanceVarianceSet.prescribed_volume_dim_ge_five_positive_hole_evariance_minimizer_and_all_optima` covers every finite-dimensional real inner-product space of dimension **at least five**. For every finite positive volume there is a positive-thickness concentric spherical shell with **strictly positive inner radius** that minimizes the extended distance variance among Borel regions of that volume. Every optimizer is Lebesgue-almost-everywhere equal to a translated shell of this type. **No optimizer has a convex representative even up to a null set.** Competitors with infinite second distance moment are included and have infinite extended variance. The result does not identify the optimal radius ratio or sharp constant in every dimension.

The [higher-dimensional uniqueness theorem](../steinerberger-28-ge33-canonical/) further identifies a single shell up to translation and null sets at each volume for dimensions at least 33. It does not give explicit radii.

The proof first reduces minimizers of the density-capped problem to shells. To rule out inner radius zero, it evaluates the exact mean distance in the unit ball and shows the boundary cost is strictly lower than the central cost, contrary to a necessary optimality condition for a ball. The fixed-volume result then follows by transfer from centered probability laws, with attainment and the non-convexity assertion formalized separately. The auxiliary endpoint `VarianceDGeFive.unit_ball_mean_gamma` proves the Gamma-function formula for the ordinary mean distance between two independent uniform unit-ball points in every dimension at least two.

For prior distance-distribution results, see [Hammersley (1950)](https://doi.org/10.1214/aoms/1177729805) for a ball and [Bakó–Szabó and Fodor (2026)](https://doi.org/10.30757/alea.v23-21) for prescribed shells. A fixed-shell distribution is not the same as a fixed-volume minimization over all regions. No priority claim is made. The work used AI assistance.

## Exact replay

Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Run from this directory:

```sh
lake update
lake exe cache get
sh replay.sh
```

The script checks the exact source SHA-256 values and replays the proof with warnings as errors. Authors and an independent referee replayed the same source; it prints only `propext`, `Classical.choice`, and `Quot.sound` for the final theorem. Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [MIT](LICENSE).
