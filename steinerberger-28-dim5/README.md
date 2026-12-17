<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28 in dimension five: a minimizing shell has a hole

[Steinerberger §28](https://faculty.washington.edu/steinerb/openproblems.pdf#page=30) asks what minimizes distance variance at prescribed volume and whether a minimizer is convex. This project shows why the shape changes in **dimension five**. Compare the [general spherical-shell structure and fixed-volume existence theorem](../steinerberger-28-shell/), the [planar disk](../steinerberger-28-planar/), and the [three-dimensional ball](../steinerberger-28-dim3/).

`VarianceDFive.centered_minimizer_shell_dim_five_positive_hole` proves that in any five-dimensional real inner-product space, every attained centered probability-law minimizer under a finite nonzero density cap is uniform at that cap on a concentric shell with squared radii **0 < a < b**. The competitor class consists of centered probability laws with finite second moment respecting the same density cap. The theorem proves strictly positive inner radius and strictly positive shell thickness.

`DistanceVarianceSet.prescribed_volume_five_positive_hole_shell_minimizer_and_all_optima` additionally proves the fixed-volume statement for measurable regions with finite squared pair-distance expectation. An equal-volume positive-hole shell attains the minimum, and every optimizing region agrees almost everywhere with a translate of such a shell. `DistanceVarianceSet.five_optimizer_no_convex_representative` proves that none of these optimizers even agrees almost everywhere with a convex region. The stronger `DistanceVarianceSet.prescribed_volume_five_positive_hole_evariance_minimizer_and_all_optima` proves the same fixed-volume result using Mathlib’s extended variance, without a second-moment premise on the region. A competitor with infinite squared-distance expectation has extended variance +∞ and cannot attain the finite shell minimum.

The [exact five-dimensional result](../steinerberger-28-dim5-exact/) determines the unique optimal radius ratio and the sharp variance constant.

The [general result for all dimensions at least five](../steinerberger-28-positive-hole/) proves the same existence, shape and non-convexity conclusions in every higher dimension.

The proof computes the normalized unit-ball mean distance, 800/693, from its one-dimensional quartic section density. An exact finite outward dilation and the negative-type comparison yield a necessary boundary-cost inequality that the ball violates. The previously established shell structure then rules out zero inner radius. A measure-preserving linear isometry transports the comparison and the shell to an arbitrary five-dimensional real inner-product space.

The five-dimensional result does not locate or prove uniqueness of the minimizing radii, give the exact optimum value, or establish positive inner radius in higher dimensions. In the measurable-set interpretation the appropriate conclusion is about volume up to null sets, not an exact description of every representative.

## Reproduce

Lean 4.33.1, Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake update
lake exe cache get
lake env lean -j1 -DElab.async=false -DwarningAsError=true Steinerberger28Dim5.lean
```

Source SHA-256 `54675c97ff65afae81a8da98a5155299db3d2db19ad43e7229eb8b6d5f57ddb8`. The exact source was independently replayed; printed axioms are `propext`, `Classical.choice`, and `Quot.sound` only. This work used AI assistance and makes no priority claim. Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean code: [MIT](LICENSE).
