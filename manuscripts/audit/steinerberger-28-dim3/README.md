<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28 in dimension three: the same-volume ball minimizes distance variance

[Stefan Steinerberger’s Some Open Problems, §28](https://faculty.washington.edu/steinerb/openproblems.pdf#page=30) asks which fixed-volume region minimizes the variance of the Euclidean distance between two independent uniform points. This project treats **dimension three** in the Euclidean model `WithLp 2 (ℂ × ℝ)`. Compare the [planar project](../steinerberger-28-planar/) and [one-dimensional and higher-dimensional results](../steinerberger-28-shell/).

## What Lean proves

- `VarianceDThree.three_finite_volume_set_ball_variance`: for every positive finite-volume region with finite pair-distance second moment, the same-volume ball has no greater variance. There is no boundedness, convexity or connectedness premise.
- `VarianceDThree.three_finite_volume_set_ball_extended_variance`: the lower bound for the same volumes, with the comparison functional equal to ∞ if the pair-distance second moment is infinite.
- `VarianceDThree.three_ball_optimality_at_radius`: among all probability laws with density bounded by the reciprocal of a positive-radius ball's volume and with finite coordinate second moment, the ball law is optimal. Equality holds exactly when rescaling to unit radius and translating the mean to zero gives the uniform unit-ball law. For measurable regions, cancellation of the common normalization in their restriction measures implies that the optimizing regions agree with balls up to a translation and a Lebesgue-null set. This set-level equality is also formalized as `VarianceDThree.three_finite_volume_set_ball_extended_variance_eq_iff`, and the extended functional has been identified with Mathlib’s `evariance`. Choosing a ball gives a convex optimizer; deleting a point illustrates why not every representative need be convex.

The proof evaluates the ball's distance potential by slicing and integrating, then compares the centered competitor against it by a radial threshold and the strict negative type of Euclidean distance. A thin annulus (radii 1 and 1001/1000) supplies the global high-mean bound. All measures and shell estimates in the argument are exact, without sampling.

The unit-ball mean distance is 36/35 and the unit-ball pair-distance second moment is 6/5 (these moment identities follow from the formalized geometric inputs). Consequently its variance is 174/1225, and the sharp coefficient on the region's volume to the power 2/3 is **(174/1225)·(3/(4π))^(2/3)**. The top-level theorem `VarianceDThree.three_finite_volume_set_sharp_evariance` gives this explicit coefficient directly, together with the literal equality characterization for measurable positive finite-volume sets. It also covers infinite second moments. This is a three-dimensional result, not an answer for all dimensions.

## Reproduce

Lean 4.33.1, Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake update
lake exe cache get
lake env lean -j1 -DElab.async=false -DwarningAsError=true Steinerberger28Dim3.lean
```

The independently replayed source has SHA-256 `c0763bf061e37db4475f1fea6ee9bc2a92ec58d78ea9c92d3b5f7b415ed97d28`. The printed axioms are only `propext`, `Classical.choice`, and `Quot.sound`. This work used AI assistance and makes no priority claim. Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [MIT](LICENSE).
