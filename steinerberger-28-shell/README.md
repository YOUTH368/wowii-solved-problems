<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: shell structure of capped-law minimizers

Stefan Steinerberger’s [Some Open Problems, §28](https://faculty.washington.edu/steinerb/openproblems.pdf#page=30) asks which region of fixed volume minimizes the variance of the distance between two independent uniform draws. This release proves a related structural theorem for the **relaxed capped-probability problem**, rather than the entire original question.

## What Lean proves

Let E be a finite-dimensional real inner-product space of dimension at least four, with Euclidean volume. Fix a finite positive density cap c. Among Borel probability measures dominated by c times volume and having centroid zero and a finite second moment, consider the variance of the distance between two independent draws. **Every global minimizer in this class, if one exists, is c times volume restricted to a concentric shell** of the form a ≤ ‖x‖² ≤ b, with 0 ≤ a < b. The inner radius √a may be zero. The density cap concerns measure domination, not a chosen pointwise version of a density.

`VarianceCut.pair_variance_minimizer_shell_dim_ge_four_pos_width` in [Steinerberger28Shell.lean](Steinerberger28Shell.lean) proves this statement for actual Euclidean measures. It assumes global minimality but does **not** assume rotation invariance or convexity of the potential. It does not prove existence, the transfer of optimal values and optimizers to the original fixed-volume set problem, positivity of the inner radius, a dimension threshold between balls and shells, or uniqueness of the optimal radii. Those statements are outside this release.

## Argument

1. The Euclidean distance kernel has strict negative type. In one dimension, the energy of a difference of probability measures is minus twice the integral of the squared difference of their distribution functions. Gaussian projections yield the Euclidean comparison and its strict equality condition.
2. Centered capped laws are closed under midpoints and origin-fixing isometries. Averaging a minimizer with a rotated copy preserves its squared-distance moment. Unless the two laws agree, strict negative type increases the mean distance, lowering the variance. The minimizer is therefore rotation invariant.
3. Varying toward another capped law shows the minimizer also minimizes the linear cost ‖x‖² − 2 M P(x), where M is its mean pair distance and P(x) its distance potential. In dimension at least four, the distance potential of a rotation-invariant law is strictly concave as a function of squared radius. The proof regularizes the norm, estimates its iterated Laplacian, applies radial differential identities, and passes to the limit.
4. The adjusted cost is coercive and strictly convex in squared radius. A sublevel with the required capped mass exists; its boundary has zero volume. Filling that sublevel at the cap uniquely minimizes the linear cost. Its interval of squared radii gives the shell.

These steps use standard projection, variational, and rearrangement methods; the source question is credited above. The proof and its formalization were developed with AI assistance. This release makes no priority claim.

## Reproduce

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

```sh
lake update
lake exe cache get
lake env lean -DElab.async=false -DwarningAsError=true Steinerberger28Shell.lean
```

Source SHA-256: `36e2069d25daac5cb75e92f2fa5bb0a32a79ef6705d860bd170fbdb6e9fa0671`. The printed top-level theorem only uses `propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx`.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean code: [MIT](LICENSE).
