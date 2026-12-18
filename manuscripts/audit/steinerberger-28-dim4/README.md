<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28 in dimension four: the normalized ball is optimal

[Steinerberger §28](https://faculty.washington.edu/steinerb/openproblems.pdf#page=30) asks which region of fixed volume minimizes the variance of the Euclidean distance between two independent uniform points. This project verifies the unit-normalized capped-law optimization in **dimension four**.

`VarianceDFour.normalized_ball_four_unique_centered_minimizer` proves: among all centered probability laws on real Euclidean four-space having finite second moment and measure bounded by `(2 / π²) · volume`, the uniform law on the unit ball uniquely minimizes distance variance. The density cap is the reciprocal of the unit-ball volume. Equality holds precisely when the probability laws coincide. The Lean model is the real ℓ² product of one complex and two real coordinates. The exact unit-ball variance is **4/3 − (16384/(4725π))²**.

The proof combines the exact ball moment and boundary potential, a spherical mean comparison at fixed second moment, and a strict cap-balanced potential estimate. A regularized bilaplacian bound supplies the squared-radius concavity correction; rational thresholds cover both moderate and large competing second moments. The comparison and moment computations are proved in Lean, without sampling.

The top-level `DistanceVarianceSet.explicit_sharp_evariance_four` covers every Borel measurable region of positive finite volume. The exact lower bound is c₄√volume, where **c₄=(√2/π)[4/3−(16384/(4725π))²]**. It uses Mathlib’s extended variance, including the infinite case, and equality holds exactly when the region agrees almost everywhere with a translated equal-volume open ball. This is the dimension-four result, not a solution for all dimensions. See separate projects for [dimension three](../steinerberger-28-dim3/) and [dimension five](../steinerberger-28-dim5/).

## Reproduce

Lean 4.33.1; Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake update
lake exe cache get
lake env lean -j1 -DElab.async=false -DwarningAsError=true Steinerberger28Dim4.lean
```

Exact source SHA-256 `e97006c4ceda5d5c5a213f36f13e1a93e0fee99d216cc78a6765a9ed24013c47`. Independent strict replay passed; final axioms `propext`, `Classical.choice`, `Quot.sound` only. This work used AI assistance and makes no priority claim. Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [MIT](LICENSE).
