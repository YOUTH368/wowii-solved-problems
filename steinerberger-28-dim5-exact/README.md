<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: exact minimum and unique optimal shell in five dimensions

[Steinerberger §28](https://faculty.washington.edu/steinerb/openproblems.pdf#page=30) asks for the minimum variance of the Euclidean distance between two independent uniformly sampled points in a region of prescribed volume, and for the optimizing regions.

`VarianceDFive.sharp_evariance_five_unique_ratio` proves the sharp lower bound **c₅ · v^(2/5)** for every Borel set of finite positive volume v in Euclidean five-space. Equality holds **if and only if**, up to translation and a Lebesgue-null modification, the region is a spherical shell of volume v with the unique radius ratio **t₀ ∈ (0.229319777, 0.229319778)**. The ratio is inner radius divided by outer radius. The theorem uses extended variance, so it does not assume a finite second moment of the distance.

## Exact constant

Let Q(t) = 1 − t⁵, P(t) = 160 − 231t⁵ − 99t⁷ + 11t⁹ + 159t¹¹, and let V₅ be the volume of the unit five-ball. The exact constant is

```text
c₅ = [10(1−t₀⁷)/(7 Q(t₀)) − (5 P(t₀)/(693 Q(t₀)^2))^2] / (V₅ Q(t₀))^(2/5).
```

Here t₀ is the unique zero in (0,1) of the explicit degree-16 polynomial `VarianceDFive.shellDerivativePolynomialFive`. The proof computes both shell moments, differentiates the volume-normalized objective, and certifies the unique interior critical point by a positive change of variable and a signed polynomial. Existence of a minimizing shell links this scalar root to the original fixed-volume problem.

For prior fixed-shell distance distributions see [Bakó–Szabó and Fodor (2026)](https://doi.org/10.30757/alea.v23-21), Theorem 1.1. No claim of priority is made. The work used AI assistance. For all dimensions at least five, the [separate general result](../steinerberger-28-positive-hole/) proves the positive-hole shape and non-convexity without identifying the optimal ratio.

## Exact replay

Lean 4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory, run `lake update`, `lake exe cache get`, then `sh replay.sh`. The script uses the unchanged [five-dimensional base](https://github.com/YOUTH368/wowii-solved-problems/blob/fac2b42820671f99c740a714ef091770e0f07f5a/steinerberger-28-dim5/Steinerberger28Dim5.lean) in the sibling directory and checks the combined source hash. Exact source was compiled with warnings as errors and replayed independently; the final theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [MIT](LICENSE).
