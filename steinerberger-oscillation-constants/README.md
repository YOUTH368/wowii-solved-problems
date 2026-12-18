<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Sharp finite-derivative-exponent constants for periodic oscillation

Suppose a real, nonconstant, periodic C¹ function `f` has `N` derivative zeros on one half-open period and that this count is finite. All integrals are unnormalized over that period. For real `p>0`, finite `q>1`, its conjugate `Q=q/(q−1)`, and `r=p/Q`, write `V=∫|f'|`. The checked bound, valid for every center `c`, is
```text
N^r (∫|f−c|^p)^(1/Q) (∫|f'|^q)^(1/q) ≥ V^(r+1) / (2^r(r+1)).
```
The constant is optimal. The Lean proof constructs genuine periodic C¹ counterexamples to every larger coefficient, for every prescribed positive period, with any prescribed positive even number of critical points on the half-open period and center zero. The specified period need not be the least period. The code also gives the corresponding bounds for supplied weakly monotone partitions, and formalizes the known derivative-supremum endpoint and its sharpness. For `p<1`, the displayed power moment is not a norm.

**Why the constant is exact.** On each monotone interval, the chain rule turns the weighted variation into an integral over the range. The smallest `|u−c|^r` moment of an interval of given length occurs at its centered placement. Summing, Jensen and Hölder give the bound. For sharpness use smooth approximations to the triangular wave and a positive periodic change of time depending on its value. The transform keeps the two critical points and optimizes the two moments in a two-stage limit. The proof does not claim equality is attained by a C¹ function. [A short mathematical proof](proof.md) gives the estimate and an alternative near-extremizer construction.

## Relation to earlier work

[Fushuai Jiang, Theorems 1.1 and 2.7](https://arxiv.org/abs/2608.04639) already established the exponent family with implicit constants and also works with the sign-change count. [Scott Schubr, Theorems 3.1 and 3.3](https://research.luminaryoddities.org/LO-2026-0584/v/1) already gives the exact supremum-derivative coefficient for `p≥1` and the directional higher-dimensional analogue. This package's focus is the explicit **optimal finite-q** coefficient with Lean verification. It is not a claim to have first solved [Steinerberger's historical exponent question](https://arxiv.org/abs/1803.08011), to improve Jiang's counting convention, or to solve a higher-dimensional conjecture. No historical priority claim is made.

Main Lean declarations: `Steinerberger26.periodic_critical_count_holder` and `Steinerberger26.periodic_holder_coefficient_optimal_even_count`. Dilation of the two-critical-point function, with an exact half-open period count and exact moment rescaling, preserves sharpness for every prescribed positive even count.

## Replay

Lean 4.33.1, mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory, run `lake update`, `lake exe cache get`, and `sh replay.sh`. Replay checks SHA-256 for every part, joins the exact parts and runs Lean with warnings as errors. Author and separate neutral replays passed; the printed theorems use only standard Lean axioms. AI assistance was used.

Lean code: [MIT](LICENSE). Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
