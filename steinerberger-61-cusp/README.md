<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §61: parabolic cusp scaling and critical tilt

[Steinerberger §61](https://faculty.washington.edu/steinerb/openproblems.pdf#page=57) asks about an emerging universal shape for the functions
`f_n(x) = Σ_{k=1}^n |sin(πkx)|/k`.
The [earlier paper](https://arxiv.org/abs/1610.04090) establishes rational local minima and their scale; the theorem here addresses the shape of the scaled graph.

For coprime integer parameters p,q with q positive, let q grow and q²/n tend to zero. The Lean theorem `Stein61.nearCusp_parabolic_limit` gives, for every fixed real |u| ≤ 1,
```text
q² [f_n(p/q + u/(nq)) − f_n(p/q)]  →  π|u| − πu²/2.
```
The limit does not depend on the numerator. The separate `Stein61.nearCusp_quantitative` bounds the approximation error explicitly on the entire interval. The proof expands the original absolute-sine sum without crossing a cusp in terms whose residue is nonzero. It then uses coprime residue permutations and a bound on the weighted remainder of a periodic sequence.

## Critical regime and sharpness of universality

For the numerator p = 1, let q→∞, q²/n→L, and (n mod q)/q→ρ. The theorem `Stein61.nearCusp_one_critical_limit` gives the limit
```text
π|u| − πu²/2 + L u sin(πρ).
```
For two sequences with even q, namely n=q² and n=q²+q/2, the ratio q²/n tends to 1 in both. Nevertheless the limiting profiles differ by u. `Stein61.nearCusp_critical_distinct_windows` verifies these two sequences directly. Thus the universal first-window limit need not persist when n is only a constant multiple of q².

In the regime q²/n→0, `Stein61.nearCusp_parabolic_uniform_error` also covers arbitrary varying sequences of parameters |u|≤1. All of these results are on the first scaled window; they do not give the |u|>1 profile, a global convergence theorem, or a critical-regime formula for arbitrary numerators. The work used AI assistance; no claim of priority.

## Exact replay

Lean 4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory run `lake update`, `lake exe cache get`, then `sh replay.sh` for the original parabolic source and `sh replay-critical.sh` for the uniform and critical extensions. The exact source was independently replayed with warnings as errors; the target uses only `propext`, `Classical.choice`, and `Quot.sound`.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [MIT](LICENSE).
