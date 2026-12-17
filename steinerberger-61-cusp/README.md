<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §61: parabolic scaling near rational cusps

[Steinerberger §61](https://faculty.washington.edu/steinerb/openproblems.pdf#page=57) asks about an emerging universal shape for the functions
`f_n(x) = Σ_{k=1}^n |sin(πkx)|/k`.
The [earlier paper](https://arxiv.org/abs/1610.04090) establishes rational local minima and their scale; the theorem here addresses the shape of the scaled graph.

For coprime integer parameters p,q with q positive, let q grow and q²/n tend to zero. The Lean theorem `Stein61.nearCusp_parabolic_limit` gives, for every fixed real |u| ≤ 1,
```text
q² [f_n(p/q + u/(nq)) − f_n(p/q)]  →  π|u| − πu²/2.
```
The limit does not depend on the numerator. The separate `Stein61.nearCusp_quantitative` bounds the approximation error explicitly on the entire interval. The proof expands the original absolute-sine sum without crossing a cusp in terms whose residue is nonzero. It then uses coprime residue permutations and a bound on the weighted remainder of a periodic sequence.

This is the first scaled window only (|u|≤1), not the full unbounded scaled profile or a global convergence theorem. It does not settle the critical regime n comparable to q². The work used AI assistance; no claim of priority.

## Exact replay

Lean 4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory run `lake update`, `lake exe cache get`, then `sh replay.sh`. The exact source was independently replayed with warnings as errors; the target uses only `propext`, `Classical.choice`, and `Quot.sound`.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [MIT](LICENSE).
