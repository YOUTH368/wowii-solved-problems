<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Dilation can change the outcome on every circle of at least six heaps

For every integer `n ≥ 6`, the fixed normal-play circular adjacent-pair
Nim game `CN(n,2)` has a losing position whose pointwise double is winning.
The exact Lean endpoint is
`CNPadding.doubling_counterexample_every_n_ge_six`.

* For `n=6`, `u=(3,2,3,1,2,1)` is losing. Its double can move to
  `r=(3,1,6,2,4,2)`, also losing.
* For any `n≥7`, take `u=(3,2,2,3,0,2,0, …, 0)`. Its double can move
  to `r=(6,3,3,6,0,4,0, …, 0)`. The seven-heap values are certified in
  Lean and appending empty heaps preserves the applicable positions and
  all their options: the surviving piles lie in indices 0 through 5,
  where the induced adjacencies do not change.

In the six- and seven-heap cases, Lean kernel checks the losing-position
recurrence on the finite boxes bounded by the respective replies; the
proof does not assume the doubled position lies in that box. It then
checks the exact legal move to the losing reply. The general theorem
compares the concrete modulo-successor games with a single variable-size
cyclic move relation (including wraparound) and transports outcomes by
induction on total height.

[REGS](https://dwest.web.illinois.edu/regs/circnim.html) asks for broader
classifications. The zero-reduction argument is a special case of
[Kadam–Dufour–Heubach, Definition 2.2 and Example 2.8(1)](https://arxiv.org/html/2604.02587v1#S2.Ex8).
[Horrocks (2010), Q29](https://doi.org/10.37236/356) refuted universal
doubling on another simplicial complex, not the uniform range proved here.
This theorem only concerns forward doubling, not its converse for every
`n`, nor does it assert a classification, a minimal witness, or priority.
For the separate reverse example see [CN(7,2)](../regs-circular-nim-72).
AI assistance was used.

## Every positive non-power-of-two integer multiplier also fails

On a ring with at least six heaps, slots 0, 2, and 4 are pairwise
nonadjacent, including at the wrap. With all other slots empty these
three heaps play ordinary Nim. If the positive multiplier `t` is not
a power of two, choose two of its set bits with index difference `d>0`.
The triple `(1, 2^d, 1+2^d)` has XOR zero. Its dilation does not:
`t` and `t·2^d` share a set bit, hence their ordinary sum is strictly
larger than their XOR. The elementary construction applies
[Bouton's classical Nim criterion](https://doi.org/10.2307/1967631).
It is not a classification and makes no originality claim for that
criterion or the elementary bit observation.

The formal endpoint is
`CNNonDyadic.dilation_counterexample_every_non_dyadic`.
It does not cover powers of two. The separate theorem above covers
factor 2, but powers of two greater than 2 are not covered here.

## Reproduce

Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.
Run `lake update`, `lake exe cache get`, then `sh replay.sh`.
Exact source SHA-256:
`0a053a6e36563d2de42ec261180707d4d7298ec420595b6d535c99c086ce4dd2`.

Lean: [MIT](LICENSE). Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Author and an independent reviewer strictly replayed the exact source,
with only standard axioms and no warnings.

The exact non-power-of-two source hash is
`5f1855cdbdb7b3a98c9f8fdb3f2130dab5521202767d6d9cfd7d0ccce96ba0e6`.
Author and independent fresh strict replays and scope checks passed.
