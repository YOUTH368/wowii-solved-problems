<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Doubling can change a losing position to winning on every circle of at least six heaps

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

## Reproduce

Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.
Run `lake update`, `lake exe cache get`, then `sh replay.sh`.
Exact source SHA-256:
`0a053a6e36563d2de42ec261180707d4d7298ec420595b6d535c99c086ce4dd2`.

Lean: [MIT](LICENSE). Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Author and an independent reviewer strictly replayed the exact source,
with only standard axioms and no warnings.
