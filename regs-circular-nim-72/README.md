<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Circular Nim CN(7,2): uniform translation does not preserve the outcome

In the normal-play version of [REGS Circular Nim](https://dwest.web.illinois.edu/regs/circnim.html), a move lowers one or both of two adjacent piles, and at least one pile must decrease. The seven piles form a fixed cycle, including when a pile is empty.

The position `(3,0,2,0,1,0,0)` is losing for the player to move, but its pointwise translation by one, `(4,1,3,1,2,1,1)`, is winning. A legal move from the latter reaches the losing position `(4,0,2,1,2,1,1)`.

The Lean proof formalizes the exact move rule and verifies that its Boolean outcome check satisfies the losing-position recurrence. The first losing position is small enough for direct kernel reduction. For the second, the proof verifies a bit certificate for all 360 positions in a closed coordinatewise box, with each move decreasing total height. The checks use `decide +kernel`, not an unverified external solver.

This rules out reducing every CN(7,2) position to one with a zero pile by subtracting a common offset. It does not classify all positions, show that all equal-height positions are losing, or assert that this witness is smallest or first. [Kadam, Dufour and Heubach](https://arxiv.org/abs/2604.02587) discuss the all-ones invariance reduction for CN(5,2) and other games; the witness here is for the different game CN(7,2). AI assistance was used.

## Exact replay

Lean `4.33.1`, Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Run `lake update`, `lake exe cache get`, then `sh replay.sh`.
Endpoint: `CN72.shift_counterexample`, exact source SHA-256 `8850c36acb6f6307d8c9bfa3154a657f625efc91a540e428434c71cadb0261ff`. The exact source and rule alignment were independently checked; the endpoint uses only standard axioms.

Lean code: [MIT](LICENSE). Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
