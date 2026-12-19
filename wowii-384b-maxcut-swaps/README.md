<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# WOWII #384b: moving a degree-three fragile vertex across a maximum cut

This is a structural checkpoint for [WOWII #384b](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture384b/), not a solution of the conjecture or an exclusion of the whole 33-vertex branch.

For a vertex, its margin is its full crossing degree minus its full same-side degree. A vertex is called high here if its full graph degree is at least three. All cut scores are for actual maximum cuts of the whole graph, including the low-degree vertices.

* If a vertex has margin one, each opposite-side neighbor has margin at least one. If that neighbor also has margin one, swapping the two vertices preserves the maximum cut.
* If the margin-one vertex has two distinct nonadjacent opposite-side neighbors, their margins sum to at least three.
* Under the explicit local neighbor and margin hypotheses of `fragile_high_side_swap_keeps_ordinary`, a degree-three high vertex with one same-side high mate and two opposite-side high neighbors can be moved to the opposite high side by a two-vertex swap. The number of high vertices on that side is preserved, the resulting cut remains maximum, and the degree-three vertex still has exactly two neighbors outside its new high side.

The file prints axioms for the three endpoints, using only the standard axioms. The exact source and local hypotheses were independently checked, and the same bytes passed a strict independent replay with the previously independently checked Anchor41 dependency. Research used AI assistance.

## Reproduce

Use Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.
In the [pinned order-37 project](https://github.com/YOUTH368/wowii-solved-problems/tree/e78e98a75d4909c53e58b1b20c1974b25d615aa1/wowii-384b-order37), run `lake update` and `lake exe cache get`. Then run `sh replay.sh /path/to/wowii-384b-order37` in this directory. The script rebuilds the hash-pinned `Anchor41.lean` in a temporary directory and does not use cached proof oleans for these two files.

Lean code: [MIT](LICENSE). Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
