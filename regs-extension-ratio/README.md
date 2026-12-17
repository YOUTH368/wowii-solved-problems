<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# REGS 2011, Question 1: a factorial separation in one oriented graph

[Question 1](https://dwest.web.illinois.edu/regs/linextdig.html) asks how different the numbers of linear extensions of two maximal acyclic spanning subdigraphs of the same oriented graph can be. The page motivates this with maximum-size subdigraphs; the result here also meets that stronger constraint.

For every odd order **n = 2k+1 ≥ 3**, one oriented graph has two acyclic spanning subdigraphs with the maximum possible number of retained arcs, one with **(k!)²** topological orderings and one with **one**. This gives a factorial-scale lower bound on the ratio. The lower family is formalized for odd orders only.

The first witness orders all bottom vertices before a single hub and all top vertices after it. The bottom and top permutations are independent, giving the factorial count. The second witness contains a directed Hamiltonian path, giving a unique ordering. Arc-disjoint directed triangles certify the minimum number of deletions; each witness meets that bound.

## A universal upper bound

For all n and any two inclusion-maximal acyclic spanning subdigraphs A and B of one oriented graph, the exact theorem `REGS.ExtensionRatio.pair_upper` gives
```text
2^floor(n/2) · e(A) ≤ n! · e(B),
```
where e counts linear extensions. In a fixed B-order, pair consecutive vertices. A pair forced in B must be comparable in A and costs a factor of two in the number of arbitrary permutations. When a pair is incomparable in B, it can be swapped freely. The Lean proof combines the two kinds of swaps into one injection. Hence the lower and upper bounds do not determine the exact extremal ratio.

The companion finite-poset compatibility theorem characterizes which two finite strict posets on the same vertices arise as reachability orders of two inclusion-maximal acyclic subdigraphs of a common oriented graph. Every cover of either poset must be comparable in the other, and shared covers must have the same direction. This criterion alone does not imply simultaneous maximum arc cardinality.

The exact Lean endpoints are `REGS.ExtensionRatio.odd_family_exact` (inclusion-maximal) and `REGS.ExtensionRatio.odd_family_exact_maximum` (maximum cardinality). Both source chains were independently replayed with strict warnings and use only `propext`, `Classical.choice`, and `Quot.sound`. No claim of historical priority. The work used AI assistance.

## Replay

Lean 4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory run `lake update`, `lake exe cache get`, then run `sh replay.sh` for the lower bound and `sh replay-upper.sh` for the upper bound and compatibility criterion.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [MIT](LICENSE).
