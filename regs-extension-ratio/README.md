<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# REGS 2011, Question 1: a factorial separation in one oriented graph

[Question 1](https://dwest.web.illinois.edu/regs/linextdig.html) asks how different the numbers of linear extensions of two maximal acyclic spanning subdigraphs of the same oriented graph can be. The page motivates this with maximum-size subdigraphs; the result here also meets that stronger constraint.

For every odd order **n = 2k+1 ≥ 3**, one oriented graph has two acyclic spanning subdigraphs with the maximum possible number of retained arcs, one with **(k!)²** topological orderings and one with **one**. This gives a factorial-scale lower bound on the ratio. It does not determine the largest possible ratio or assert an even-order theorem.

The first witness orders all bottom vertices before a single hub and all top vertices after it. The bottom and top permutations are independent, giving the factorial count. The second witness contains a directed Hamiltonian path, giving a unique ordering. Arc-disjoint directed triangles certify the minimum number of deletions; each witness meets that bound.

The exact Lean endpoints are `REGS.ExtensionRatio.odd_family_exact` (inclusion-maximal) and `REGS.ExtensionRatio.odd_family_exact_maximum` (maximum cardinality). Both source chains were independently replayed with strict warnings and use only `propext`, `Classical.choice`, and `Quot.sound`. No claim of historical priority. The work used AI assistance.

## Replay

Lean 4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory run `lake update`, `lake exe cache get`, then `sh replay.sh`.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [MIT](LICENSE).
