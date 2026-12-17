<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# REGS 2011, Question 1: a factorial separation in one oriented graph

[Question 1](https://dwest.web.illinois.edu/regs/linextdig.html) asks how different the numbers of linear extensions of two maximal acyclic spanning subdigraphs of the same oriented graph can be. The page motivates this with maximum-size subdigraphs; the result here also meets that stronger constraint.

For every odd order **n = 2k+1 ≥ 3**, one oriented graph has two acyclic spanning subdigraphs with the maximum possible number of retained arcs, one with **(k!)²** topological orderings and one with **one**. This gives a factorial-scale lower bound on the ratio. The lower family is formalized for odd orders only.

The first witness orders all bottom vertices before a single hub and all top vertices after it. The bottom and top permutations are independent, giving the factorial count. The second witness contains a directed Hamiltonian path, giving a unique ordering. Arc-disjoint directed triangles certify the minimum number of deletions; each witness meets that bound.

## A stronger exponential-scale lower bound along multiples of three

For n=3b, `REGS.TriangleChain.chained_triangles_max_exponential` constructs two maximum-cardinality acyclic spanning subdigraphs of one oriented graph with e(B)=1 and
```text
e(A) ≥ (3b)! · (37/60) · (19/150)^b.
```
The base `(19/150)^(1/3)` is strictly greater than 1/2. The construction joins b directed triangles by one oriented edge between consecutive blocks. The triangles are edge-disjoint, and both witnesses omit exactly one edge per triangle, certifying maximum cardinality. A sorted-cell proof turns e(A)/(3b)! into the probability of the corresponding order inequalities on independent uniform variables. The resulting iterated integral has an explicit positive transfer operator; the factor 19/25 for each additional step is verified by a rational polynomial certificate. The unpadded construction applies at multiples of three. The separate theorem `REGS.TriangleChain.chained_triangles_all_orders` pads by isolated vertices and extends the bound to **every** order n, with maximum-cardinality witnesses and
```text
e(A)/e(B) ≥ [n!/(n+1)^2] · (37/60) · (19/150)^floor(n/3).
```
Here e(B)>0. Each topological count acquires the same exact factor under padding, so the ratio is unchanged before the final polynomial-loss estimate. This remains a lower bound and does not determine the exact extremal ratio.

## The Euler zigzag upper bound

The stronger exact Lean theorem `REGS.ExtensionRatio.euler_upper` proves, for all n and all inclusion-maximal acyclic spanning subdigraphs A and B of the same oriented graph,
```text
e(A) ≤ E_n · e(B),
```
where Eₙ is the number of alternating (down-up) permutations on n letters, with E₀=1. The result also applies if both subdigraphs are required to have maximum cardinality. It gives an upper bound, not the exact extremal ratio.

A longest directed path of B on k vertices supplies a rank-layer lower bound of 2^(n−k) on e(B). Each edge on that path forces a comparison in A by inclusion-maximality, so the restricted A-orders share one up/down signature. A finite relabeling injection and the classical alternating-signature maximum give k!·e(A)≤n!·E_k. The growth inequality (k+1)E_k≤2E_(k+1) links these two bounds. The full argument, including the alternating-signature theorem of Niven and de Bruijn (see [Ehrenborg and Mahajan](https://www.ms.uky.edu/~jrge/Papers/Maximizing.pdf)), is checked in the package.

## An elementary upper bound and a cover criterion

For all n and any two inclusion-maximal acyclic spanning subdigraphs A and B of one oriented graph, the exact theorem `REGS.ExtensionRatio.pair_upper` gives
```text
2^floor(n/2) · e(A) ≤ n! · e(B),
```
where e counts linear extensions. In a fixed B-order, pair consecutive vertices. A pair forced in B must be comparable in A and costs a factor of two in the number of arbitrary permutations. When a pair is incomparable in B, it can be swapped freely. The Lean proof combines the two kinds of swaps into one injection. Hence the lower and upper bounds do not determine the exact extremal ratio.

The companion finite-poset compatibility theorem characterizes which two finite strict posets on the same vertices arise as reachability orders of two inclusion-maximal acyclic subdigraphs of a common oriented graph. Every cover of either poset must be comparable in the other, and shared covers must have the same direction. This criterion alone does not imply simultaneous maximum arc cardinality.

The exact Lean endpoints are `REGS.ExtensionRatio.odd_family_exact` (inclusion-maximal) and `REGS.ExtensionRatio.odd_family_exact_maximum` (maximum cardinality). Both source chains were independently replayed with strict warnings and use only `propext`, `Classical.choice`, and `Quot.sound`. No claim of historical priority. The work used AI assistance.

## Replay

Lean 4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory run `lake update`, `lake exe cache get`, then run `sh replay.sh` for the lower bound, `sh replay-upper.sh` for the elementary upper bound and compatibility criterion, `sh replay-euler.sh` for the stronger Euler upper and its dependencies, `sh replay-triangle.sh` for the triangle-chain estimate, and `sh replay-padding.sh` for the all-orders lower bound.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [MIT](LICENSE).
