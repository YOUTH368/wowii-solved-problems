<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# WOWII #384b: formalized lemmas for two-domination

[Written on the Wall II #384b](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) asks whether every connected graph on more than two vertices has a two-dominating set of size at most floor(n − t/2), where t counts the distinct numbers of triangles incident to a vertex. Zero is included if realized. An omitted vertex must have two distinct neighbors in the retained set; there is no additional condition on the retained vertices.

**Lean proves a finite reduction: if the conjecture is false, some canonical counterexample has between 3 and 43 vertices.** This is not a solution, and we have not exhausted the remaining cases. The principal theorem `Wowii384b.Kernel.exists_canonical_odd_failure_of_failure` shows that if the conjecture fails on any eligible connected graph, it also fails on a connected graph of no greater order in which every edge belongs to a triangle, except possibly the single edge incident with a unique zero-triangle leaf. The reduced graph has an odd number of distinct triangle counts. The theorem chooses a minimum order and then minimum edge count internally; neither minimality nor parity is assumed. Its existence proof checks that the chosen component has more than two vertices. The stronger theorem `Wowii384b.Kernel.exists_restricted_canonical_failure` shows additionally that the reduced counterexample either has **at most 43 vertices** or has **at least 53 distinct triangle counts**. The final theorem `Wowii384b.Kernel.exists_canonical_failure_le_43` rules out the high-diversity branch by counting finite independent marking trials with probability 63/100. The exact base-53 calculation and monotone two-step tail are in Lean; the final order bound is not conditional on any distinct-count hypothesis. For 7–51 triangle counts, an exact 68-profile binomial table, proved by kernel reduction, is transferred to the actual graph by the ranked degree and independent low-vertex arguments; the case with at most 6 counts and at least 44 vertices is handled separately. The new combined module and its table were also strictly independently replayed. No external computation is trusted by these Lean proofs.

- **Triangle-edge kernel.** If a spanning subgraph retains every edge lying in a triangle, it has the same triangles, the same per-vertex triangle counts, and the same set of counts as the original graph. The file also checks the equivalence between two-domination and omission, and the integer rounding of the target. The file also proves witness and count-set transfer under suitable induced restrictions, union of component witnesses, localization of failure to a component, and a transfer preserving one zero-count leaf. None of these claims automatic connectedness or that every failed component is a counterexample of admissible order. Deleting nontriangle edges need not preserve feasibility of a particular omitted set; omission witnesses transfer upward when edges are added.
- **Simultaneous exchange.** A selected omitted vertex may reenter the retained set while two or more retained vertices that it exclusively owns leave it. Each departing vertex must have a second retained neighbor that survives *all* swaps. If these conditions hold simultaneously, the resulting set is still two-dominating, and its size decreases by at least the number of selected centers.
- **Fixed-size marks.** The mark-count lemma counts the k-subsets that contain a required set and avoid a forbidden set. It also verifies the lower count for specifying one vertex to mark and at most two to leave unmarked. This is a count, not the claimed expected size for a graph.

Lean 4.33.1, Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Every file is standalone.

```sh
lake update
lake exe cache get
lake env lean -j1 -DwarningAsError=true WOWII384bTriangleKernel.lean
lake env lean -j1 -DwarningAsError=true WOWII384bOwnedLowSwap.lean
lake env lean -j1 -DwarningAsError=true WOWII384bMarkCount.lean
```

All three exact Lean files, including the final order-43 reduction, were independently replayed on the pinned versions, with only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [MIT](LICENSE). The work used AI assistance; no priority claim is made.
