<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# WOWII #384b: formalized lemmas for two-domination

[Written on the Wall II #384b](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) asks whether every connected graph on more than two vertices has a two-dominating set of size at most floor(n − t/2), where t counts the distinct numbers of triangles incident to a vertex. Zero is included if realized. An omitted vertex must have two distinct neighbors in the retained set; there is no additional condition on the retained vertices.

**These are supporting lemmas, not a solution or a formal bound on the order of a smallest counterexample.** No external computation is used by the Lean proofs below.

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

All three exact Lean files were independently replayed on the pinned versions, with only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [MIT](LICENSE). The work used AI assistance; no priority claim is made.
