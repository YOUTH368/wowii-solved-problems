# Parity-driven vertex orderings with bounded neighborhood diversity

A parameterized partial answer to the two ordering problems in Section 7 of the 32nd Workshop on Cycles and Colourings. This does **not** settle the unrestricted questions.

Let G be a finite simple graph, and let k be its neighborhood diversity: the smallest number of nonempty twin classes, each a clique or an independent set and with all-or-none adjacency between each pair of classes. For either Type A or Type B, define the defect of an ordering to be the number of vertices failing the respective local ordering condition. The conditions are those in the [complete multipartite special case](../README.md).

**Theorem (parameterized algorithm).** For every such graph, an ordering of minimum Type-A defect and an ordering of minimum Type-B defect can be found in deterministic time $2^{O(k^3)}N^{O(1)}$, where N=|V(G)|. In particular, an ordering of either required type can be recognized and produced in fixed-parameter time when the optimum is zero.

The key observation is that during reverse deletion it is unnecessary to remember the exact number of surviving vertices in each twin class. Five statuses suffice, provided that the automaton accepts a word with the exact total number of occurrences of every class label. The statuses record whether the class is untouched, touched with at least two remaining vertices (even or odd), has exactly one surviving vertex, or is exhausted. From these statuses the predecessor parity, zero-degree condition and no-later-neighbor condition can all be evaluated. This reduces the graph problem to an exact weighted finite-word problem. Prescribed label totals prevent an inconsistent choice of the boundary status.

## Mathematical verification and complexity boundary

The [formal package](formal/README.md) includes 11 exact Lean modules and 67 independently replayed named checkpoints. The main actual-graph theorem is `literal_complete_order_cost_iff_support_ILP` in [ParitySupportILP.lean](formal/source/ParitySupportILP.lean): exact attainable defect is equivalent to feasibility of an integer multiplicity vector on a connected transition support, satisfying explicit balance, label-total and cost equations. The directed Euler trail theorem is proved within this source closure. The finite transition set cardinality has an explicit bound depending on k only.

The mathematical reduction is kernel-checked. The fixed-parameter time assertion uses standard external integer programming and the explicit-alphabet Parikh-membership theorem of To (2010); neither their solver implementations nor their running time have been formalized in this package. The proof does not assert the existence of a polynomial-time algorithm without the parameter bound, and it does not count all optimal orders.

See [proof and references](PROOF.md). The previously known bipartite graph results and the standard automata/integer programming method are expressly credited. The five-state graph-specific reduction and the exact-cost equivalence are the candidate contribution. The research used AI assistance and independent automated replay; no human peer review or universal claim of original priority is implied.

Lean source: MIT ([license](LICENSE-MIT)). Proof and prose: CC BY 4.0 ([license](https://creativecommons.org/licenses/by/4.0/)).
