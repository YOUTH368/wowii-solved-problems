# R87 exact directed count-flow witness reduction

These files address the main algorithmic proof gap in R84's Caro–Tuza parity-ordering result for per-component bounded neighborhood diversity after a small modulator. The new results are not a new graph parameter family, nor a solution of the unrestricted Type-A/B conjecture. The previous mathematical theorem is retained; more of its fixed-parameter algorithm's correctness is now formally established.

## 1. Directed multigraph Euler theorem (DirectedEuler.lean, 15 endpoints)

A directed multigraph is an actual finite list of edge occurrences of arbitrary type E and source/target functions to V. It can contain loops, multiple copies of the same edge, or distinct parallel edge types. An inductive Walk src dst s t es means this particular ordered edge list is a directed walk from s to t. The theorem `euler_iff` is an iff with no external Euler theorem premise:

* there exists a permutation of the actual input multiset that forms such a walk;
* for every vertex, outgoing count minus incoming count equals delta_s−delta_t, and the edge support is weakly connected from s.

The precise connectivity predicate `SupportConnected` says every vertex set containing s and closed under crossing an edge in either direction contains all edge endpoints. The theorem `connected_iff_reachable` proves equivalence with inductively defined undirected edge reachability from s. Isolated vertices not on the edge support are immaterial; a nonempty edge support disconnected from s is correctly excluded. Empty edge lists, s=t, loops and nonzero source-target imbalance are included.

Proof: the maximalTrail lemma consumes unused outgoing occurrences, leaving a terminal vertex with no outgoing occurrence in the residual list. The balance identity for walks implies that terminal is the required t under the source-target imbalance equations, and the residual is balanced. If residual arcs remain, weak connectivity and balanced residual degrees force an unused outgoing arc incident to a vertex on the current walk. A maximal closed trail in the residual from that vertex can therefore be spliced into the original walk. The exact input permutation is preserved, and the number of unused arcs strictly decreases. Induction completes an actual walk traversing every occurrence once. Every inference, including the converse balance and connectivity necessity, is Lean-verified. This is existential constructive-by-splicing reasoning, not a separately exported efficient Euler traversal implementation.

## 2. Exact linear count constraints (CountFlow.lean, 11 endpoints)

For a supplied **distinct** finite list of edge types and a nonnegative integer count function x, expandCounts constructs the actual multigraph by replicating each edge precisely x_e times. The list contains exactly the intended multiplicities. The strictly positive support list has identical edge membership to the expanded multigraph. Exact weighted cost, label occurrence counts and balance sums are computed using the corresponding linear expressions in x. These are preserved under list permutation.

The endpoint `countFlow_iff` proves that linear degree balance, positive support connectivity, exact label counts and weighted objective are jointly equivalent to a genuine ordered directed walk with the requested per-edge counts (zero outside the enumerated list), label emissions, and exact cost.

## 3. Support enumeration (SupportEnumeration.lean, 11 endpoints)

The positive-support search enumerates every sublist of the distinct finite edge-type list; there are exactly 2^|types| entries, no duplicates. For each candidate support P, impose positive count x_e≥1 on P and x_e=0 on the other enumerated variables. Connectivity is checked on P alone, independent of the numerical integer counts. The theorem `supportFlow_exists_iff` is an iff between a feasible integer count assignment on some enumerated support and a genuine directed walk using only the allowed edge types with precisely the requested label multiplicities and cost. The variable bound is explicit: each x_e is at most the specified count for its emitted label. Thus there is no issue of extraneous infinitely large count assignments.

## 4. Finite linear constraints (FiniteConstraints.lean, 6 endpoints)

For supplied finite lists enumerating all arc endpoints and labels, with the source and target in the state list and zero requested multiplicity outside the label list, it suffices to impose state balance and emission-count equations only on those finite lists. Equations outside them are automatically zero. The endpoint `finiteSupportFlow_exists_iff` gives the exact finite-equation existence equivalence with an actual directed walk. No implicit infinite system of linear constraints remains.

## 5. Verification and scope

All four new generic modules, 43 printed axiom checkpoints, passed strict Lean 4.33.1 (-j1 -DElab.async=false -DwarningAsError=true), with no axioms or only propext, Classical.choice, Quot.sound. Independent neutral replay is performed separately. No sorry, admit, native_decide or unsafe. The standard fixed-dimensional integer programming feasibility/optimization theorem (Lenstra 1983, DOI 10.1287/moor.8.4.538) remains a cited external theorem, not re-proved or implemented. These modules verify the mathematical equivalence of the finite support and ILP count constraints, with exact path witness semantics; they do not establish runtime/complexity of an executable ILP solver, enumerate a specific parity automaton's arcs (separate application modules), or claim an efficient executable Euler algorithm.

Corroboration: directed_euler_test.py compared the degree/weak-support criterion against exhaustive memoized trail search on 18,018 source-target combinations of 3-vertex directed multigraphs with at most five arcs, plus 2,033 randomized source-target combinations with loops, distinct parallel edge types, repeated edge counts, label counts and weighted cost. All 20,051 passed. The finite tests are not substitutes for the general Lean proof.
