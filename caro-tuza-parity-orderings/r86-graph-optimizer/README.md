# Exact physical graph permutation optimizer

R86 independent formal verification: **14 new modules / 88 new axiom checks**, with 13 reused dependency modules / 104 historical checks. Lean 4.33.1, no Mathlib.

This builds on the component-neighborhood-diversity and finite-automaton results in R84–R85. For a graph with a distinguished cover/modulator and no edges between distinct outside components, the reference algorithm considers every permutation of the cover, all compatible local physical vertex permutations, and combines each component's six-valued cover-neighbor signature (zero, odd, positive even earlier neighbors, and presence of later neighbors). It returns an objective equal to the minimum number of violating vertices among *all* graph vertex permutations, for either Type A or Type B. The graph is encoded by actual distinct tagged vertices and Boolean adjacency functions. The theorem is valid without a neighborhood-diversity bound. The separate refined-label results require the indicated original-type homogeneous adjacency condition.

Principal endpoint: `ComponentOrderCost.full_graph_optimizer` in `FullGraphOptimizer.lean`. This proves existence of an output and a physical globally optimal permutation, without assuming a supplied optimal order, feasible rows, or merge. The executable reference computes the minimum score and retains cover/local witnesses; the merged global permutation itself is an existential mathematical conclusion, not a separately implemented extraction routine.

The finite local enumeration uses factorially many permutations, **not** a verified FPT implementation. The earlier paper-level FPT algorithm (fixed-dimensional ILP, Euler-path support and runtime) is not fully formalized. Neither this reference optimizer nor finite regression tests establish that complexity claim.

Replay: `LEAN_BIN=/path/to/lean ./replay.sh`. Only standard Lean logical axioms occur in endpoint logs. Sources and independently compiled logs are included. See the theorem note for scope.

Problem source: Section 7 of the 32nd Workshop on Cycles and Colourings, https://arxiv.org/abs/2411.10046, and Caro–Tuza, https://doi.org/10.3390/math12233665. Public literature screening is not an assertion of first priority.
