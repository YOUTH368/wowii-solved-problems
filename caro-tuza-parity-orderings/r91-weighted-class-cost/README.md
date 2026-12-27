# Weighted parity ordering: exact per-class optimization helpers

3 new Lean modules / 19 independently checked declarations; 93 inherited modules / 556 prior declarations in adjacent R88–R90 packages. Exact new source, strict author and independent compiled-object and log hashes match.

## Mathematical extension (paper-level theorem and verified local lemmas)

For arbitrary nonnegative integral vertex weights in binary, the equal-label automaton reduction in the previous unweighted optimizer can minimize total weight of violating vertices, without adding the number of distinct weights as a parameter. If q positions of a refined neighborhood type violate the Type-A or Type-B order condition, assign the q lightest distinct vertices of that type to those positions. The minimum weight is the sum of the q smallest weights. This cost is a discrete convex prefix-sum function, represented exactly at feasible integer counts by the maximum of its supporting affine lines. An ILP can introduce one extra integer variable per outside label and one inequality per vertex; the number of variables remains bounded by the structural parameters k,t. Cover-vertex weights are charged directly in the six-state-signature min-plus aggregation. Together with Lenstra's fixed-dimensional integer-programming theorem and existing modulator recognition, this gives a paper-level FPT weighted optimization and reconstruction theorem (not an implementation of Lenstra in Lean).

The actual formal bridge:
- WeightEpigraph.prefix_epigraph and sorted_prefix_minimum: exact supporting-line epigraph and least q-element sublist cost.
- WeightedSlotAssignment.weightedSlots_minimum: physical permutation assignment attaining that cost for the fixed violation flag pattern.
- WeightedFlowClass.badCount_linear and weightedFlowClass_exact: per-label violation count is a linear form of transition multiplicities; exact existence of the physical assignment with weight at most z is equivalent to the supporting inequalities, given a trace that really has the supplied counts and a sorted nonnegative list of distinct physical vertices.

No full weighted graph optimizer or weighted DP implementation is claimed formally checked. The unweighted end-to-end reference optimizer remains in R90 and uses exhaustive count enumeration, not a Lean-proven FPT runtime. The unrestricted polynomial Type-A/B ordering question is not solved. Independent finite tests compare the weighted epigraph and selections (7,554 cases) and a graph-level weighted label-word plus signature reduction against brute original vertex orders (250 cases). Tests are corroboration, not proof.

## Provenance
The Type-A/Type-B problem is Caro–Tuza (Mathematics 12 (2024), 3665, DOI 10.3390/math12233665) and the 2024 Workshop on Cycles and Colourings §7, arXiv:2411.10046. Related prescribed-parity acyclic orientations: arXiv:1410.1653, 2504.20935, 2603.09475. The finite forbidden-suborder pattern problem (arXiv:2608.30667) is related, but parity of all predecessors is not induced-suborder hereditary. Lenstra fixed-dimensional ILP, Lampis neighborhood diversity and standard Euler traversal are established tools. Targeted literature search through Dec. 27, 2026 found no exact same weighted structural optimization result; this is not an absolute priority claim. AI-assisted proof development and independent AI Lean replay do not constitute human peer review.

Use Lean 4.33.1; checkout with adjacent R88/R89/R90 packages and run ./replay.sh. 
