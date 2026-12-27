# Exact finite-state local acceptance and min-plus witness optimization

This supplement advances the R84 paper-level fixed-parameter theorem for Type-A/B parity ordering under component neighborhood diversity. The unrestricted workshop questions are not asserted solved. AI assistance used; code and tests MIT, mathematical documentation CC BY 4.0, see parent licenses.

The core new modules establish two separate exact bridges:

- **Physical local order**: given a duplicate-free finite list of physical vertices, a homogeneous supplied label adjacency relation and exact adjacency label lists, the prescribed typed-word multiplicities are equivalent to a physical permutation. A finite-state trace (states indexed by finite labels, six flag codes per label) with exact multiplicities and cover profile is equivalent to a physical permutation with its numerical cost and ordered profile; the actual cover vertex order follows under the stated singleton/injectivity hypotheses.
- **Optimization over supplied local rows**: an executable prune/expand dynamic program retains minimum-cost representatives per signature and real witness data. The optimizer returns none exactly when no exhaustive choice exists; otherwise it returns a genuine one-entry-per-row optimum over all such choices including an arbitrary signature-dependent final charge. The six-state signature encoding proves a 6^k bound on the number of retained entries when each row contains k-vectors and the initial table is unique.

These are exact Lean endpoints, not merely tests. The finite graph-to-partition construction, full ILP encoding/reconstruction, runtime complexity and complete graph-wide integration remain paper-level as in R84. List-based pruning used here proves state-count and semantics, not an optimized running-time implementation. Existing three R84 automaton modules are copied unchanged only as replay dependencies (19 inherited checks). Use Lean 4.33.1; run bash replay.sh. No Mathlib dependencies.
