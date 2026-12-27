# R88 embedded executable exact optimizer

Seven earlier R88 modules and this final sequence close actual witness extraction
between the finite count flow oracle and the global tagged graph.

- GlobalProfileBridge (3 checks): component flags agree exactly with cover-cut profile.
- ScopedEmbeddingBridge (5 checks): physical row objective and signature agree with tagged
  graph entry under the explicit scoped adjacency and cover hypotheses.
- EmbeddedLocalRows (4 checks): list permutation lifting, map injectivity, extracted local
  witness is a real tagged option; reverse correspondence under injectivity.
- EmbeddedReferenceTable (3 checks): executable typed physical table transports to actual
  global DP entries; membership/subset unconditional under valid component, profile
  dominance conditional on complete count oracle.
- EmbeddedGlobalOptimizer (3 checks): a family of heterogeneous local components with
  their finite labels, actual graph adjacency, exact vertex coverage, embedding, and
  cover-order pullback is a valid provider for FastGraphDP. typedGlobalOrder_correct
  proves an actual returned global vertex permutation attains the minimum over every
  physical graph order. typedReferenceOrder_correct specializes to the exhaustive
  bounded count oracle, removing the positive solver completeness premise.

Only standard Lean axioms are used. It does not construct the decomposition from
the raw graph by executable ND or modulator detection, which remain separate paper
arguments; it requires explicit TypedComponent.Valid data and every represented
component ID. The reference exhaustive integer-count search is not an efficient
fixed-parameter implementation. An efficient external oracle must be complete, and
a checked accepted certificate alone does not establish that no better candidate
exists. No new Lean runtime claim.

Exact sources and author logs accompany the proof files. No external communication
or repository writes were made by this reviewer.
