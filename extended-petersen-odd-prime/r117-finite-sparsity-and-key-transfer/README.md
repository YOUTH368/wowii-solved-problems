# Actual equal-support key transfer and finite rainbow-block estimates

18 new modules / 93 independently strict replayed checkpoints; 371 inherited modules / 2085 inherited endpoints.

All included modules have strict author and independent Lean replays with identical source, object and log bytes and only standard axioms.

## Actual graph transfer with arbitrary equal-support matchings

For n=4k+1, the key is two matchings on the same set of 2k vertices of ZMod n, using respectively the two complementary sets of reduced positive directions 1,…,2k, each direction exactly once. The matchings need not form one connected alternating cycle.

ActualMatchingKey defines the actual key, verifies the two reduced layer sets and their sizes, and transfers the supplied key to a factorization using the previously established keyed layer decompositions. UniversalKeyModuli closes the following four graph implications, **conditional on an actual key for the specified layer set**:

- prime modulus n;
- at most four distinct prime factors of n, all at least 5;
- at most three distinct prime factors, with at most floor(k/2) directions divisible by 3 in each layer when 3 divides n;
- n=3q for prime q≥7, with no additional population cap.

In each case the actual extended Petersen graph has chromatic index 2k+1. KeyFromBlocks assembles a supplied finite family of pairwise disjoint colored blocks into an actual equal-support key; there is no connectivity assumption on their union.

## Finite block estimates

The mixed-eight modules verify the signed cyclic eight-step pattern with role order A,C,B,D,C,A,D,B. Every proper cyclic window has an unmatched role, permitting isolated-variable counting; closure and the equivalence of proper-window nonvanishing with injective partial-sum vertices are formalized. FiniteSparsity and PermutationExposure prove finite conditional counting and sparse-event bounds using explicit factorial inequalities. MonoPairExposure verifies the corresponding two diagonal candidates for monochromatic adjacent-pair groups. MixedBlockExposure applies the finite permutation counting to mixed eight-step windows. FactorialBudget supplies a sufficient explicit, deliberately large threshold for the finite factorial estimate; this is **not** an asymptotic hypergraph matching threshold.

The odd-absorber modules select the top adjacent pair and two companions from an arbitrary balanced split when k is odd and k≥3. They construct an actual simple alternating C6 in ZMod(4k+1), verify the signed arithmetic and order, and return equal-support matching endpoints with the six specified directions. The theorem is a local construction, not a claim that all residual blocks can be packed simultaneously.

## Scope

The finite components are useful toward a structural key-existence route. This package neither assumes a probabilistic matching theorem as a Lean axiom nor proves arbitrary-layer key existence, an eventual universal coloring theorem, or a new global asymptotic result. All actual graph conclusions above require a supplied key; disjoint placement of a full block family remains a separate issue.
