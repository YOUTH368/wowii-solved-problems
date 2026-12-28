# General multi-quartet families: quadratic packing and exact 6^m count

9 new modules / 61 independently strict replayed checkpoints; 346 inherited modules / 1929 inherited endpoints.

R114 formalizes the general-m mathematical construction recorded in R113, not just its one-quartet instance. It also isolates two reusable equal-support transfer lemmas. The unrestricted EPG Class-1 conjecture remains open.

## Actual Class-1 family for arbitrary admissible m

Take even k=2h and n=4k+1=8h+1, with integers h,m≥0 satisfying

  1 ≤ m,    3m+1 ≤ h,    4m(m+1)+1 ≤ 4h.

Remove consecutive quartets of lengths {4i+2,4i+3,4i+4,4i+5}, for i=0,…,m−1, and reserve two closing directions 1 and K=k−2m. Build the main alternating cycle with K anchors and K−1 regular middle vertices, and use the last midpoint to close it. The core covers every non-quartet reduced direction exactly once. Each quartet has six independent choices for assigning two of its four directions to the first matching and the other two to the second matching.

The actual quartet support intervals are translated by K+1+4i(i+1), with local vertex offsets in [0,8i+7]. The quadratic packing condition ensures all quartet supports are pairwise disjoint and avoid the low and high core vertex bands. Consequently the chosen two rainbow matchings have exactly the same support, with a main alternating cycle and m separate four-cycles. All scalar injectivity, support separation, global length surjectivity and wrapped edge differences are proved, including the permutation successors and local quartet choice recovery. IntegerSlotTransfer then transports the scalar certificate through the previously checked equal-support graph theorem.

At n=3q, q≥7 prime, MultiQuartetActual.multi_semiprime_factors and multi_semiprime_class1 prove the actual factorization into 2k+1 perfect matchings and the precise chromatic index, for every choice c:Fin m→Fin 6.

MultiQuartetFamily.multiFamily_card proves the literal number of distinct first-layer sets is exactly 6^m. The count only needs 1≤m and 3m+1≤h, because it depends on intersection with each disjoint length quartet, not on vertex placement. Under all the above quadratic inequalities every member is Class-1, by multiFamily_class1. The result counts literal connection sets; it is not a claim of pairwise nonisomorphic EPGs, novelty relative to every previous connection-set family, or that no connected key can realize these sets.

As an additional independent diagnostic, R113's existing regression tested the general construction for 40,616 multicycle keys and 20,107,932 edges (all masks for m≤2, sampled larger m); R114 now supplies the missing complete general theorem.

## Reusable transfer principles

RainbowBlockUnion combines arbitrary indexed disjoint support blocks, each with injective endpoints and two matchings on the same support. Its global support equality and injectivity require no ordering of edge slots. RainbowBlockTransfer reindexes an arbitrary finite slot type of cardinal k, and constructs actual semiprime EPG factors directly from a family of disjoint rainbow blocks with full global direction coverage.

IntegerSlotTransfer provides an integer-coordinate certificate interface for arbitrary successor permutations (not necessarily a single cycle). Valid modular vertex labels, exact direction coverage and actual left/right cyclic differences suffice for the actual graph theorem. The new multi-quartet family is an application; no unsupported graph or key existence premise is hidden.

## Scope

The packing bound here is quadratic in m; no linear packing improvement is included. These general families are sufficient constructions, not a proof for arbitrary balanced connection sets or arbitrary moduli.
