# Complete finite sparse block family, reserve existence, and weighted near-perfect interfaces

15 new modules / 84 independently strict replayed checkpoints; 415 inherited modules / 2345 inherited endpoints.

The original modules included here have strict author and independent Lean replays with byte-identical source, object and log files, and only standard axioms. The separately attributed external near-perfect hypergraph theorem is a replayed dependency, not an original theorem of this project or an additional axiom.

## Arbitrary balanced original direction sets

Let k≥2, n=4k+1, and choose any size-k subset S of the reduced directions 1,…,2k, indexed by Fin(2k). Given an integer r with n·256^r < r!, the unified finite block family has the following verified properties.

- The actual C4/C8 mono/mixed blocks, with a single C6 absorber when k is odd, jointly cover every original direction exactly once, with the prescribed two colors. Matching endpoints in each color are injective within each block; both colors have exactly the same local support and every edge has its stated modular direction.
- Supports have positive cardinalities at most eight. For any nonzero modular difference, at most 12r+11 blocks have that difference between support points.
- Exactly k slots occur across one color, and the total support cardinality counted over all tags is 2k.

UnifiedBlockData proves exact disjoint-inventory joining and additive active difference counts. UnifiedLocalPieces constructs the actual mono, mixed and odd block data from the preceding local proofs. SparseBlockFamily gives the combined result for every such S, not merely a selected family of connection sets. SparseFamilyBridge proves the slot count, exact total support and exact literal left layer after casting reduced labels to ZMod n. An actual A-perfect translated placement consequently produces the requested equal-support key via the established graph transfer; placement existence remains a separate hypothesis at this point.

SparseFamilyDegrees verifies the resulting deterministic translated-hypergraph degree data: each tag has degree n, each point has degree 2k, tag–point codegrees are at most 8, and distinct point–point codegrees are at most 96r+88. The translation occurrences retain their indexing throughout, including when geometric supports coincide.

## Reserve and deterministic completion

ReserveMoment and ReserveTail formalize the finite product-indicator argument and exponential lower tail for disjoint candidate translates. ReserveExistence combines these estimates with the reserve-size bound via a finite union bound. ReserveBernoulliAdapter instantiates the independent Bernoulli measure at p=1/128 and establishes the corresponding sufficiently-large-order reserve existence when the number of tags is at most the group order and all supports have cardinality at most eight. ReserveCompletion combines an already placed family outside the reserve and a sufficiently small remaining family with enough contained translates per support. These are verified reserve and completion components, not a claim that a near-perfect packing already exists in every required residual instance.

## Rational weighted and uniform hypergraph interfaces

RationalMultiedges clears rational denominators, realizes rational nonnegative weights by actual repeated edge occurrences with exact degree and codegree scaling, and projects a matching to its original edge inventory. RationalNearPerfect applies the independently replayed, externally attributed LinearHadwiger near-perfect theorem to this rational realization under the weighted theorem's explicit hypotheses.

NinePoolPadding enumerates the nine dummy pools and exact one- and two-point configuration counts. RationalPadding adds rank-nine padding with explicit rational weights and exact old-point and dummy-point degrees and bounds for pair codegrees. DummyCompletion supplies extra weighted dummy edges to equalize degrees, preserving original-point degree/codegree and explicitly tracking the mixed and dummy codegree bounds. These constructions are original supporting interfaces, not a replacement for the cited near-perfect theorem.

## Remaining scope

This round closes the finite local block and degree inventory, the independent reserve component, and the rational/padded matching machinery. It does not yet combine every required extraction and asymptotic inequality into a single unconditional A-perfect placement theorem or a universal Extended Petersen graph coloring theorem. The vendor sources, patch, licenses and replay are kept separate from the original module/checkpoint count.

## Checked external proof dependency

The source-only [LinearHadwiger near-perfect matching port](../vendor-linearhadwiger-near-perfect) by Sergey Norin and Raphael Steiner is pinned to the upstream commit and Apache-2.0 license. The compatibility patch is applied locally during replay; no external axiom is used. The third-party library is independently replayed and excluded from the original module/checkpoint counts.
