# Canonical active pools and actual sparse mono/mixed rainbow blocks

10 new modules / 76 independently strict replayed checkpoints; 405 inherited modules / 2269 inherited endpoints.

Included modules have strict author and independent Lean replays with byte-identical source, object and log files and only standard axioms.

## Original direction pools

ActivePairPools and ActivePoolActual classify the original consecutive-direction pairs by the number of left-layer labels selected (zero, one or two). For a balanced active set of even cardinality, the zero-score and two-score pools have the same size, and the mixed pool has even size. Their original direction sets partition the active directions. For odd k≥3 the actual winding C6 absorber can first be reserved, after which the residual active pools satisfy exactly these same balance conditions. No compressed/reindexed label changes its original cyclic direction.

## Actual sparse monochromatic pairing

MonoActualBlock constructs a genuine four-point support {0,a,a+b+1,b} in ZMod(4k+1) from two different original adjacent pairs with lower lengths a,b. Its two color-specific matchings use exactly {a,a+1} and {b,b+1}, share the same support, and have injective endpoints. MonoPoolInventory verifies that a bijection from the all-left pool to the all-right pool yields an injective global four-label inventory with exact color and coverage. In particular the signed edge inventories of different blocks are disjoint.

MonoPoolSparse gives an actual choice of that bijection. Under (4k+1)·8^r < r!, the resulting family has exact four-point supports, and for every nonzero signed difference its active-block count is at most 8r+7 (small-pool case), or at most r (large-pool case). The latter follows from the checked finite permutation lemma controlling the two diagonals and uniqueness of original folded signed edge directions.

## Actual mixed family

MixedFamilyIndex and MixedFamilyLabels index the retained C8 groups, the two C4 repairs replacing every invalid C8, and the optional remaining mixed two-pair C4 tail. They prove injective original label inventory, exact pool coverage and color membership, as well as the exact slot cardinality.

MixedFamilyMatching supplies the actual color-specific endpoint matchings, support equality and support cardinalities (eight for retained C8, four for repaired or tail C4), and verifies each actual modular edge. MixedFamilyBudget chooses the grouping and validity flags simultaneously under the finite factorial and pool-size conditions; the small pool or retained-group/repair counting alternatives imply a uniform count of active mixed tags at most 4r+3 for a nonzero signed difference. This remains a local construction; simultaneous disjoint translations are not assumed.

## Deterministic reserve repair

ReserveRepair proves a finite placement lemma: a new support containing at most eight points has at most 64i forbidden reserve translations after i such supports have been placed. It constructs pairwise disjoint translates when the candidate-reserve sizes exceed this budget, and combines these with already placed blocks when the reserve region is disjoint from their used points. It also extracts disjoint translates from sufficiently many contained translates of a fixed support by the same deterministic bound. These are conditional finite reserve lemmas, not a claim that a suitable reserve exists for every input.

## Scope

The results are finite deterministic constructions and finite counting bounds. They do not by themselves prove a global matching or packing theorem, and no external probabilistic theorem is added as a Lean axiom.
