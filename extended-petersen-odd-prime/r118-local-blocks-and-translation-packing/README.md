# Actual translated-support packing interface and local block decompositions

16 new modules / 91 independently strict replayed checkpoints; 389 inherited modules / 2178 inherited endpoints.

All included modules have strict author and independent Lean replays with byte-identical source, object and log files and only standard axioms.

## Deterministic translation counting and graph construction

Take a finite additive commutative group G and a finite family of support sets U_t, indexed by distinct tags t. The edge occurrences of the auxiliary translated-support hypergraph are indexed by (t,g), where g runs through G; their point part is g+U_t. Occurrences retain their tags and translations, including when geometric supports coincide.

TranslationDegrees verifies:

- each tag has degree |G|;
- each point has degree equal to the sum of the support cardinalities;
- a tag and point have codegree |U_t|;
- if every support has at most M elements, the codegree of two points is at most M times the number of original supports containing their difference.

TranslationPacking proves equivalence of an actual A-perfect packing (exactly one occurrence per tag, with pairwise disjoint point parts) and disjoint placements represented by a translation function. TranslationKey preserves every colored edge orbit under these translations, transfers the resulting disjoint local matchings to an actual common-support key, and proves Class-1 edge coloring for the four R117 modulus conditions. The latter is **conditional on the supplied local data and actual A-perfect packing**, not on probabilistic hypotheses alone.

## Odd local direction decomposition

OddAbsorberResidual and OddResidualActual preserve the original reduced directions and color assignment after reserving the three adjacent pairs used by the odd C6 absorber. The residual pair pool is even and balanced. OddResidualBlocks constructs actual alternating C4 matching data for the paired residual directions and verifies exact direction inventories. OddLocalDecomposition gives the simultaneous local decomposition for every odd k≥3 and every balanced partition: the C6 and C4 direction sets partition all 2k labels, with injective endpoint maps and common matching support in each block. The theorem does not assert that all those supports have pairwise disjoint translates.

## Mixed C8 blocks, exact repair, and finite budgets

MixedEightActualBlock and MixedEightInventory lift the signed eight-step pattern to actual modular matching data whenever the partial sums are distinct; all eight lengths and their color assignments are checked. MixedPairRepair, MixedRepairInventory and MixedRepairCertificate replace any invalid mixed eight-step block by two genuine C4 blocks. The replacement retains exactly the original colored direction inventory and provides actual local matchings, so a failed long block need not discard directions.

MixedPoolGrouping verifies a finite indexed partition of an even mixed-pair pool into groups of four and an optional two-pair tail; it applies the checked permutation bound to the groups. MixedPoolQuality proves that under the stated finite factorial and pool-size hypotheses one permutation simultaneously leaves fewer than r invalid C8 groups and fewer than r valid C8 groups with any fixed nonzero signed support difference. DifferenceBudget proves the classification of nonzero differences in the mono-pair four-point support into signed edge directions and diagonals, the two-block replacement budget, and the finite aggregate active-tag bound 12r+11 under its stated per-pool cover/count assumptions. MonoDifferenceInventory additionally proves that disjoint reduced-direction inventories imply a fixed signed edge target occurs in at most one mono block, so a diagonal-active count below r bounds the total mono-active count by r. Thus point-pair codegree is at most 96r+88 under those assumptions for supports of size at most eight.

## Scope

This package contains no probabilistic hypergraph matching theorem as a Lean axiom and no proof of universal or eventual arbitrary-layer key existence. It establishes deterministic counting, actual local blocks, replacement and direction-cover interfaces, and the conditional passage from a genuinely A-perfect packing to a graph coloring. Proving that suitable disjoint placements exist for all sufficiently large orders is a separate step.
