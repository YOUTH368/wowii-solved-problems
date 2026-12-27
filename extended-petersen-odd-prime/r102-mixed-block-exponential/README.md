# Mixed block switch bits and the exact mod-three obstruction

8 new modules / 43 strict independently replayed endpoints; 205 inherited modules / 1102 inherited endpoints from pinned adjacent packages.

Let n=4k+1, B=floor(n/64), and δ=1 if 3|n, else 0.

**CompositeMixedGraphCount.mixed_graph_count** constructs exactly 2^(2B−δ floor((B+1)/3)) distinct literal connection sets with optimal chromatic index 2k+1, for every k≥32, with no BFMAt or density assumption. If 3∤n the 2B high-rank bits can switch independently, doubling the previous binary exponent. If 3|n, precise bad blocks j≡1 mod3 retain common bits.

**CompositeMixedBlockBits.mixed_block_iff** proves exact local two-layer gcd criterion, not a necessary criterion for graph edge-colorability. **CompositeMixedMaskComplete.mixedMasks_mem_iff** proves all allowed masks are represented, with exact cardinality. The graph conclusion uses the earlier unconditional R101 Hamilton pair proof and actual even/odd rainbow assembly.

Two consecutive ranks with equal bits produce folded lengths differing 2. Unequal bits produce differences 1 and 3 on the two layers, so common prime three is the only obstruction for this fixed pairing. High-band masked bits remain admissible in both key constructions, and the literal family map is injective.

Independent finite regression: 2,016 arithmetic moduli, exhaustive small masks; 16 full graph constructions, 2,952 perfect factors, 1,765,160 exact edges, 1,462 pair blocks including 251 both-nonunit. At n=945, all nine good mixed blocks switch individually while five bad blocks retain common bits.

Scope: the exact count concerns this exhibited literal connection-set family, not all valid graphs or nonisomorphic types. A failed local pair can still have another coloring. Classical BFM and earlier Horák–Rosa work are credited; arbitrary connection-set EPG conjecture remains open. Machine checking is not human peer review. See scope note.

Replay with pinned adjacent packages and Mathlib; set LEAN_BIN/MATHLIB_PACKAGES then run ./replay.sh.
