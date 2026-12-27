# Actual odd cyclic Hamilton decomposition and unconditional whole-block EPG families

30 new modules / 183 strict independently replayed endpoints; 175 inherited modules / 919 inherited endpoints from pinned adjacent packages. All source/object/log comparisons exact; only standard logical axioms.

**CompositeOddBFMActual.odd_connected_actual** supplies two actual disjoint Hamilton cyclic enumerations covering the two orbit edge sets of any connected double-loop Cayley graph of odd order n≥3 with distinct nonzero, nonopposite directions.

**CompositeOddBFMActual.bfm_actual** proves the previous BFMAt interface at every n=4k+1, k>0. **whole_block_actual** therefore constructs exactly 2^floor(n/64) distinct literal Class-1 extended Petersen graph connection sets for every k≥32, without an external BFMAt assumption, prime-support restriction or totient threshold. **whole_default_actual** proves the actual default odd/even folded partition at all k≥2.

The formal construction combines arbitrary-odd-order one-unit pairs, mixed-seam one-row bases (including separately tagged parallel copies), generic circular interval snake expansion, and an explicit zero-twist Cartesian 3×3 base lifted in both dimensions. Actual grid coordinates and tag incidence give exact disjoint orbit coverage, and the R100 graph assembly supplies perfect matching factors.

This is the odd cyclic specialization of the established classical BFM 1989 theorem (DOI 10.1016/0095-8956(89)90040-3), not claimed as a new classical mathematical theorem. The earlier conditional EPG family now has a fully internal Lean proof. No claim that every arbitrary connection set works, nor that the literal sets represent distinct graph isomorphism types. Prior Horák–Rosa balanced prime work is acknowledged. No independent human peer review claim.

Regression evidence: 2,985 consecutive both-nonunit and 3,762 general connected pairs (5,483,754 exact edges, 423 zero twists), and 22 full EPG graphs with 3,232 factors and 1,802,044 exact edges. Includes below-half totient density n=105,165,945. These are supplementary finite checks, not substitutes for the formal proof.

See scope note for exact construction, formal hypotheses and prior art. Replay with pinned adjacent packages and Mathlib; set LEAN_BIN and MATHLIB_PACKAGES then run ./replay.sh.
