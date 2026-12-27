# R87: actual one-unit normalization and finite composite certificates

## Mathematical result

Write PairDecomp(k,a,b) for the existence of two bijective cyclic vertex enumerations on Z/(4k+1), with disjoint actual unordered cycle edge sets and union exactly the edge cover of the two generators. Define OneUnitAt(k) to require such a decomposition of every pair with nonzero, distinct, non-opposite generators and at least one unit generator. Define NormalizedNonunitAt(k) to require a decomposition for every nonzero nonunit generator a paired with 1.

The strict formal theorem one_unit_from_normalized proves NormalizedNonunitAt(k) implies OneUnitAt(k), for arbitrary k. It is a direct exact graph-level normalization, no BFM axiom. When both generators are units, their pure cyclic orbits are already Hamilton cycles. Otherwise multiply generators by the inverse of the unit direction, reducing to (a,1), then multiply both cycle enumerations by the original unit to recover the exact original edge cover. Replacing a generator by its negative and exchanging the generators do not change the existence result.

The strict theorem pair_cycles_keyed_of_decomposition applies the odd-cardinality common-translation argument to an actual PairDecomp, with no full BFM premise. The specialized pair_cycles_keyed_one_unit uses OneUnitAt(k) instead. This is the graph-level interface for the new unit-rich layer partition strategy.

For prime powers n=4k+1=p^r, r>0, actual connectivity of a doubleLoop implies at least one generator is a unit. Otherwise both generators' integer representatives are divisible by p; actual graph walks cannot change residue modulo p, contrary to connectivity. The proof uses the ring homomorphism ZMod n -> ZMod p, not an assumed gcd criterion. Degree four of the actual graph at zero also forces each generator nonzero and the two generators distinct and non-opposite, by an explicit neighbor cardinal bound. Thus the reusable strict theorem bfm_prime_pow_from_one_unit proves OneUnitAt(k) implies the full actual BFMAt(k) interface at prime powers.

## Actual unconditional finite certificates

Two composite orders have strict finite source-level certificates:

- n=21, k=5: normalized nonunit positive directions are 3,6,7,9. The four actual pairs (3,1),(6,1),(7,1),(9,1) are checked by explicit 21-vertex cycle enumerations and kernel decide. Negation covers each remaining nonunit direction. The theorem oneUnit21 : OneUnitAt 5 is unconditional. This order has prime divisor 3 and is therefore outside the R86 ≥5 prime-divisor class. It does not prove full BFMAt 5: some gcd-compatible pairs have no unit direction.
- n=25, k=6: normalized nonunit positive directions are 5,10. Both corresponding 25-vertex cycle-enumeration pairs are verified with kernel decide. Negation and unit multiplication cover all one-unit pairs; necessity over the prime power proves bfm25 : BFMAt 6 unconditionally. The earlier even-family signed graph corollaries can thus be instantiated at 25 without citing an external decomposition as a Lean hypothesis.

The finite witnesses were constructed by an independent implementation of the known Bermond–Favaron–Mahéo odd one-unit row-extension construction. The source-level Lean verification is independent of that algorithm: the explicit lists are treated as candidate vertex enumerations, and the kernel checks bijectivity of both cyclic functions, disjointness, and exact union with the two actual orbit edge sets. No native_decide or external verification claim is used for these endpoints. The general BFM result and its one-unit restriction remain unproved in Lean for arbitrary orders; finite certificates establish only their stated moduli.

The small-order graph results may already be covered by historical small-order classifications or the prior published BFM theorem. The contribution is the explicit exact finite Lean graph decomposition chain and the natural layer-specific unit-pairing extension. No new historical-priority claim is made from the small moduli themselves.

References: Horák–Rosa (2005), DOI 10.1016/j.disc.2005.03.023; Bermond–Favaron–Mahéo (1989), DOI 10.1016/0095-8956(89)90040-3. R86 paper-level graph bridge and its exact alternating-key scope are unchanged.
