# Every eligible odd modulus: whole-pair switch construction (conditional Lean, BFM paper theorem)

Let n=4k+1. In the default odd/even folded length partition, each rank i=1,…,k represents the two complementary lengths 2i−1 and 2i. Pair the ranks from the top: {k−2j−1,k−2j}, j=0,…,floor(k/2)−1. If k is odd, leave rank1 as a singleton. Independently switch a selected whole pair of ranks in the high band iff j<floor(k/16). There are exactly 2^floor(k/16)=2^floor(n/64) distinct literal connection sets under this construction.

## Why the graph theorem follows

A whole-rank-pair switch exchanges two lengths between sides but preserves their parity within each block, so the two folded lengths in each resulting side block differ exactly 2. Hence gcd(n,a,b)=1 since n is odd. Distinct positive folded a,b give a simple connected four-regular Cayley graph on the cyclic group. The classical theorem of Bermond–Favaron–Mahéo (1989), DOI 10.1016/0095-8956(89)90040-3, decomposes this graph into two Hamilton cycles. A common translation and relabelling of the two cycles place the prescribed key edges in distinct cycles; the earlier checked key-translation lemma proves this exact statement. Separate blocks partition the layers, so the cycles have disjoint edge sets and exact layer edge coverage. In odd k the leftover rank1 is not switched and supplies unit length 1/2 in the two sides, each giving its own Hamilton cycle.

Every switched rank is high: 7k<8i≤8k. The earlier even/odd explicit signed-key lemmas imply valid injective rainbow key for k≥32. Applying the actual cyclic Hamilton factorization bridge gives a full decomposition into 2k+1 perfect matchings, thus optimal chromatic index. Default T=∅ needs no high-rank condition and both even k≥2 and odd k≥3 explicit keys work.

The Lean theorem has a genuine explicit hypothesis BFMAt k, not a new Lean axiom. It incorporates the graph connectivity, degree, actual Hamilton edge cover, all blocks and key assembly; the classical Hamilton decomposition theorem itself is not re-proved in this module. The paper-level result uses BFM as an established cited theorem. Existing machine proof for one-unit pairs does not by itself cover arbitrary both-nonunit pairs.

## Scope and originality

This removes the earlier sufficient prime-support/density conditions for an explicit family by choosing whole blocks, rather than reserving only unit ranks. It is not a proof that all possible connection sets work, not a lower bound for all nonisomorphic graph classes, and does not settle the general EPG conjecture. Literature comparison with Horák–Rosa 2005, DOI 10.1016/j.disc.2005.03.023 (balanced family at prime n and even k; exponential nonisomorphism remark), requires careful qualification. No claim of novelty for BFM or of absence of private work. AI-assisted development and independent Lean replay are not independent human peer review.

A separate experimental direct odd-grid solver checks both-nonunit connected pairs in finite examples; these tests are not a general formal BFM proof. Future Lean work may formalize that constructive grid proof and discharge BFMAt for arbitrary positive folded pairs at odd n, without introducing hidden axioms.
