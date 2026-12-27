# R91: semiprime default graph families and general matching transfer

Let n=4k+1, k≥2. A parity-preserving injective matching P from the positive folded nonunits a∈{1,...,2k} to units provides a concrete Hamilton decomposition of directions (a,P(a)) for each matched pair. Remaining units are singleton Hamilton cycles. The previous exact graph construction and alternating rainbow keys apply to both parities of k. The new abstract ParityMatching theorem states this graph-level consequence for arbitrary odd modulus, without assuming a prime-factorization type or BFM theorem.

For n=pq, p<q distinct odd primes, a positive nonunit a is divisible by exactly one of p,q. If p|a write a=pv with 0<2v<q, and choose b=v when p∤v, otherwise b=v+2q. Then b is a unit, same parity as a, congruent to v modulo q, and 2b<5q. Different p-class a have distinct partners by their residues modulo q. If q|a write a=qw with 0<2w<p, and choose b=w+2p*j with j=floor(q/4)−1, or j=floor(q/4)−2 if the first is divisible by q. The two candidates differ by 2p, so at least one is not divisible by q. Their residues modulo p equal w, ensuring injectivity in the q-class. Each partner is a unit, same parity as a, and satisfies p(q−11)<2b<n. The separating inequality 5q<p(q−11) makes the two partner bands disjoint. It holds for all p≥7,q≥200 and the baseline p≥17,q>p was also proved separately.

For each pair the exact arithmetic congruence A*b≡a (mod n), where A=p or q divides n and n/A≥3, allows the prior explicit divisor-directed snake construction to be scaled by the unit b. Thus the actual graph theorem covers every semiprime n=pq≡1 mod4, p≥7,p<q distinct primes satisfying 5q<p(q−11); in particular all p≥17,p<q. No external BFM or OneUnitAt hypothesis remains. No arbitrary modulus or arbitrary connection set is asserted.

Six complete independent graph regressions were checked at n=493,437,697,221,301,253 (1204 factors and 562840 distinct exact graph edges). The smaller n=221=p13·q17 is a successful finite test, not encompassed by the separating-band inequality; all other tested cases are within a formal theorem.

The generic safe even and odd signed transfer modules additionally show that any admissible switch moving only units outside the prescribed partner image preserves the matching and gives class-1. Root's separate safe semiprime rank arithmetic avoids both prime factors and the low/high partner bands to construct a large signed family.

## Exponentially many semiprime signed connection sets

For p≥7, q≥200 distinct primes and n=pq≡1 mod4, choose candidate pair ranks i=p(floor(q/5)+j)+r, where 0≤j<floor(q/200) and 1≤r≤floor(p/2). All ranks lie in the appropriate admissible block of either the even or odd alternating rainbow key, and both folded lengths 2i−1,2i are between the partner bands:
5q<2(2i−1) and 2(2i)<p(q−11).
The two lengths cannot be divisible by p. In each fixed j row the combined consecutive lengths span less than q, so at most one rank can have either length divisible by q. Deleting that rank leaves at least floor(p/2)−1 ranks per row. The rank map is injective, and distinct subsets of surviving ranks give distinct literal connection sets since each swap bit is recoverable from membership of its unswapped odd length. Both parities of k are covered.

The final theorem CompositeSemiprimeExponentialFamily.semiprime_explicit_exponential_family yields at least 2^(floor(q/200)*(floor(p/2)−1)) distinct literal connection sets at modulus n=pq, all with chromatic index (n+1)/2. This is exponential in n, also when p is fixed≥7. It is not a count of pairwise nonisomorphic graphs.

Signed regression: ten complete graph tests at n=301,329,469,253,341 (two switch patterns each; 1698 complete factors and 600786 exact graph edges), and eight key/matching-only checks at n=1477,2321,3893,4313 (two switch patterns each). The first complete test set includes one empty switch pattern; all other complete tests contain switches. The latter eight are not full graph factor checks.

All ten R91 modules (48 checks) passed independent strict source replay with exact source/object/log hashes; the manifest lists 30 entries.

A further exact arithmetic endpoint, SemiprimeUniformExponent.semiprime_uniform_exponential_family, gives the simpler uniform lower bound 2^(floor((p*q)/1600)) for this domain. Prior R89 whole source-only replay completed exit zero (101 modules / 526 records); R91's new modules were separately replayed with exact source/object/log equality, not claimed as a new full cold replay.
