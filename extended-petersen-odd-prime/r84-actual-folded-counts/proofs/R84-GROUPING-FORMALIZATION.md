# R84: actual exceptional residue counts and residual pairing

This supplement closes several gaps between the paper-level four-prime grouping theorem in R83 and its formalized components. It does not prove the entire EPG conjecture, nor yet give the complete end-to-end Lean grouping of every connection set and complement.

## Exact exceptional counts

For an odd positive multiple n = 5005(2q+1), q a natural number, write P={5,7,11,13} and let the *P-support* of an integer a be {p in P : p divides a}. On the actual folded set {1,...,(n-1)/2}, the count of nonempty P-supports is (2125(2q+1)-1)/2, the count of P-supports of size at least two is (397(2q+1)-1)/2, and the counts of exact supports {5,7} and {11,13} are respectively 60(2q+1) and 12(2q+1).

The proof uses periodicity instead of assuming the CRT count formulas. Each of these four predicates has period 5005. Thus the folded interval decomposes into q full blocks of length 5005 plus a final block of length 2502. Kernel-checked elementary enumeration of a full and half period gives, respectively, (2125,1062), (397,198), (120,60), and (24,12). The eight finite equalities are axiom-free; a generally quantified periodic counting lemma gives all q. The support bridge converts the numeric predicates into exact Finset cardinalities on a positive interval. For n=4k+1 the additional condition forces q even (but the count theorem itself holds for all q).

Crucially the count theorem concerns P-support, not every prime divisor of n. To conclude coprimality we must separately assume that the prime-divisor set of n is exactly P; equivalently, all additional factors of 2q+1 belong to P. The generic lemma proves gcd(n,gcd(a,b))=1 iff the actual prime supports of a and b are disjoint, under the explicit exact-prime premise. This avoids treating n=5005(2q+1) with extra primes as an exceptional modulus for R83.

## Actual residual finite-set pairing

For a residual finite set S of cardinality 2h in which all supports are empty or singleton, suppose every prime occurs in at most h supports. Give an element a of singleton support {p} the label 2p; give a unit (empty support) the distinct label 2a+1. Every label occurs at most h times if h>0. Sort the pairs (label,a) lexicographically and use the order isomorphism of the actual mapped finite set to obtain a bijection e:Fin(2h) ≃ S. The proof transports fiber cardinalities exactly and applies the previously verified sorted opposite-half separation lemma: e(i),e(i+h) have distinct labels, hence disjoint supports. Since e is a bijection, these h pairs cover S exactly once. The h=0 case is vacuous. This construction no longer requires a supplied sorted label sequence or contiguous block certificates, and permits arbitrarily many units. R83's arithmetic frequency bound remains a separate premise of the residual pairing endpoint.

The results so far are source-level strict Lean components; the prior R83 paper-level four-prime grouping includes the weighted missing-support argument, complementary pools, unit matches, residual bound, and rainbow-key application of the external Bermond–Favaron–Mahéo degree-four Cayley Hamilton decomposition theorem (not itself formalized). The general Horák–Rosa conjecture still needs a rainbow key for arbitrary connection sets, and the EPG conclusion is restricted to the previously specified signed swap families and exact admissibility predicates. No change in literature-priority assertion.

## References

- Horák–Rosa (2005), DOI 10.1016/j.disc.2005.03.023.
- 32nd Cycles and Colourings Workshop 2024, arXiv:2411.10046, Conjecture 3.1.
- Bermond–Favaron–Mahéo (1989), DOI 10.1016/0095-8956(89)90040-3.
- R83 baseline `7ecf709cc0c8c827d314fe141c2399b47d1e433f`, folder `extended-petersen-odd-prime/r83-four-prime-grouping`. The periodic numerical equalities and Finset support bridges are new formalized components of that established paper-level argument, not an independent novelty claim for elementary counting.
