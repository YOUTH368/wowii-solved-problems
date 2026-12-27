# R85: complete finite grouping of folded edge lengths

The R83 paper-level grouping theorem is now formalized constructively as actual finite sets and bijections, separating the ordinary and exceptional prime-support cases. The final unified endpoint is supplied separately; the modules here establish both constituent cases. This is not a full proof of the extended Petersen graph conjecture.

## Actual pairing and reserve completion

For a finite set X of natural numbers and support function s, a pairing consists of two disjoint finite subsets A,B with A∪B=X and a bijection e:A≃B such that s(a) and s(e(a)) are disjoint. This means every element occurs exactly once in a support-compatible pair. The pairing-union theorem combines disjoint paired sets by on-the-nose finite-set union and sum of bijections. The residual pairing theorem converts the R84 sorted opposite-half enumeration into actual left/right finite sets and a bijection.

The generic complete_from_repair theorem takes actual selected, equal-size, compatible subpools A,B consisting of multis (support size at least two), a unit-reserve bound, the remaining multi-to-unit capacity, parity, and the original singleton-plus-multi frequency cap. It selects eps units from X, pairs every remaining multi to a distinct unreserved unit using a finite-set bijection, and proves the residual set has even size, support size at most one, and each prime frequency at most half its size. It then assembles the repair, multi-unit, and residual pairs into one complete pairing of X minus the reserved units. No pre-existing residual ordering or partition is assumed.

## Exact exceptional theorem

For n=4k+1=5005(2q+1) with exact prime-divisor set P4={5,7,11,13}, X any k-element subset of {1,...,2k}, exceptional_coprime_grouping returns finite subsets R,A,B such that R is a subset of X with |R|=k mod 2, every element of R is coprime to n, A∪B=X\R, A and B are disjoint, and there exists a bijection e:A≃B for which gcd(n,gcd(a,e(a)))=1 for every a in A. The exact-prime-set hypothesis explicitly excludes extra primes of the multiplier of 5005. All capacities and counts used by this theorem are discharged; none are supplied by the caller.

The new exceptional cap computes the exact number of full-period residues having either at least two P4-divisors or the specified prime divisor p, for p=5,7,11,13 respectively: 1117,877,685,637; the respective half-period counts are 558,438,342,318. Eight finite equalities are verified by kernel decide, with no native_decide. The periodic counting lemma extends them to all q. The maximum full folded count is (1117(2q+1)-1)/2, which is enough to prove the exact residual class frequency cap on each arbitrary subset X. The previously author-validated R84 pending actual exceptional selector is included in this round after independent replay.

## Ordinary theorem

The generic criterion requires the two directly checkable arithmetic bounds sum_{p∈P} floor(2k/p)<k and, for every p∈P, 2*(floor(2k/p)+sum_{q<r in P\{p}} floor(2k/(qr)))<k. The first is converted to actual support incidence by a double count and actual divisor subset cardinalities, giving enough units for multis and a possible singleton. The second bounds each original singleton-plus-multi category: if a multitype is not divisible by p, it is divisible by the product of two distinct other primes. This uses finite-set union containment and exact divisor-count bounds; actual pairing is completed via the same generic reserve theorem with zero repair pairs.

The ordinary_four_prime_grouping theorem discharges both arithmetic bounds whenever P contains at most four primes, each at least 5, and P is not P4. For total incidence let L=P∩P4, M=P4\L, B=P\L. Each replacement in B is at least 17; each missing small prime is at most 13; |B|≤|M| and |M|≥1. Therefore sum_{p∈P}1/p≤1/5+1/7+1/11+1/13−1/13+1/17<1/2. The proof is finite rational arithmetic and a cardinality charge, rather than assuming a sorted four-prime list. For residual frequency, there are at most three pairs among P\{p}; if p=5 their prime products are at least 77, and otherwise p≥7 and products are at least 35. Thus the reciprocal budget is bounded by 1/5+3/77<1/4 or 1/7+3/35<1/4. These simpler coarse estimates suffice and are fully formalized; no numerical assumptions remain in the ordinary four-prime endpoint.

## Mathematical scope

The full finite grouping theorem is an arithmetic ingredient of the EPG Class 1 construction. It applies to each of S and its complement. For graph-level EPG conclusions the earlier alternating rainbow key is still needed; only previously specified odd, independent-even and dependent-even signed swap families have that key construction. The use of the external Bermond–Favaron–Mahéo degree-four finite abelian Cayley graph Hamilton decomposition theorem remains paper-level and cited, not reproved here in Lean. Thus this arithmetic result is complete for the stated modulus class, not a resolution of arbitrary extended Petersen graphs, arbitrary S, or the 2005 conjecture. The R83 prior-art review and publication-scope cautions remain applicable.

- Horák–Rosa 2005, DOI 10.1016/j.disc.2005.03.023.
- 32nd Cycles and Colourings Workshop 2024, arXiv:2411.10046, Conjecture 3.1.
- Bermond–Favaron–Mahéo 1989, DOI 10.1016/0095-8956(89)90040-3.

Verification: exact author source modules were compiled with Lean 4.33.1, warningAsError=true, Elab.async=false, and only standard axioms at endpoints. The separate neutral source-first replay report records the independent checks. No priority claim is made about unpublished work.
