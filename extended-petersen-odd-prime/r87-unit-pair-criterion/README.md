# Exact one-unit pairing criterion for extended Petersen graphs

R87 adds **15 new Lean modules / 59 new verification checks**, plus 62 historical dependency modules / 362 historical checks included for source replay. All new sources and endpoint logs were independently strict-compiled. Standard Lean logical axioms only (or none).

Let n=4k+1, k>0. Every k-subset X of the positive folded lengths {1,...,2k} can be partitioned into k mod 2 coprime reserve lengths and pairs each having at least one length coprime to n **if and only if**

    phi(n) >= 3k + (k mod 2).

This threshold is exact for the indicated grouping property, not a necessary condition for a graph to be 1-factorable. The proof includes actual finite subsets and bijections, reflective half-count of the totient, and a witness to failure of universal grouping below the threshold. For an individual layer X, the exact sufficient and necessary grouping condition is at most floor(k/2) nonunit lengths; the graph theorem may use this weaker layer-specific condition separately in both layers. Neither condition restricts the number of distinct prime divisors. Arbitrarily many prime factors are possible at the universal threshold (choose distinct large primes congruent to 1 mod 4).

The graph-level transfer for each of the three original signed families at the universal threshold, and the generic alternating rainbow-key theorem with the cheaper layer-specific count requirement, invoke the restricted one-unit Hamilton decomposition interface OneUnitAt. This is implied by the published Bermond–Favaron–Mahéo theorem, but the general internal proof of this published result is not Lean-formalized here. R87 verifies normalization to unit direction 1, sign and unit automorphism transport, and disjoint translated key placement. It also verifies the entire OneUnitAt premise at n=21 and n=25 by exact finite kernel-checkable normalized Hamilton-pair certificates; at n=25 (prime power) a further theorem establishes BFMAt 6 from actual graph connectivity. No axiom was introduced. The small finite cases are verification demonstrations, not claims of new historical graph classifications.

The layer-specific graph result requires an explicit alternating rainbow key; the universal Horák–Rosa conjecture for every connection set remains unresolved. The three signed-family threshold theorems discharge the rainbow-key premise using prior integer constructions. Earlier R70 paper-level sufficient criterion is credited; new results are the exact formal iff, the per-layer bridge and elimination of external pair assumptions in finite cases.

Verified optional example endpoints in this package: LayerSpecific21, UnconditionalLayer21.
