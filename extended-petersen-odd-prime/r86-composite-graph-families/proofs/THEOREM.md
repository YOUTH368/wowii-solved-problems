# R86: exact graph-level bridge from folded lengths to Class 1

## Results and mathematical scope

Let n=4k+1, k≥1, have at most four distinct prime divisors, all at least 5. Let the two layers of the extended Petersen graph use complementary sets of k positive folded lengths in {1,...,2k}; the two layers also have corresponding-vertex matching spokes. Suppose there is an alternating rainbow key: a cyclic sequence of 2k distinct vertex residues whose even and odd successive edges have the prescribed k different lengths in the two respective layers, each length used exactly once (including the closing edge). Then the actual graph is one-factorable and has chromatic index exactly 2k+1. At paper level this invokes the published Bermond–Favaron–Mahéo 1989 theorem for connected four-regular finite abelian Cayley graphs.

The three earlier explicit families all satisfy the alternating-key conditions by their previously proved integer label constructions, with no prime-order assumption needed for these integer arithmetic steps. Thus the same conclusion applies to:

- the odd wide-swap family, k≥3 odd, with the exact oddAllowed predicate on the support of the swap pattern;
- the independent even swap family, k=2h, h≥1, with the exact admissible predicate;
- the dependent even swap family, k=2h, h≥1, with the exact admissibleDependent predicate.

The actual connection sets are prescribedLengths k sw and compositeEvenLengths h sw, respectively. The even connection-set formula is the same folded-length integer formula as in the earlier prime family, defined without the prime instance. This is not a solution for arbitrary S: the alternating rainbow-key hypothesis is not established for every connection set. No Petersen-graph claim is made (the concrete families require k≥2, and the generic conditional key does not exist for k=1).

## Complete conditional Lean proof chain

1. CompositeDoubleLoop formalizes the actual simple undirected double-loop graph on Z/n. Reachability from 0 forms an additive subgroup, and Bezout twice shows gcd(n,gcd(a.val,b.val))=1 makes it all of Z/n. The exact four-neighbor set proves degree four for distinct nonzero generators with no opposite ambiguity.
2. CompositePairCycles introduces BFMAt k as an explicit hypothesis, not an axiom or placeholder proof. Its precise statement: every connected degree-four double-loop graph on Z/(4k+1) admits two bijective cyclic vertex enumerations, disjoint unordered cycle edge sets, and their union is the actual graph edgeSet. The module proves applicability to each gcd-compatible positive-length pair, identifies the concrete graph edge set with the two orbit covers, and then uses a common translation and possible swap of the two cycles so the two arbitrary designated key edges lie in different cycles. The odd-cardinality shift argument is exact. Single coprime lengths alone yield Hamilton cycle enumerations by multiplication by a unit, exactly covering the length orbit.
3. CompositeKeyedLayer combines the actual R85 folded-length grouping into one Hamilton cycle per length. Finite disjoint block union preserves pairwise edge-disjointness, exact layer-edge coverage and each selected key's membership. Arbitrary key starts are permitted.
4. CompositeFourPrimeEPG pulls these cycles back along the original slot ordering, verifies concatenated unordered edge lists are Nodup and cover exactly their respective layer length sets, and invokes the existing literal graph factor construction. The final exact HasChromaticIndex result is conditional on BFMAt k plus the explicit alternating rainbow key.
5. CompositeIntegerRainbow transfers the prior bounded integer labels and slot-length arithmetic to the graph result without a prime typeclass.
6. CompositeSignedFamilies uses the previous exact integer key theorems to discharge the rainbow premise in the odd-wide, independent-even and dependent-even families. Each final HasFactors and HasChromaticIndex endpoint retains only the explicit BFMAt external mathematical hypothesis, modulus conditions and original admissibility predicates.

The old BFM theorem is cited as an established mathematical result, and the paper-level statement can invoke it. It has NOT itself been reproved or imported as a theorem in Lean. The source chain makes its representation interface explicit; in particular, it does not claim unconditional end-to-end Lean proof of graph factors. No user-supplied cycle lists, no unproved cardinality/partition hypotheses, no native_decide and no sorry are used in the new Lean modules. The external theorem and arbitrary-S rainbow-key issue remain the precise scope boundary.

## References

- P. Horák and A. Rosa, *Extended Petersen graphs*, Discrete Mathematics 299 (2005), 129–140, DOI 10.1016/j.disc.2005.03.023.
- 32nd Workshop on Cycles and Colourings, arXiv:2411.10046 (2024), Conjecture 3.1.
- J.-C. Bermond, O. Favaron and M. Mahéo, *Hamiltonian decomposition of Cayley graphs of degree 4*, Journal of Combinatorial Theory, Series B 46 (1989), 142–153, DOI 10.1016/0095-8956(89)90040-3. The exact connected four-regular finite abelian Cayley formulation is verified from the original article.

The established BFM theorem, prior signed-family integer key lemmas, and arithmetic grouping were credited separately. The new work is their exact graph-level integration for the stated modulus and connection-set families, not an assertion of absolute first priority or of full conjecture resolution.
