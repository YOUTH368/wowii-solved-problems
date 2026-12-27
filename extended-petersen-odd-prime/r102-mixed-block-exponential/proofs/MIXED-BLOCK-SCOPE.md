# Exact mixed-switch family by the common-prime-three obstruction

Let n=4k+1 and B=floor(k/16)=floor(n/64). Pair ranks from the top as in R100: j=0,…,floor(k/2)−1 has lower rank i=k−2j−1 and upper rank i+1. Only the top B pairs may switch. Unlike R100, allow the two rank bits independently if possible.

For a block with equal bits, its actual two folded lengths in either layer have difference 2. Because n is odd they have jointly coprime gcd with n. For unequal bits, one layer contains the pair (2i,2i+1), of difference 1, and the other contains (2i−1,2i+2), of difference 3. The latter has a common prime divisor with n iff 3 divides n and i=2 mod 3. Therefore unequal bits are forbidden exactly at those blocks, for this particular connected-pair grouping criterion. When 3 divides n we have k=2 mod 3 and hence i=2 mod 3 iff j=1 mod 3. Thus the number of bad high blocks is floor((B+1)/3) if 3|n, and zero otherwise.

At every good block there are four allowed choices; at every bad block there are two. The product therefore yields exactly

    2^(2B − δ floor((B+1)/3)),  δ=1 if 3|n, else 0.

The mask representation is a bijection: select independently lower bits on all B blocks and upper bits on good blocks; the bad upper bit copies its lower bit. The formal soundness and completeness endpoints prove that the resulting finset is exactly the allowed-mask collection.

The previous signed rainbow bridges realize every such high-rank mask, even and odd k. Every resulting block satisfies the exact gcd criterion, therefore the actual Hamilton pair theorem from R101 applies to the graph layer. Rank1 if k odd remains unswitched and has singleton unit orbit. The graph assembly is unconditional and the literal connection-set map is injective. The final actual theorem requires only k≥32; no BFMAt, prime-support or totient restriction.

For 3∤n the exponent doubles from B in R100 to 2B (all 2B high rank bits independently switchable). For 3|n the leading exponent grows from B to (5/3)B, with the exact finite correction. These are precise counts of the exhibited family, not counts of every Class-1 graph or every valid connection set. Failure of the fixed paired-block gcd criterion does not imply a graph is Class 2; a different grouping or a different coloring could still work.

## Verification and prior work

All new endpoint checks use only the standard Lean logical axioms or no axioms. Actual finite graph tests used a standalone deterministic direct-grid solver (classical BFM method), not an existence search or a substitute for Lean. The checks include 2,016 moduli with arithmetic masks, 16 full EPG graph examples, 2,952 perfect factors, 1,765,160 exact graph edges, 1,462 two-length blocks (251 both-nonunit), including n=945 with all nine good mixed blocks switched individually.

Classical BFM (1989, DOI 10.1016/0095-8956(89)90040-3) and Horák–Rosa (2005, DOI 10.1016/j.disc.2005.03.023) remain relevant prior work. The former was fully discharged internally for odd cyclic order in R101. The specific mixed-switch family count is the new increment studied here, with no claim of historical priority over all public/private work. Literal connection set counts do not count isomorphism types. The unrestricted EPG conjecture remains open. Independent machine checking is not human peer review.
