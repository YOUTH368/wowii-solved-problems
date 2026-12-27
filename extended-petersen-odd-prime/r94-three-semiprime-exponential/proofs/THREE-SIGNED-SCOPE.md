# R94: exponential signed families at the missing prime 3

For n=3q=4k+1 and prime q≥11, let P map the folded nonunits a∈[1,2k] to units as follows:
- for a a multiple of 3, choose a−2 when a is even, or when a+2=q or a+2>2k; otherwise choose a+2;
- for the remaining nonunit a=q, choose 1.

This is an injective same-parity unit matching. Indeed even partners have residue 1 modulo 3 and even parity. Odd multiples ordinarily give residue 2 modulo 3, whereas the two exceptional corrections have residue 1 modulo 3; the corrections are larger than 1. The q-class partner 1 is thus disjoint. R93 supplies the actual Hamilton decomposition of every matched pair and hence this matching has no residual graph hypothesis.

Consider ranks i≡1 modulo 3 satisfying q<2i−1 and 2i+4≤2k. Both adjacent lengths 2i−1 and 2i are units, and neither is a matched partner. The odd length has residue 1 modulo 3, excluding the normal odd partners; its middle position excludes both corrections and the q-class value 1. The even length has residue 2 modulo 3, excluding the even partners. Thus each such admissible rainbow-key rank can be switched independently without disturbing any matching pair.

Choose the rank set
i=3(floor(11q/50)+j)+1, 0≤j<floor(q/40).
For q≥200 these lie in the required middle band and meet the even and both odd key admissibility conditions; their cardinality is exactly floor(q/40). Different literal switch subsets give different folded connection sets. Consequently there exist at least 2^floor(q/40)=2^floor(n/120) distinct literal connection sets at each such admissible order n=3q, each yielding chromatic index 2k+1. Combining with R92 gives at least 2^floor(n/2000) sets for all distinct odd-prime products n=pq≡1 mod4, p≥3, q≥200. This counts literal connection sets, not pairwise nonisomorphic graphs or all possible connections.

## Verification
Three new modules and 14 standard axiom endpoints have exact independent strict Lean 4.33.1 source/object/axiom-log replay. No BFM, extra assumptions, or unproved placeholders are used. Independent finite regression tested 397 primes and 555,478 matching pairs, plus 27,520 exact safe ranks. Twelve complete signed graph factorizations at q=211,223,227,239,251,263 checked 4,248 perfect factors, 3,019,872 graph edges and 1,420 pair blocks. These computational tests support, but do not replace, the general theorem.

The full conjecture is still open in this research. We do not assert novelty of the known four-regular Cayley graph decomposition theorem or any first-ever solution to the unrestricted conjecture. The contribution is an explicit constructive formal extension of the repository families to every admissible distinct odd semiprime order.
