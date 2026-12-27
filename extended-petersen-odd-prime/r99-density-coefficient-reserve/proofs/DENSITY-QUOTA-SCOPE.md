# Precise fixed-support exponent of the full-period reserve construction

Let n=4k+1, D=∏_{p|n}p, A=∏_{p|n}(p−1), C=∏_{p|n}(p−2), with distinct primes. Put I(n)=0 if any prime factor is 1 mod 4, else I(n)=2^ω(n), and assume φ(n)≥2k+I(n). The construction uses

    B = max(floor(k/(8D))−1,0)
    J = floor((φ(n)−2k−I(n))/2)
    L = min(B*C,J).

For k≥32, the actual graph theorem constructs exactly 2^L distinct literal connection sets, each giving an extended Petersen graph with chromatic index 2k+1.

**Exact residue count.** On Z/DZ the map i↦2i−1 is bijective (D is odd); both adjacent lengths are units iff x and x+1 are units. For a prime p exactly p−2 residues satisfy this (exclude 0 and −1). The Chinese remainder theorem multiplies these counts, giving C. In the B complete periods at the top of the high band, all eligible residues therefore give exactly BC ranks. Our explicit representative ranks are D(floor(k/D)−B+j)+r for 0≤j<B and 1≤r≤D with both adjacent lengths coprime to n. The one-block boundary margin ensures 7k<8i≤8k. The rank list is injective and contains no unqualified ranks. No residue-frequency approximation is used.

**Exact same-parity supply.** By the R97 parity correction identity, J is the integer reserve capacity, so choose any L eligible ranks and reserve both adjacent lengths. Every subset of these reserved ranks gives its own signed connection set; actual keyed Hamilton pair and graph factorization theorems from prior rounds apply without a BFM hypothesis. This is not a necessary condition for graph Class 1.

**Leading coefficient.** If A/D>1/2 and k≥D², the previous radical slack proof implies φ(n)≥2k+I(n). Define H=min(C,8(2A−D)). Then the two-sided finite estimate for this particular quota is

    max(floor(n H/(32D))−2D,0) ≤ L ≤ floor(n H/(32D))+1.

For fixed support, as the exponents tend to infinity along n≡1 mod4, the binary exponent per n therefore tends to H/(32D)=min(C/(32D),(2A−D)/(4D)). The upper bound is only for the exhibited construction, not the total number of Class-1 connection sets. The finite bound and complete-block count generalize the earlier one-residue progression, whose coefficient was 1/(64D). For n=2025, D=15, C=3, the quota rises from 2 to 9 and the full signed graph test checks the resulting construction.

**Prior art and limitations.** The CRT count, totient identities, and classical BFM result are not claimed new. The precise composite-order graph implication is the contribution being investigated. Horák–Rosa (Discrete Mathematics 2005, DOI 10.1016/j.disc.2005.03.023, Theorem 7) gave balanced prime-order examples; our literal connection-set count is different from a count of nonisomorphic graphs. A targeted literature check did not establish a public exact equivalent of the current fixed-support matching criteria, but private work and overlooked prior art remain possible. No unrestricted EPG conjecture claim, no human peer review claim. Potential extensions below half density use connected-pair BFM and remain separate from this unconditional Lean result.
