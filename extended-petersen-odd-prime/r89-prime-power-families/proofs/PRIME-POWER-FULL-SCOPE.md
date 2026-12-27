# R89: exponential square families and all prime-power default EPGs

Let n=4k+1, with the extended Petersen graph defined by complementary k-element sets of the positive folded lengths {1,...,2k} and matching spokes. R88 supplied a constructive, unconditional decomposition of the pair of directions (A,1) whenever n=AM with A,M≥3, and of (Au,u) for every unit u. R89 extends the actual graph-level result using this construction, not an external BFM assumption.

## 1. Exponentially many literal prime-square connection sets

For n=p²=8h+1, p an odd prime, start with the previously formalized unswapped even alternating rainbow key. A permitted swap at pair rank i changes one odd and one even folded length between the layers. A swap is safe if both default lengths are not divisible by p and both exceed p. It cannot move a nonunit or its unit quotient partner, since every nonunit has the form pv with 0<v<p. All safe admissible swap patterns retain same-layer quotient closure and therefore have unconditional chromatic index 2k+1.

For p≥100 choose the explicit ranks
i=p(floor(p/5)+j)+r, 0≤j<floor(p/100), 1≤r≤floor(p/2).
These all lie in the admissible first swap block, and the paired lengths 2i−1 and 2i are both nonmultiples of p and exceed p. Distinct (j,r) give distinct ranks. Every subset can be selected independently. The actual literal layer set recovers the swap bit at each rank by membership of its default odd length. Hence this family has exactly
2^(floor(p/100)*floor(p/2))
distinct connection sets, each giving the asserted chromatic index. This is exponential in n, not a count of pairwise nonisomorphic unlabelled graphs. No arbitrary-S assertion is made.

## 2. All default odd/even prime-power connection sets

Let n=p^e=4k+1, p≥3 an odd prime and k≥2 (the Petersen exception k=1 excluded). A nonunit positive folded length a has a unique factorization a=p^t v, 1≤t<e, p∤v and 0<2v<p^(e−t). Write A=p^t, M=p^(e−t), B=p^(e−1). Set the partner
b=B−M+v.
Then 0<b<B≤n/3, b is a unit, b and a have the same parity, and A*b≡a mod n because A*B−A*M is a multiple of n. For a fixed t the partner is injective in v. For distinct t the intervals (B−M,B−M/2) are disjoint (M changes by a power of p≥3), so the complete matching is injective.

The scaled divisor-direction Hamilton cycles decompose precisely the two paired directions a,b. Every remaining unit gives its own Hamilton cycle. The generic matching layer and rainbow factor assembly preserve the chosen key edge in every cycle and exactly cover the graph. The old integer key construction supplies an alternating rainbow key for the literal odd/even partition for every k≥2: the even case k=2h, and the prior odd cases k≡1,3 mod4.

Thus for every odd prime power n≥9 with n≡1 mod4, the literal odd/even positive-folded partition gives a class-1 extended Petersen graph, with chromatic index 2k+1. This includes all even positive exponents of every odd prime and also odd exponents wherever n≡1 mod4. No additional BFM, OneUnitAt, key or matching premise remains in the final theorem. The full conjecture for arbitrary connection sets or arbitrary composite modulus is not proved.

This report distinguishes the established BFM existence theorem for double-loop decompositions from the explicit R88/R89 algebraic constructions and complete Lean closure. No first-priority claim is made.

## 3. Exponential families at general prime powers (even k)

The partner b of any nonunit is always below B=p^(e−1). Thus any admissible swap of two unit lengths each exceeding B preserves the same-layer matching. For n=p^e=8h+1 with B≥100, choose explicit first-block ranks
i=p(floor(B/5)+j)+r, 0≤j<floor(B/100), 1≤r≤floor(p/2).
The same arithmetic proves that these ranks are admissible, both corresponding lengths exceed B and neither is divisible by p. Distinct ranks permit independent switches and still recover every switch bit from the literal connection set.

Consequently exactly 2^(floor(B/100)*floor(p/2)) such connection sets are produced, all class-1. This remains exponential in n for a fixed odd prime p (including p=3) as the exponents grow under n≡1 mod8. The default odd/even theorem above covers all prime powers n≡1 mod4, but the exponential signed-family theorem currently covers n≡1 mod8 only. No claim about unlabelled graph isomorphism classes is made.

## Verification

All 59 endpoint checks across the 14 graph/safe-count modules have dual strict Lean replay with identical source, object and log checksums. An independent finite regression checks the actual graph factors at n=81,125,625,729 (782 factors and 472906 distinct graph edges), and checks the odd case B key and matching at n=2197. Separately the auxiliary twisted-coordinate foundation has 7 dual-checked endpoints, but does not itself establish a general twisted-direction decomposition.
