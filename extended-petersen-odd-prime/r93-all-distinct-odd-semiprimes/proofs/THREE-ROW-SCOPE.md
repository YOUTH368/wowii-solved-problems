# R93: the missing three-prime edge decomposition

At n=3q=4k+1 and a=3c, 0<2c<q and gcd(c,q)=1, consider the two undirected direction orbits ±1 and ±a. The first Hamilton cycle C is the cyclic sequence
[
0,a,a-1,ldots,1,a+1,2a+1,2a,ldots,a+2,2a+2,ldots,n-1.
]
The complementary Hamilton cycle D is the cyclic sequence
[
a,2a,ldots,(q-1)a,0,quad
1,1+(q-1)a,ldots,1+2a,quad
2+2a,2+3a,ldots,2+(q+1)a,quad 1+a
]
with vertices reduced modulo n. The first cycle is an involutive permutation of ordinary labels; the second is a permutation because the labels r+ta with r=0,1,2 and t modulo q are a bijective coordinate system. The selected D columns are all q distinct columns in each row, with row 1 column 1 placed at the end.

Let H={0,a,a+1,2a+1} and R={0,1,a+1,a+2}. The first cycle uses horizontal direction +1 origins outside H and vertical direction +a origins in R. The second cycle has the complementary classification. All undirected edges are interpreted by canonical origins. Distinct positive folded lengths have disjoint orbits, and no origin repeats at a fixed length. Each cycle has exactly n edges, so disjointness and inclusion prove exact cover of the two orbits.

For prime q≥7, any nonzero nonunit direction in Z/(3q) can be folded by sign. Its folded representative is either 3c, 0<2c<q, gcd(c,q)=1, or q. The latter is a divisor direction with the earlier explicit snake decomposition. Scaling by arbitrary units and restoring sign gives the one-unit decomposition property; two unit directions use their own Hamilton cycles separately. No appeal to the general Bermond–Favaron–Mahéo theorem is required for these cases.

For q≥11, every positive folded nonunit a in [1,2k] has a same-parity unit partner P(a):
- 3 divides a: P(a)=a−2, except if a−2=q take a+2;
- otherwise a=q: P(a)=q−2 if q≡1 mod3, and q−6 otherwise.

The first class normally has residue 1 mod3, with at most one repaired value of residue 2 above q. The second class lies below q and has residue 2 mod3. This gives disjoint images and injectivity, while all partners are units in the folded range and preserve parity. The prior graph-level parity-matching theorem yields the class-1 actual extended Petersen graph with odd connection set and even complement.

The exceptional q=7 case n=21 does not admit this particular all-nonunits-to-unit odd-side matching (three nonunits versus two units), but an explicit Hamilton-cycle certificate proves the actual graph theorem: odd pairs (3,7),(9,5), singleton 1; even pair (6,2), singletons 4,8,10. The kernel checks literal cycle permutations, exact cover, rainbow key and graph factors. q=5 is incompatible with n≡1 mod4, so the small exception list is complete. Together with R92's p≥5 result, this proves the unconditional all-distinct-odd-semiprime default theorem.

## Computational regression and scope
All 2,275 positive folded gcd-3 pairs at odd q from 3 to 149 were checked by an independent finite Python edge-set test (1,364,430 edges). Twelve complete default extended Petersen graphs at n=33..309 checked 960 factors and 193,464 exact graph edges; n21 is separately kernel verified. These tests support but do not replace the general Lean proof.

The graph result concerns the literal odd/even positive folded-length partition. It does not claim arbitrary connection sets, all composites, or the full conjecture. The three-row pair proof itself is more general than prime q, since its coordinates require only gcd(c,q)=1. The proof is directly formalized with the actual two Hamilton cycles and graph factorization; the D module has exact independent source, object, and log replay. All eight modules, including the final combined theorem, have exact independent source/object/log replay with 37 standard axiom endpoints.

