# Signed-cycle certificates for common-support rainbow matchings

17 new modules / 98 independently strict replayed checkpoints; 329 inherited modules / 1831 inherited endpoints.

R113 develops a structural key-existence criterion rather than another exhaustive order. The unrestricted EPG Class-1 conjecture remains open. Included extensions have independently identical source, object and log artifacts, with only standard Lean axioms at all listed checkpoints.

## An arithmetic certificate with no extra vertex-collision tests

Let n=4k+1 and a=(a_i) be signed half-labels in Z/nZ. Let π be a permutation of k indices. Form the 2k modular sums

  2a_i (red),  a_i+a_{π(i)} (blue).

If these sums are nonzero and any two distinct slots have distinct values even up to sign, folding them yields all 2k positive reduced lengths exactly once. In particular the red values form a size-k reduced set S and the blue values its complement T. Nonzero distinct folded doubled labels force the 2k support vertices ±a_i to be distinct. Pair a_i with −a_i in the red matching and a_i with −a_{π(i)} in the blue matching. The latter is a perfect matching on the exact same support, since π permutes the indices. Its folded colours are exactly T. Neither a single alternating cycle nor any additional vertex collision hypothesis is required. A valid permutation cannot have cycles of length one or two, since those would duplicate a reduced length.

The actual endpoints SignedCycleActual.raw_signed_cycle_factors and raw_signed_cycle_class1 use R110/R111: at n=3q, q≥7 prime, any such certificate yields the full graph decomposition into 2k+1 perfect matchings and the precise chromatic index. The modular sum condition is sufficient, not a general key-existence characterization.

## An explicit non-centered multi-cycle family

The signed-half certificate above is intentionally centered, and prohibits a two-slot cycle of its index permutation. The general equal-support key interface has no such antipodal condition. A separate constructive family demonstrates this distinction at even k=2h, h≥4. Use a main consecutive-anchor cycle with 2(k−2) vertices and the remaining four distinct vertices in a separate alternating C4. The small component has exactly the four reduced directions 2,3,4,5 and realizes all six possible assignments of two of them to the first matching. The main component covers every remaining reduced length once. Explicit interval bounds separate the two support components, and the endpoint reindexing permutation maps the last two slots to one another.

The verified scalar and graph modules SmallQuartet, QuartetCore, QuartetMulticycle, QuartetActual and QuartetFamily establish the matching equal-support, exact rainbow length partition and actual 2k+1-factor decomposition at n=3q with q≥7 prime. The family has exactly six distinct literal first-layer sets for each valid h (no isomorphism-distinctness claim). This construction supplies disconnected alternating keys; it does not assert that these particular literal layers lack all possible connected keys, nor that they have no other centered key.

The accompanying mathematical construction permits m disjoint quartets and counts 6^m literal choices under its placement bounds, but only m=1 is formalized in the listed Lean modules. A separate regression checked 40,616 structured keys and 20,107,932 actual edges (all masks for m≤2, sampled larger m). No general-m formal theorem is claimed.

## Necessary conditions and obstructions for the centered-support restriction

An arbitrary equal-support rainbow matching need not have antipodal red edges. If it does, a counting identity gives a general necessary quota: for an additive quotient φ with no nontrivial 2-torsion, twice the number of centered red directions mapped to zero is at most k plus the number of blue directions mapped to zero. For the quotient mod3, this applies even when the full EPG factorization is known to exist. In particular assigning all folded multiples of 3 to the centered side at n=12h+9, h>0 creates an impossible matching quota 2(2h+1)>3h+2, if complementary directions are not divisible by3.

Separately, an endpoint-plus-label capacity inequality gives explicit finite disproofs of the centered-support method for n=21 and n=33. At n=21 the set S={1,2,3,4,5} has no complement matching on its centered support; at n=33 the set S={1,2,3,4,5,6,7,9} likewise fails. All these literal EPG sets nevertheless have actual Class-1 proofs from R111/R112. This is a limitation of the proposed centered support, not a graph counterexample.

An infinite version for odd k=2h+1 and S={1,…,k} has centered support equal to an outside region of size 2h and a middle region of size 2h+2. Every edge of complementary high folded length must meet the outside region. A perfect matching would require k>2h distinct outside vertices, an impossibility even without requiring different edge colours. The proof uses the precise half-root representative formulas in CenteredPrefixObstruction; the distinction between a fixed centered support and arbitrary equal support is essential.

## A verified finite separation inside the centered model

At n=33, the specific red set S={1,2,3,4,7,10,12,13} does admit a rainbow complement matching on its centered support. In fact exactly eight such matchings exist, encoded by ordering the edges by their prescribed distinct labels and each pair by its smaller endpoint. CenteredDisconnected33 and CenteredDisconnectedSound33 prove completeness, soundness, exact count and existence. Every valid matching preserves at least one of two nontrivial proper six-vertex cuts that are also antipodally closed. Therefore the two matching colors cannot form a connected alternating union on this particular centered support. This is an explicit, fully checked separation of common-support and single-cycle keys under the centered-support restriction. It does not rule out a connected alternating key on another support.

## Small-order diagnostic tests

Exact search confirms the centered side construction succeeds for 81 of the 252 balanced sets at n=21 and 11,355 of 12,870 at n=33. At n=33, 120 of the successful centered supports admit matching keys only with several alternating cycles (no connected alternating union). These finite results independently motivate the broader equal-support interface. These are finite diagnostic counts only, not proofs that centered support is universal or that any other order is Class-1.
