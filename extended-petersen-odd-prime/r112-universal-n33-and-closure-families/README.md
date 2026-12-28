# Universal n=33, non-transversal keys and disjoint anchor families

14 new modules / 86 independently strict replayed endpoints; 315 inherited modules / 1745 inherited endpoints.

R112 extends the actual key-completion theorem of R110 and the initial rainbow-key constructions and finite certificate of R111. Included modules have identical source, compiled object and log hashes under author and independent strict replay; their proof checkpoints use only standard Lean logical axioms.

## Explicit infinite non-transversal family

At an odd k≥3, use the unswitched default odd cyclic key of R89 (choose its appropriate congruence class). Reflect the first vertex about the sum of its two neighbours, preserving the cyclic order of all other vertices. The reflected label has canonical integer representative k+2r−3 and is not any previously used vertex. The two incident lengths are exchanged. The generic raw-index transfer from slot data to rainbow order verifies this operation in the graph, rather than relying on a signed-sum condition.

At n=4k+1=3q with q≥7 prime, the reflected key now gives an actual extended Petersen graph factorization into 2k+1 perfect matchings (OddDefaultFlip.default_flip_a_factors and default_flip_b_factors). These endpoints give both congruence classes of odd k, with the minimum k bound in each case. OddDefaultNonTransversal.flip_has_full_adjacent_pair establishes a stronger generic combinatorial property: the reflection transfers the last pair's right length to the left layer without removing its left length, because the first pair is distinct. Thus the new layer contains both consecutive lengths 2a−1 and 2a for some a∈[1,k]. It is literally outside every earlier consecutive-pair transversal template, not merely different from the unswitched base key. OddSemiprimeNewFamily.odd_semiprime_nontransversal combines the cases unconditionally for every odd k≥3 compatible with the prime semiprime modulus, with an explicit valid size-k reduced-length set and actual perfect factorization. This is not a claim about isomorphism classes or universal key existence.

## An exact disjoint exponential even family

For even k=2h, h≥2, choose the consecutive-anchor construction r=0,s=h from R111 and allow arbitrary independent reflections at its high regular ranks. ConsecutiveAnchorFamily.highFamily_card proves exactly

  2^(2h−1−floor((2h+2)/3))

distinct literal connection sets; all omit the length 3 and hence are disjoint from the former dependentChoiceFamily, all members of which contain it. At n=4k+1=3q, q≥7 prime, every one is Class 1. These proofs verify legal vertex injectivity, distinct supports and actual graph transfer. The count is of literal connection sets and does not assert pairwise nonisomorphism.

### Several disjoint closure-indexed families

The preceding r=0 family is part of a more general construction. For k=2h, let R₀=floor((2h−4)/3). For every r from 0 through R₀ choose the consecutive-anchor closure at p=2r+1,t=2(r+h). Among the otherwise legal high-rank switches, exclude the at most one rank whose reflected midpoint would coincide with the closing midpoint. Each remaining subset of switches gives an actual graph. ConsecutiveAnchorClosureFamily proves exact per-r count 2^{|closureRanks(h,r)|}, pairwise disjointness of the families for distinct r, omission of the particular odd length 2r+3, and Class-1 at n=3q with q≥7 prime. The families are literal sets, not isomorphism classes.

ConsecutiveAnchorClosureUnion then proves the exact sum over 0≤r≤R₀ and the simple uniform lower bound

  (R₀+1) · 2^(2h−2−floor((2h+2)/3)),

as well as disjointness from the former dependentChoiceFamily and actual Class-1 for every new set. The independent finite regressions checked 33,562 masks and 8,901,208 key edges, and 1,035 eligible high-rank closing-midpoint collisions. These finite tests are complementary to the formal statement.

## Exact complete n=33 order

At n=33 (k=8), **every** 8-element subset R of the 16 positive reduced lengths admits an actual full extended Petersen graph factorization into 17 perfect matchings, and its chromatic index is 17. Thus all 12,870 literal balanced sets (not necessarily pairwise nonisomorphic) are formally verified in Lean. This extends R111's n=21 unrestricted result from 42-vertex to 66-vertex graphs. R111's n=33 Python witness verifier was only computational; here the universal finite cardinality and all actual graph endpoints are checked by Lean's kernel.

The proof uses 659 representative explicit indexed cyclic keys, checked in manageable kernel chunks. For each representative the finite action of folded unit multiplication modulo 33 and complementation produces its orbit. The action composition/inverse laws, subset/cardinality preservation and equality or disjointness of orbits are proved. A local folded bit-code statistic computes the sizes of all representative orbits and certifies each base representative is minimal in its orbit, with no duplicate representative codes. The sum of local orbit sizes is 12,870. The exact cover proof uses disjointness and the cardinality of the full family rather than a giant brute-force list equality. FiniteKeyCoverage33.all_sets_indexed yields an actual distinct-vertex rainbow cycle for every balanced reduced-length set. FiniteKeyBridge33.all_factors_33 and all_class1_33 then convert to the actual general graph definition and invoke the R110 completion theorem; no unsupported template premise remains.

The two Base33 checkpoints audit definitions rather than mathematical theorem endpoints; they are retained for complete source-dependency and axiom tracking. These two unrestricted orders do not imply general EPG Class-1 at every modulus. No universal next-order result is claimed.

## Scope

The unrestricted extended Petersen graph conjecture is not settled by these families. A direct rainbow-key certificate must exist for each desired connection set before R110's general layer-completion theorem applies; equal-support rainbow matchings are sufficient but still not known to exist for every arbitrary balanced partition.
