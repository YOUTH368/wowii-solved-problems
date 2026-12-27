# General composite-order exponential families via exact matching capacity

9 new modules / 48 strict independently replayed endpoints; 149 inherited modules / 784 inherited endpoints in pinned adjacent prior packages. Lean 4.33.1, exact source/object/log comparisons, standard logical axioms only.

**CompositeExactParityCapacity.parity_capacity_iff** gives exact same-parity unit matching supply for a reserve of L eligible ranks: phi(n)≥2k+2L+I(n), where n=4k+1, I=0 if some prime factor is 1 modulo 4, otherwise I=2^omega(n). It follows from the exact even/odd folded unit counts (phi±I)/4. At L=0 this is the exact unit matching criterion, not a necessary condition for a Class-1 graph.

**CompositeScalarReserveFamily.scalar_reserve_exponential** gives exactly 2^L distinct literal connection sets in the constructed family when L eligible high-band unit-pair ranks fit that exact supply. **CompositeGeneralReserveFamily.sparse_support_exponential** gives at least 2^floor(n/128) such sets whenever n has at most s distinct prime factors, all p≥4s+1, and k≥128(s+1). Arbitrary factorization exponents are allowed; the general theorem also has an explicit distinct-prime sum version with no uniform lower bound on the factors.

**CompositeDenseRadical285.dense_radical_285_exponential** proves an infinite family with prime support exactly {3,5,19}, n=285M=4k+1, k≥4560, with all prime exponents permitted and totient density only 48/95. It constructs exactly 2^floor(n/18240) literal Class-1 connection sets.

The mechanism is a globally reserved set of adjacent unit-length pairs before matching every nonunit into the remaining same-parity units. Every subset of high admissible rank switches can be made independently. Prior actual one-unit Hamilton pair decomposition supplies the graph factorization without external BFM assumptions. The scalar criterion works even when the simpler rank union bound fails. For example the independently computed n=85085=5·7·11·13·17 has 698 high safe ranks and scalar reserve capacity 1769, hence a family of 2^698 literal connection sets. This numerical instance does not enumerate those full graphs.

Independent finite tests: 6,218 moduli and 1,573,138 safe unit pairs; scalar checks of 2,469 moduli and 1,105,323 matched pairs; four complete signed n=1001,1309 graph factorizations, 2,312 perfect factors, 2,717,792 exact edges and 628 paired blocks. Tests supplement the strict formal theorems.

Prior art: Horák–Rosa 2005, DOI 10.1016/j.disc.2005.03.023, §2.6/Theorem 7 proves a balanced family at prime n and even k, with an exponential nonisomorphism remark. This work instead counts literal connection sets at a broader explicit composite-order family. The classical BFM Hamilton decomposition theorem (JCTB 46 (1989), 142–153) is not claimed new. Targeted public searches did not find the same exact arbitrary-composite reserve bounds; no absolute originality or unrestricted conjecture claim is made. See the scope note for exact comparison and literature sources. AI-assisted research and independent AI Lean replay are not human peer review.

Replay with pinned adjacent prior packages and Mathlib; set LEAN_BIN and MATHLIB_PACKAGES then run ./replay.sh.
