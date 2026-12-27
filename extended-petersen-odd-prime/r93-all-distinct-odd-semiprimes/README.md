# All distinct odd-prime semiprime orders: literal odd/even split

8 new modules / 37 strict independently replayed endpoints; 120 inherited modules / 627 inherited endpoints from pinned prior packages. Lean 4.33.1; exact source/object/log byte comparison; standard logical axioms only.

**CompositeAllSemiprimeDefault.all_semiprime_default** proves that for any distinct odd primes 3≤p<q, n=pq=4k+1, the extended Petersen graph with the literal positive odd folded connection lengths has chromatic index 2k+1, its regular degree. This fills the remaining p=3 case of the R92 default family. It does not assert all connection sets, all composite orders, or a full solution of the Horák–Rosa conjecture.

The key new local construction is two explicit Hamilton cyclic permutations for directions {3c,1} at n=3q, 0<2c<q and gcd(c,q)=1. The first reverses two intervals of the ordinary unit cycle. The second traverses three rows of cyclic columns, with the row-1 column 1 moved to the final vertex. The two cycles have complementary canonical edge-origin classes and therefore exactly partition both direction orbits. This actual local result does not require q prime, merely q≥7. For prime q, after sign folding and unit scaling, all legitimate direction pairs containing a unit admit actual pair decompositions. For q≥11, an explicit injective same-parity unit matching completes the literal odd/even graph; q=7 (n=21) is handled by a concrete finite Hamilton/factorization certificate checked by the Lean kernel. No external BFM theorem or assumed matching remains.

Regression: 2,275 folded gcd-3 direction pairs (1,364,430 edges), twelve actual complete graph factorizations (960 factors, 193,464 edges), a separate concrete n=21 certificate, and an independent 1,299-pair test (833,454 edges). See the proof scope and test files. The computational tests supplement but do not replace the fully formal general theorem.

Prior art: Horák–Rosa 2005 (DOI 10.1016/j.disc.2005.03.023), 2024 workshop §3 arXiv:2411.10046, and classical Bermond–Favaron–Mahéo Hamilton decomposition JCTB 46 (1989), 142–153. The result is an explicit constructive formalization and extension of this repository's family, not a claim of first-ever Hamilton decomposition or first-ever solution of the full conjecture. AI-assisted proof and exact independent AI Lean replay are not human peer review.

Replay with the adjacent pinned prior packages and Mathlib; set LEAN_BIN and MATHLIB_PACKAGES then run ./replay.sh.
