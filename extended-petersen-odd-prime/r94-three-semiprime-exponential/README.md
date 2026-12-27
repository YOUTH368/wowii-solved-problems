# Exponentially many signed connection sets at every large odd semiprime

3 new modules / 14 strict independently replayed endpoints; 128 inherited modules / 664 inherited endpoints from pinned prior packages. Lean 4.33.1, exact source/object/log byte comparisons, standard logical axioms only.

**CompositeThreePrimeExponentialFamily.three_signed_exponential_family** gives at least 2^floor(q/40)=2^floor(n/120) distinct literal connection sets for every n=3q=4k+1 with prime q≥200. Each corresponding extended Petersen graph has chromatic index 2k+1, its regular degree. **CompositeThreePrimeExponentialFamily.all_semiprime_uniform_exponential_family** combines this with R92: for every n=pq≡1 mod4 with distinct odd primes 3≤p<q and q≥200, there are at least 2^floor(n/2000) such literal connection sets.

The new proof leaves an explicit middle rank reserve by changing the unit matching. Multiples of 3 with even parity move down by two; odd multiples generally move up by two, with only two possible corrections (collision with q and the folded endpoint). The remaining nonunit q matches to 1. Every rank i=3(floor(11q/50)+j)+1 for 0≤j<floor(q/40) is admissible for the earlier even and odd rainbow keys, and neither adjacent length 2i−1,2i is protected by the matching. Arbitrary subsets of these ranks therefore yield distinct switched families. R93 supplies actual Hamilton pair graphs; no external BFM decomposition assumption remains.

Independent regressions: 397 prime q, 555,478 unit-match pairs, 27,520 safe ranks, and twelve complete signed graphs with 4,248 factors, 3,019,872 exact edges, and 1,420 pair blocks. The accompanying tests are standalone with their helper modules.

Scope: distinct literal folded connection sets, not graph isomorphism classes, arbitrary sets, all composite orders or the full conjecture. Prior art: Horák–Rosa 2005 (DOI 10.1016/j.disc.2005.03.023), 2024 workshop §3 arXiv:2411.10046, classical Bermond–Favaron–Mahéo Hamilton decomposition JCTB 46 (1989), 142–153. AI-assisted research and independent AI Lean replay do not constitute human peer review.

Replay with pinned adjacent prior packages and Mathlib; set LEAN_BIN and MATHLIB_PACKAGES then run ./replay.sh.
