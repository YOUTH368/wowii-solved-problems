# Universal one-unit Hamilton pair and arbitrary-composite graph families

5 new modules / 27 strict independently replayed endpoints; 144 inherited modules / 757 inherited endpoints from pinned prior packages. Lean 4.33.1, exact source/object/log byte comparisons, standard logical axioms only.

**CompositeUniversalOneUnit.universal_one_unit** closes the classical one-unit Hamilton pair condition at every n=4k+1>1. A nonzero nonunit direction is folded by sign, divided by its gcd with the modulus, and then reconstructed by the explicit divisor or general nonparallel twist decomposition of the earlier packages. Unit scaling and sign restoration handle every legitimate pair containing a unit. The result supplies actual edge-disjoint Hamilton permutations and exact edge-orbit partition, without an external BFM assumption.

**CompositeUniversalTotientEPG** now proves arbitrary-modulus rainbow-key graph factorization under total-modulus totient threshold phi(n)≥3k+k mod 2, or individually under at most floor(k/2) nonunits in each prescribed layer. Previously conditional signed even (independent/dependent) and odd key families are now unconditional under their stated key and arithmetic conditions.

**CompositeSparseSupportEPG.parity_count_default_chromaticIndex** gives optimal chromatic index 2k+1 for the literal odd/even folded connection split whenever each parity layer contains at most floor(k/2) nonunits. The exact existence of same-parity matching is characterized by those cardinalities. An elementary prime-support sufficient condition is sum_{p|n} (floor(k/p)+1)≤floor(k/2), where the sum runs over distinct primes. In particular, if at most s distinct prime factors all satisfy p≥2s+1 and k≥2s(2s+1), the default split has optimal chromatic index. This permits every combination of factor exponents; for example any support of at most three distinct primes at least seven, with k≥42.

Independent regressions: actual factorizations at n=1001=7·11·13 and n=1309=7·11·17, both outside the stronger whole-modulus totient threshold, verify 1,156 factors, 1,358,896 exact edges, and 314 paired blocks. Arithmetic tests covered 3,748 moduli, 2,662,484 nonunit lengths and 2,299 sparse-support cases. The included scripts are standalone with their helpers.

Prior art: Horák–Rosa 2005, DOI 10.1016/j.disc.2005.03.023; 2024 workshop §3 arXiv:2411.10046; classical Bermond–Favaron–Mahéo Hamilton decomposition JCTB 46 (1989), 142–153, DOI 10.1016/0095-8956(89)90040-3. The universal one-unit property is a verification of a classical known theorem, not claimed mathematical novelty. The graph conclusions concern explicit rainbow keys and arithmetic sufficient conditions, not arbitrary connection sets or a solution of the unrestricted conjecture. AI-assisted proof and independent AI Lean replay are not human peer review.

Replay with pinned adjacent prior packages and Mathlib; set LEAN_BIN and MATHLIB_PACKAGES then run ./replay.sh.
