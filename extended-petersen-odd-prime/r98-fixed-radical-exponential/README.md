# Exponential composite-order families at any fixed prime support above half totient density

3 new modules / 14 strict independently replayed endpoints; 158 inherited modules / 832 inherited endpoints from pinned adjacent packages.

**CompositeFixedRadicalFamily.fixed_prime_support_exponential**: let n=4k+1 have exact prime support S, D=∏_{p∈S}p and A=∏_{p∈S}(p−1). If D<2A and k≥max(32,16D,D²), the construction gives exactly 2^floor(n/(64D)) distinct literal connection sets, each producing an extended Petersen graph with optimal chromatic index 2k+1. The condition is equivalent to φ(n)/n>1/2; it is invariant under changing the positive prime exponents on the fixed support. This generalizes the previously special dense radical 285 example to any qualifying support.

The proof combines the exact parity capacity with a support-periodic high rank progression. A reserve of L=floor(k/(16D)) safe switches fits the capacity because n=DM, 2φ(n)≥n+M, I(n)≤D, M≥4D and 8L≤M. The ranks D(floor(k/D)−L+j)+1 have both adjacent lengths coprime to n. The previously checked constructive one-unit pairing and actual signed rainbow factorization deliver the graph conclusion, without an external BFM assumption.

Independent arithmetic regression: 3,408 qualifying moduli and 40,226 sampled reserve ranks. Full actual graph n=2025, prime support {3,5}, all two reserve switches, 1,013 factors and 2,051,325 exact edges with 472 Hamilton pair blocks.

Scope: literal connection set count, not nonisomorphism. Sufficient half-density threshold, not graph necessity. Prior Horák–Rosa balanced prime cases and classical BFM theorem are acknowledged; the general conjecture remains open. See the scope note for exact assumptions and literature limitations. No claim of independent human peer review.

Replay with pinned adjacent prior packages and Mathlib; set LEAN_BIN and MATHLIB_PACKAGES then run ./replay.sh.
