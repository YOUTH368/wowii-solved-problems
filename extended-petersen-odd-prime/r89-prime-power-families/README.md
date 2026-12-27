# Prime-power Petersen graph families and exponentially many connection sets

R89 contributes **14 Lean modules / 59 independently checked endpoints**. Replay includes 87 prior source modules / 467 historical endpoints in the adjacent, unchanged R88 package. All new source, compilation object and compiler log bytes agree with an independently rerun build. No unproved external Hamilton-decomposition premise is used for the graph endpoints.

## Explicit prime-power matching

Write n=p^e=4k+1 for an odd prime p. For a positive folded nonunit a, write a=p^t v, 1≤t<e, p∤v, M=p^(e−t), and B=p^(e−1). Match a to b=B−M+v. Because 0<v<M/2, b is a positive folded unit, has the same parity as a, and p^t b ≡ a (mod n). Distinct valuations occupy disjoint intervals (B−M,B−M/2); equal valuations give distinct b. The R88 explicit divisor snake scaled by b decomposes the actual pair of directions into two Hamilton cycles. All remaining units are individual Hamilton cycles. The matched rainbow transfer combines these cycles into exact graph 1-factorizations with the prescribed keys.

The actual graph-level endpoint `CompositeOddPowerEPG.power_mod_four_odd_partition_chromaticIndex` covers **every odd prime power n=p^e≥9 satisfying n≡1 (mod 4)**, with S the odd positive folded lengths. The exact chromatic index is 2k+1=(n+1)/2, including both even and odd k; n=5 (Petersen exception) is excluded. The complete actual graph proof needs no external BFM, key, matching or one-unit assumption. No claim about arbitrary connection subsets or the general Horák–Rosa conjecture. An independent full finite regression on 10 graphs, including n=81,125,625,729, checked 996 exact factors and 517,200 edges; the tests are supplementary to the infinite Lean proof.

## Exponentially many distinct literal connection sets at n=p²

For p≥100 prime, `CompositeSquareExponentialFamily.square_explicit_exponential_family` constructs exactly 2^((p/100)*(p/2)) different literal connection subsets (integer division). Each associated graph is Class 1. Safe switches in the alternating rainbow key protect both the nonunit lengths and quotient partners. The connection set determines all switched bits, giving exact cardinality; this is NOT a count of distinct graph isomorphism classes.

## Exponentially many general prime-power connection sets (even k)

For n=p^e≡1 (mod 8), B=p^(e−1)≥100, the same signed-switch principle protects every valuation partner below B. `CompositePowerExponentialFamily.power_explicit_exponential_family` constructs exactly 2^((B/100)*(p/2)) distinct literal connection sets with chromatic index (n+1)/2. This is exponential in n, including fixed p=3 along growing even exponents. The signed result currently covers n≡1 mod8; the default result covers all n≡1 mod4. Literal connection sets are not counted as nonisomorphic graph classes. Independent actual numerical key and closure tests checked 32 switched keys, 256,368 key vertices, 483 safe ranks across eight moduli.

## Prior art and scope

Horák and Rosa, Extended Petersen graphs, Discrete Mathematics 299 (2005), 129–140, https://doi.org/10.1016/j.disc.2005.03.023; 2024 Workshop on Cycles and Colourings §3, https://arxiv.org/html/2411.10046v1#S3. The general cyclic Hamilton decomposition for connected 4-regular graphs is a classical result of Bermond–Favaron–Mahéo, JCTB 46 (1989), 142–153, https://doi.org/10.1016/0095-8956(89)90040-3. We do not claim its novelty. The explicit valuation matching, signed-family injection and resulting exact graph factorization are the contributions here. Targeted public searches on 2026-12-27 did not locate an exact same family theorem; this cannot exclude private work. AI-assisted research and independent formal replay are not human peer review.

Reproduction: check out this directory with the adjacent R88 package. Set `MATHLIB_PACKAGES` to the pinned built Mathlib package directory (pins in R88), `LEAN_BIN` to Lean 4.33.1 and run `./replay.sh`.
