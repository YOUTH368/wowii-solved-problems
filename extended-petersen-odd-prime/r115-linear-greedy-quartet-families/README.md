# Adaptive quartet placement: linear packing and a true exponential family

3 new modules / 19 independently strict replayed checkpoints; 355 inherited modules / 1990 inherited checkpoints.

R115 improves the quadratic vertex-placement budget of R114 to a linear one. It constructs actual Class-1 extended Petersen graphs at n=3q, q≥7 prime, rather than only scalar or signed-sum certificates. The unrestricted conjecture remains open.

## Improved packing theorem

Each of the first i translated quartet blocks occupies exactly four vertices, so their union U has at most 4i points. For the next local four-point set Q, a shift t is forbidden only if t=u−v for some u∈U and v∈Q. Thus there are at most 16i forbidden integer translations. In the interval of 16i+1 consecutive translation candidates, at least one is permissible. GreedyQuartetPacking.prefix_pack repeats this process, choosing a shift independently in response to the occupied vertices. The bounding intervals can overlap, but the occupied vertex sets are disjoint, which is the only required condition.

With K=k−2m, the local quartet offsets are in [0,8i+7]. Taking the translation candidate interval [K+1,K+1+16i] places all occupied vertices in the open band (K,K+2k), between the low and high core support bands, when

  24m−16 ≤ 2k−1.

For even k=2h this replaces R114's quadratic packing requirement by the linear budget 24m−16≤4h−1. The separate core and length-partition requirement remains 1≤m and 3m+1≤h. GreedyQuartetScalar proves injectivity and the actual cyclic edge equations for arbitrary allowed translations, then builds the IntegerSlotTransfer certificate. Translations do not change the quartet directions; hence the same literal connection-set family from R114 retains its exact 6^m count.

## Exact exponential bound in the modulus

For every h≥4, choose m=floor((h+3)/6). Both the linear placement and core constraints hold. If n=8h+1=3q with q≥7 prime, every literal layer in multiFamily(h,m) is Class 1. GreedyQuartetActual gives actual full perfect-matching decompositions and chromatic index 2k+1. The family size is exactly

  6^floor((h+3)/6) = 6^floor((n+23)/48).

These are distinct literal reduced-length sets, not necessarily nonisomorphic graphs. This is a true exponential family of directly constructed keys at every compatible semiprime modulus, rather than an exponential count in sqrt(n). It does not assert that every balanced connection set has a key, that all other previous constructions are disjoint, or that every graph order is covered.

## Verification

All three included modules are strict Lean author/independent replays with matching source, object and logs and standard axioms only. An additional independent finite diagnostic checks 3,771 boundary keys and 1,953,540 key edges, plus 72 full semiprime graphs with 7,656 perfect matchings and 2,059,944 literal graph edges; it does not substitute for the general proof.
