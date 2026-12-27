# Actual-family isomorphism quotient and stronger uniform growth

10 new modules / 49 strict independently replayed endpoints; 246 inherited modules / 1385 inherited endpoints.

Let n=4k+1. Counts concern the exhibited Class-1 extended Petersen graph families, not every graph or every possible connection set. Literal-set counts and nonisomorphic counts are separated.

**Exact ceiling quotient.** CompositeActualFamilyQuotient constructs actual pairwise nonisomorphic representatives G within each of the complete even family and broad odd family, with |G|≥ceil(M/φ(n)) for exact literal family size M: productCount for even k=2h, explicit closedCount for 3|n, and 2^oddExponent for odd k. Every representative has admissible positive lengths, exactly k directions, and optimal chromatic index 2k+1. The only classification hypothesis is the explicit CirculantMultiplierProperty; the EPG-specific reduction was proved R104.

**Unified closed even count and uniform growth.** CompositeExplicitNonisoGrowth.productCount_explicit gives the complete even template exact count: for 3∤n, 2^(h−d)3^d, d=⌊h/3⌋−⌊(2h+2)/9⌋; for 3|n the R105 closed formula 2^(h−c−g−u−2v)3^(g+u)5^v. The corresponding exact ceiling quotient is formalized. For every k≥2, the unconditional literal admissible Class-1 family has at least 2^(⌊7k/16⌋−4) members (natural truncated exponent). If the multiplier premise holds and k≥384, the same representative family has at least 2^(⌊3k/8⌋) pairwise nonisomorphic graphs, simultaneously retaining the sharper ceiling lower bound ceil(2^(⌊7k/16⌋−4)/φ(n)).

Paper-level leading logarithmic coefficients of the exact constructed literal families, derived from their finite floor formulas, are 2/3 (odd k, 3∤n), 5/9 (odd k, 3|n), 1/2+(log₂3−1)/18 (even k, 3∤n), and 5/12+(log₂3−1)/27+(log₂5−2)/108 (even k, 3|n). Remainders are O(1). Under the multiplier premise the representative quotient loses only O(log k) in the logarithm, preserving these leading coefficients. These are paper-level asymptotic derivations, not formalized analytic limit statements. The finite integer bounds above are strict Lean endpoints.

**The premise cannot be dropped indiscriminately.** CompositeMultiplierCounterexample25 proves at n=25,k=6 that R={1,4,5,6,9,11} and S={1,4,6,9,10,11} give isomorphic circulants and EPGs, yet no folded multiplier/complement relates them. Both classification predicates fail there. Strict finite kernel checks (not native_decide) certify the actual witness. It illustrates known nonsquarefree failure, not a novelty claim or a claim of membership in these Class-1 templates.

Prior art and scope: the classical squarefree undirected circulant multiplier theorem is stated in Horák–Rosa §2.1, Discrete Mathematics 299 (2005), 129–140, DOI 10.1016/j.disc.2005.03.023. Its squarefree consequence is paper-level; Lean keeps CirculantMultiplierProperty explicit. Horák–Rosa §2.2 and Orel JCTB 169 (2024), 406–429, DOI 10.1016/j.jctb.2024.07.004 already establish related layer/spoke uniqueness, so R104 is auxiliary independent formalization. BFM is credited (DOI 10.1016/0095-8956(89)90040-3), internally formalized in odd cyclic specialization R101. No claim of solving unrestricted EPG or unconditional nonisomorphic classification for arbitrary nonsquarefree n.

Replay with pinned adjacent packages and Mathlib; set LEAN_BIN/MATHLIB_PACKAGES then run ./replay.sh.
