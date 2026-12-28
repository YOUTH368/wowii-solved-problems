# R125 — Exact arithmetic matching thresholds

This release records a completed major finite extremal theorem in the folded cyclic generating graph, together with a general product-measure inequality and a separate extended Petersen graph application. The arithmetic theorem does not depend on the earlier rainbow-key theorem.

## Main results

For odd $n=Mm$, $M=\operatorname{rad}(n)=p_1\cdots p_r>1$ with $p_1<\cdots<p_r$ odd primes, define $N=(n-1)/2$, $M_j=p_1\cdots p_j$, and

$$
\delta=\min_{1\le j\le r}\frac{\varphi(M_j)-1}{M_j},\qquad
\Lambda=M(1-\delta),\qquad
D=2\lfloor m\Lambda/4\rfloor .
$$

Join distinct vertices $a,b\in\{1,\ldots,N\}$ exactly when $\gcd(a,b,n)=1$. If $m\ge 2^r+1$, the following are proved:

* For each positive even $K\le N$, **every** induced $K$-vertex subgraph has a perfect matching if and only if $K\ge D$.
* For each odd $K\le N$, every $K$-set admits a reserved unit and a perfect matching after deleting it if and only if $K-1\ge D$.
* The nonunit count is $B=N-m\varphi(M)/2$, and for even $B<K\le N$ the worst minimum unmatched-vertex count is exactly $\max(0,D-K)$. The proof supplies both the universal upper bound and an attaining actual vertex set.
* At fixed radical, the threshold density tends to $1-\delta$ as $m\to\infty$.
* For $n=4k+1$, $m\ge\max(5,2^r+1)$, all balanced direction sets admit compatible pairs (and a reserved unit if $k$ is odd) if and only if $2(\varphi(M_j)-1)>M_j$ holds for all prefixes.

The general Boolean theorem considers coordinatewise probabilities $0<l_i<h_i<1$ and gives the exact minimum of $\mu_h(F)-\mu_l(F)$ over nonempty proper increasing families. The minimum is taken over principal conjunctions and disjunctions and these are all equality cases. A heterogeneous cross-intersecting sum theorem (with complete equality cases) follows.

Major formal endpoints:
* RealBooleanMeasure.gap_lower, gap_equal_iff, gap_attained, cross_general_bound, cross_general_equal_iff, cross_sum_attained.
* ExplicitGcdThreshold.lambda_eq, universal_even, universal_odd, exact_barrier.
* ExplicitDeficiency.nonunit_count, literal_worst_defect (actual minimum over Mathlib graph matchings).
* ThresholdCorollaries.density_limit, balanced_criterion.

The exact finite formula is proved under the displayed repeated-radical bound; it is not an unrestricted squarefree-modulus theorem.

## Optional EPG application

The four separate bridge modules give an actual HasChromaticIndex endpoint for the extended Petersen graph. Under the exact radical, $n=4k+1$, $m\ge\max(5,2^r+1)$, and prefix inequalities above, EventualPrefixClassOne.eventual_class1_of_prefix_test proves that for all sufficiently large orders every literal balanced connection set has chromatic index $2k+1$. The existential order threshold is uniform over the radicals and literal layer sets that meet these hypotheses. No supplied-key assumption remains, by the previously proved [R121 rainbow-key theorem](https://github.com/YOUTH368/wowii-solved-problems/tree/5cef5698ebcf38655310ba12478df48abbc9dcad/extended-petersen-odd-prime/r121-eventual-rainbow-keys-and-class1).

A failure of the prefix condition shows failure of universal compatible pairing, **not** failure of an extended Petersen graph edge-colouring. No claim is made about arbitrary composite moduli outside the stated domains or all small orders.

## Exact verification

The fresh isolated **core** comprises 43 modules / 271 printed axiom checks: 40 new modules / 241 checks, plus 3 older support-count modules / 30 checks recompiled from source (CompositeFoldedCounts, CompositeSupportBridge, FoldedCompatibilityCounts). There are no author project objects in the independent core build. All 129 source/object/log hashes matched byte-for-byte.

The optional EPG addendum comprises four new modules / ten checks independently recompiled against the fresh core and hash-verified prior R121 dependency objects. Its transitive historical dependency graph contains 314 unique earlier modules; two used the fresh core objects and the remaining 312 unique objects were verified against prior source/object manifests, **not freshly recompiled this round**. One object had two byte-identical earlier reference paths (313 path records; 312 unique modules). All 12 new bridge source/object/log hashes matched.

Total: 44 new modules / 251 checks; including the three earlier core dependencies, 47 freshly compiled modules / 281 checks. All 141 source/object/log hashes matched. The checks are reported axiom dependency printouts, not a claim of 281 separate major theorems. Only standard axioms propext, Classical.choice, Quot.sound (or subsets, including no axioms) occur. No new proof axioms or incomplete proofs were introduced.

The source relative arguments, required working directories, complete expected source/object/log hashes and counts are in [verification/EXACT-BUILD-HASHES.tsv](verification/EXACT-BUILD-HASHES.tsv); author and independent logs are attached. No compiled binary objects are distributed here.

## Source-only core replay

Use Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, original replay on x86_64 Linux) and prebuilt Mathlib packages pinned in [external-pins.txt](external-pins.txt). Run:

    sha256sum -c SHA256SUMS
    export LEAN_BIN=/path/to/lean
    export MATHLIB_PACKAGES=/path/to/pinned/mathlib-parent/.lake/packages
    ./replay.sh

The core replay reconstructs the exact relative module invocation paths, compiles with -j1 -DElab.async=false -DwarningAsError=true, and compares every recorded source/object/log hash. It does not require any earlier project artifacts or the optional EPG graph modules. Use --out /new/empty/directory to retain output objects, or --check-only for distribution and package-pin checks without compilation. The expected byte hashes refer to the original pinned toolchain/platform.

The optional bridge can be replayed with ./replay.sh --epg after setting HISTORICAL_LEAN_PATH to the colon-separated directories containing the **exact prior verified** dependency objects listed in [verification/HISTORICAL-OBJECTS.tsv](verification/HISTORICAL-OBJECTS.tsv). The historical tree is pinned at the R121 commit linked above; the source and object digests and prior release rounds are recorded in the table. Reuse the historical source/replay procedures and their pinned dependency objects (including the separately maintained, Apache-2.0-licensed Norin–Steiner near-perfect matching port). A fresh replay of all historical modules is not attempted by this addendum. The script checks every historical object hash before using it, rejects other bytes, and prioritizes the newly recompiled core. Exact historical objects are not included in this source-only release.

## Mathematical approach and prior work

See [proof summary](proofs/threshold-proof-summary.md). The radical support partition and unfolded class sizes are known; see K. Samant and A. Satyanarayana Reddy, [Spectral Bounds of the Generating Graph of Z_n](https://arxiv.org/abs/2501.09771), Theorem 2.0.1. We use the classical Tutte–Berge formula (Lovász–Plummer, *Matching Theory*, 1986). The additive extremal value for homogeneous (including different constant) biases at most 1/2 is covered by Gupta–Mogge–Piga–Schülke, [Theorem 1.4](https://doi.org/10.1112/blms.12803). Suda–Tanaka–Tokushige treat the distinct product objective in their [measure-based cross-intersection paper](https://doi.org/10.1007/s10107-016-1106-3). The present contribution is the coordinatewise heterogeneous gap/equality theorem and the exact arithmetic induced matching thresholds, not the known radical classes, duality or Tutte theorem.

Lean sources retain the repository's MIT license; original mathematical expository material is CC BY 4.0. Earlier dependencies retain their respective licenses and attributions. No priority claim about unpublished work is made.
