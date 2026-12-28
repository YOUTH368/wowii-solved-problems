# R143 — Prescribed-edge Hamilton decompositions for arbitrary three-primary exponents

This incremental release extends the marked Hamilton-decomposition and extended Petersen graph results at three-times moduli to arbitrary positive exponents of 3, including pure powers. It uses an independently placed short-packet construction and a flexible arithmetic partition.

## Main finite and eventual statements

Let $n=3^a m=4k+1$, where $a\ge1$, $m$ is odd and $3\nmid m$. Put $t=3^{a-1}m=n/3$ and $H=3^{a-1}\varphi(m)$. For $m>1$, define the finite integer

$$
Q=\#\{s:s\mid t,\ s>1,\ \varphi(s)/2\text{ is odd}\}.
$$

Equivalently, the actual Lean definition `PrimarySelected.Q t` counts proper positive divisors $d\mid t$, $d<t$, with $\lfloor\varphi(t/d)/2\rfloor$ odd. Since $t$ is odd and $t/d>1$, this halving is exact.

If

$$
5\varphi(m)>4m,\qquad 5H-4t+4\ge4Q,
$$

then **every** $k$-element subset of folded directions $\{1,\ldots,2k\}$ admits a keyed Hamilton decomposition for **every** prescribed origin of its direction edges. A keyed decomposition partitions the circulant edges into Hamilton cycles, one per direction, with each prescribed edge in its own assigned cycle; the prescribed edges need not be vertex-disjoint. See `PrimaryActual.mixed_keyed_layer`.

For **pure powers of 3**, i.e. $n=3^a=4k+1$, the same finite statement holds without either totient inequality, by `PrimaryActual.pure_keyed_layer`. This covers the allowed positive even exponents $a$.

There is an absolute bound $N$ such that for every $n\ge N$ in either of these domains, every balanced extended Petersen graph on $2n$ vertices has chromatic index exactly $2k+1$ (Class 1). Its two cyclic layers use complementary $k$-element direction sets, with matching spokes between equal labels. The threshold is uniform over exponents, cofactors and literal connection sets satisfying the displayed hypotheses. There is no local-decomposition or supplied-key premise, and no explicit numerical threshold is claimed. The actual endpoints are `PrimaryActual.eventual_mixed_class1` and `PrimaryActual.eventual_pure_class1`.

For $a=1$ and $m>1$, the separate [R136 fixed release](https://github.com/YOUTH368/wowii-solved-problems/tree/669959302eea4dc68e29b1ffab346f2853d7c58e/extended-petersen-odd-prime/r136-marked-hamilton-three-times-moduli) gives a sharper finite condition: $5\varphi(m)>4m$ and $5\varphi(m)-4m+2\ge 2Q_0$, where $Q_0$ counts odd half-totients of quotients $m/d$ for $1<d<m$, $d\mid m$. Do not replace that theorem with the stronger sufficient hypothesis of R143 when $a=1$.

## New local construction and method

For $n=4k+1$, normalized directions $1,b,c$ with distinct odd divisors $b,c\ge3$ of $n$, if both quotients $n/b,n/c\ge7$, every choice of three marked edges admits a keyed Hamilton decomposition into three cycles. See `IndependentMarks.normalized_keyed` and `PrimaryActual.short_block_keyed` (unit and folding transport). This removes the earlier shared-translation bound from this restricted normalized-divisor case.

The proof places two alternating rectangle-switch packets independently. For $b>c$, the distinct odd quotients imply $b\le n/7$ and $c\le n/9$, so $3b+5c<n$. This provides disjoint packet intervals with room to preserve each marked nonunit edge and the marked unit wrap edge. The packet switches merge the separate directional cycles and preserve the full unit Hamilton path.

The finite arithmetic step groups the multiples of 3 by actual gcd. It uses full odd-sized classes for cross-pairs where needed, unit centres for classes involving other prime factors, and a flexible allocation of pure-three gcd classes to the remaining compatible centres. Leftover nonunits pair with unit centres and leftover units form singletons. The exact partition statements are `PrimaryPartition.mixed_partition` and `PrimaryPartition.pure_partition`; the flexible finite allocator is `PrimaryFlexible.allocatePureFamily`. R136's actual common-gcd blocks and the R121 eventual common-support rainbow-key theorem then give the actual graph endpoint.

**Scope:** no general solution of the unrestricted extended Petersen conjecture is claimed. The local packet theorem is for normalized divisor directions at $n=4k+1$ and quotients at least 7, not arbitrary six-valent circulants. The global mixed theorem is conditional on the exact arithmetic inequalities above, while the pure-three theorem needs no such condition. Elementary fixed-radical eventual consequences of the sufficient inequality are paper-level corollaries, not separately included as fresh Lean endpoints in this release.

## Exact verification and replay

A different reviewer independently rebuilt **18 current modules / 69 printed axiom checks** from the frozen author sources in an isolated build path. Every one of the **54 source/object/log hashes** matched exactly. All checks give only subsets of the standard axioms `propext`, `Classical.choice`, `Quot.sound` (including axiom-free checks); no incomplete proof or nonstandard axiom was introduced. Counts are printed axiom-dependency checks, not 69 distinct major mathematical theorems.

This incremental build reused **93 independently rebuilt R136 modules** whose exact source/object hashes were checked again, and **314 earlier independently verified project modules** with their exact source/object hashes. Neither of these dependency sets was rebuilt in R143. There were no current author project objects in the isolated R143 build. External Mathlib packages were pinned. The current exact sources, author and independent logs, expected objects and log hashes, order and original relative source arguments are documented in [verification/EXACT-BUILD-HASHES.tsv](verification/EXACT-BUILD-HASHES.tsv). Historical references are in [verification/R136-OBJECTS.tsv](verification/R136-OBJECTS.tsv) and [verification/HISTORICAL-OBJECTS.tsv](verification/HISTORICAL-OBJECTS.tsv). No compiled binary objects are distributed here.

Use Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6; original platform x86_64 Linux) and prebuilt Mathlib packages pinned in [external-pins.txt](external-pins.txt). Obtain the R136 exact objects using the R136 replay instructions at its fixed commit, and retain the older exact objects from the earlier reproducibility packages, including [R121](https://github.com/YOUTH368/wowii-solved-problems/tree/5cef5698ebcf38655310ba12478df48abbc9dcad/extended-petersen-odd-prime/r121-eventual-rainbow-keys-and-class1) and [R125](../r125-exact-arithmetic-matching-thresholds).

```sh
sha256sum -c SHA256SUMS
export LEAN_BIN=/path/to/lean
export MATHLIB_PACKAGES=/path/to/pinned/.lake/packages
export R136_LEAN_PATH=/path/to/r136-replay/r136-arithmetic:/path/to/other/r136/object/directories
export HISTORICAL_LEAN_PATH=/path/to/earlier/exact/objects:/other/earlier/object/directories
./replay.sh --check-only
./replay.sh --out /new/empty/directory
```

List all required R136 object directories in `R136_LEAN_PATH`. The paths are checked in lookup order; any shadowed object with different bytes is rejected. The replay reconstructs the exact relative module arguments and compiles with `-j1 -DElab.async=false -DwarningAsError=true`, compares every current source/object/log hash, and prioritizes the newly built current modules. `--check-only` verifies the distribution, both proof logs, toolchain/package pins, all 407 prior object hashes and lookup order; it does not run Lean compilation. A fresh replay of the R143 package is incremental, not a fresh rebuild of all 407 historic modules.

## Related results

The extended Petersen conjecture is due to P. Horák and A. Rosa, *Extended Petersen graphs*, Discrete Math. 299 (2005), 129–140 ([DOI](https://doi.org/10.1016/j.disc.2005.03.023)). Ordinary Hamilton decompositions are distinct from the present marked-edge requirement: compare J.-C. Bermond, O. Favaron and M. Mahéo, *Hamiltonian decomposition of Cayley graphs of degree 4* ([DOI](https://doi.org/10.1016/0095-8956(89)90040-3)); M. Dean, *Hamilton cycle decomposition of 6-regular circulants of odd order* ([DOI](https://doi.org/10.1002/jcd.20118)); E. E. Westlund, J. Liu and D. L. Kreher, *6-regular Cayley graphs on abelian groups of odd order are hamiltonian decomposable* ([DOI](https://doi.org/10.1016/j.disc.2009.03.043)). R. Javadi and M. Miralaei treat a different, dense complete-graph rainbow decomposition problem ([DOI](https://doi.org/10.1016/j.disc.2025.114676)).

R121 established the eventual equal-support rainbow-key theorem; R125 the exact compatible-pair matching thresholds; R136 the common-gcd and restricted unequal-divisor marked decompositions and sharper $a=1$ arithmetic criterion. R143 uses a new independent-placement bound and arithmetic allocation for arbitrary three-primary exponents. No priority claim regarding unpublished work is made.

Lean code retains the repository MIT license; original mathematical expository material is CC BY 4.0. Earlier dependencies retain their own licenses and attributions, including the separately maintained Apache-2.0 Norin–Steiner matching port. No private manuscript is included.
