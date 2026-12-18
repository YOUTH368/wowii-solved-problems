<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §61: the universal cusp profile and its critical-scale tilt

[Steinerberger §61](https://faculty.washington.edu/steinerb/openproblems.pdf#page=57) asks about an emerging universal shape for the functions
`f_n(x) = Σ_{k=1}^n |sin(πkx)|/k`.
The [earlier paper](https://arxiv.org/abs/1610.04090) establishes rational local minima and their scale; the theorem here addresses the shape of the scaled graph.

For coprime integer parameters p,q with q positive, let q grow and q²/n tend to zero. The Lean theorem `Stein61.nearCusp_parabolic_limit` gives, for every fixed real |u| ≤ 1,
```text
q² [f_n(p/q + u/(nq)) − f_n(p/q)]  →  π|u| − πu²/2.
```
The limit does not depend on the numerator. The separate `Stein61.nearCusp_quantitative` bounds the approximation error explicitly on the entire interval. The proof expands the original absolute-sine sum without crossing a cusp in terms whose residue is nonzero. It then uses coprime residue permutations and a bound on the weighted remainder of a periodic sequence.

## All bounded scaled windows

For every bounded sequence of real u, the same subcritical scaling is uniformly approximated by the explicit profile

```text
Ψ(u) = π ∫₀¹ {ut}(1−{ut})/t dt,
```

where braces denote fractional part. The difference between the actual scaled graph and Ψ(u) is at most
`(q²/n)(4π|u|+(πu)²/q) + π⁴|u|/(16q²)`.
This is the exact formal bound `Stein61.nearCusp_global_window_quantitative`; the varying-parameter limit is `Stein61.nearCusp_all_bounded_windows`. A semiconvex estimate for each sine phase controls the shifted mesh, followed by a uniform sinc-based approximation of the residue grid. On the first window |u|≤1, Ψ(u)=π|u|−πu²/2.

## Critical regime and sharpness of universality

For the numerator p = 1, let q→∞, q²/n→L, and (n mod q)/q→ρ. The theorem `Stein61.nearCusp_one_critical_limit` gives the limit
```text
π|u| − πu²/2 + L u sin(πρ).
```
For two sequences with even q, namely n=q² and n=q²+q/2, the ratio q²/n tends to 1 in both. Nevertheless the limiting profiles differ by u. `Stein61.nearCusp_critical_distinct_windows` verifies these two sequences directly. Thus the universal first-window limit need not persist when n is only a constant multiple of q².

In the regime q²/n→0, `Stein61.nearCusp_parabolic_uniform_error` also covers arbitrary varying sequences of parameters |u|≤1. The more general theorem `nearCusp_arbitrary_critical_uniform_mod` covers arbitrary coprime natural numerators and denominators in the first window |u|≤1. Define
```text
T_i = (1/q_i) Σ_{1≤k≤n_i mod q_i} cos(π {k p_i/q_i}).
```
If q_i→∞, q_i²/n_i→L, and T_i→T, the limiting curve uniformly on |u|≤1 is `π|u|−πu²/2+πuLT`. This does not assume that T_i converges for every parameter sequence. For p=1 the preceding formula supplies its limit explicitly under the remainder-ratio hypothesis. The subcritical theorem covers all bounded windows; the general critical theorem is only for the first window. The work used AI assistance; no claim of priority.

## All attainable critical profiles in the first window

Fix a positive finite real L. At q→∞ and q²/n→L, the set of functions that can arise as uniform limits on |u|≤1, allowing the coprime natural numerator and denominator to vary, is exactly

```text
u ↦ π|u| − πu²/2 + A u,     |A|≤L.
```

The theorem `Stein61.nearCusp_critical_uniform_limit_iff` requires no separate cosine-remainder convergence premise. Necessity uses the finite cosine bound and a converging subsequence; sufficiency constructs sequences at each slope and scale. This does not assert that every critical sequence has a uniform limit, does not prescribe a limiting center, and covers only the first window. Steinerberger’s [2016 proof and remarks](https://arxiv.org/pdf/1610.04090) already use the cosine-prefix rearrangement, its asymptotically sharp q/π bound, and the extremal p=q−1 branch; the exact attainable-profile classification here is a separate statement. No priority claim is made. Reproduce it with `sh replay-tilt-family.sh`; exact joined SHA-256 is `f0336e8752f5be454bc82b1d0c9340fb806ca91a9c038d0693116131f6cc5f41`.

## Global limit after subtracting the harmonic mean term

The separate file `GlobalCentered.lean` deals with the unscaled spatial series after subtracting its mean:
`G_n(x)=f_n(x)−(2/π)H_n`, where Hₙ is the nth harmonic number. Write ||mx|| for the distance to the nearest integer.

- If ||mx||>0 for every m≥1 and Σₘ log(1/||mx||)/(4m²−1) is finite, then
  ```text
  G_n(x) → (4/π) Σ_{m≥1} log(2|sin(π m x)|)/(4m²−1).
  ```
- In every other case, Gₙ(x)→−∞. In particular this holds at every rational x, and also at irrational points where the small-divisor sum diverges.

These are pointwise statements over all real x. The proof reconstructs the exact absolute-sine Fourier series, identifies each cosine harmonic limit by Abel's theorem, and splits the global sum into monotone truncated nonnegative logarithms plus a bounded, summably weighted remainder. The two Lean endpoints are `Stein61Global.centeredSine_global_dichotomy` and `Stein61Global.centeredSine_tendsto_finite_logSin`. A separate file formalizes the almost-everywhere corollary below; no Hausdorff dimension claim is made. The centered global result is distinct from the local scaling and its critical exceptions above.

## Almost-everywhere finite convergence

The separate source `AlmostEverywhere.lean` checks that the finite branch holds for Lebesgue-almost-every x in (0,1], and proves summability of the finite-branch log-sine series by an absolute majorant. The main new endpoint is `Stein61AlmostEverywhere.centeredSine_ae_tendsto_finite`. The proof computes the integral of log(1/||x||) over one period as 1+log 2, shows that positive integer dilation preserves that integral, and uses summable L¹ norms. The countable set of points with a zero gap is null. ## L¹ convergence and zero mean

The subsequent two fragments prove that the same centered sequence converges in L¹ on (0,1] to the real-valued log-sine series representative, in the exact sense `∫ |G_n − G| → 0`. Exceptional points in the preceding dichotomy are not assigned a real-valued −∞ in the L¹ theorem; the representative agrees with the finite branch almost everywhere. An integrable small-divisor majorant gives dominated convergence. Every Gₙ has mean zero, and so does its integrable limit.

The new endpoints are `Stein61AlmostEverywhere.centeredSine_L1`, `Stein61AlmostEverywhere.centeredSine_mean_zero`, and `Stein61AlmostEverywhere.centeredLimit_mean_zero`. The quantitative theorem below gives rates for this same limit representative.

## Sharp finite-p rate for the centered limit

For every fixed real p with 1<p<∞, the error `G_n−G` in the above log-sine limit has Lᵖ norm of sharp order **n^(−1/p)** on one period. The Lean endpoints `Stein61Rate.centered_error_eLpNorm_lower` and `Stein61Rate.centered_error_eLpNorm_upper` provide actual lower and upper bounds, with positive constants independent of n. For p=1 the order is **Θ(log(n)/n)**. The earlier upper bound is matched by `Stein61Rate.centered_error_eLpNorm_one_log_lower`: for all sufficiently large n the actual L¹ error is at least (log(n)/n)/(48π²). A second Abel summation controls the oscillatory cosine tail. A fixed finite prefix gives the required logarithmic contribution on a short arc, and the omitted tail has uniformly small L¹ weight. This does not identify the exact leading constant or an atomic weak limit. The exact lower extension was independently verified and can be replayed with `sh replay-l1-sharp.sh`; its joined SHA-256 is `ca1fd0427f0cd025d1d8c66c3b128aaf775e84d7cb749d8a700e30b72f2579fd`. Each finite n≥1 has unbounded error in essential supremum; in particular there is no L∞ convergence.

The proof integrates the short-distance logarithmic and far-distance Abel estimates for a harmonic cosine tail, then transfers these estimates to the actual error series via circle dilation and Minkowski's inequality. Independently replayed strict Lean: `sh replay-lp-rates.sh`; joined SHA-256 `3924c966d064796de80d4a0b0d928ee41cf636501d9d54bebdfe1834d28d770e`. The theorem uses the real-valued log-sine representative, not a real value assigned to an exceptional point from the global dichotomy. No priority claim.

## Maxima of the centered functions

The moving-point bounds imply convergence of the maximum values on [0,1] to a maximum of the finite-limit log-sine function. Specifically, if xₙ→x and the finite limit exists at x, the sequential upper limit of Gₙ(xₙ) is at most G(x). If x is exceptional and its centered sequence diverges to −∞, then Gₙ(xₙ) also tends to −∞. Compactness and a finite reference point show that maxima of the sequence converge, and every subsequential limit of maximizing points is a maximizer among the finite-limit points. The theorem does not identify the maximizing locations or assign a finite value to exceptional points.

The exact Lean endpoints are `centeredMax_tendsto` and `subseq_argmax_limit`.

## Rate at a rational point

For reduced p/q with natural p and positive q, there is a constant C depending only on p/q such that
```text
| G_n(p/q) − (cot(π/(2q))/q − 2/π) H_n − C | ≤ 2q/(n+1)
```
for every n. The coefficient of Hₙ is strictly negative, including q=1. The exact Lean theorem is `Stein61Rational.rational_global_centered_rate`. This quantitative statement uses the rational residue mean and a summation-by-parts tail bound. It refines the pointwise divergence at rationals without asserting a rate at irrational points.

## From finite Fourier prefixes to the whole scaled error

`WeightedPrefixBridge.leanpart` gives a uniform tail estimate for replacing the normalized absolute centered error on one period by its first `M` weighted Fourier modes. It applies after integrating against any bounded measurable test. The transfer theorem says that if the finite-prefix tested limits exist and their values converge as `M` increases, the full tested error has that limit. It does not establish the finite-prefix limits, identify atomic weights, or give the exact leading L¹ coefficient.

The exact joined source was independently strictly replayed; all four new declarations use only standard axioms. Run `sh replay-weighted-prefix.sh` after the same pinned Mathlib setup.

## Exact leading constant for the actual L¹ error

`Stein61Rate.centered_error_eLpNorm_one_log_coefficient` proves that the L¹ norm of the difference between the actual centered function `G_n` and its almost-everywhere limit, taken on one period, is asymptotic to `C·log(n)/n`. The exact positive `C` is `centeredL1LogCoefficient`, defined by an explicit convergent sequence from finite factorial grids. In particular `C ≥ 1/(48π²)`.

For `Q=M!`, each grid point `k/Q`, `0≤k<Q`, uses just the resonant modes `1≤m≤M` with `Q | m·k`. Form their sine sum with coefficients `1/[m(4m²−1)]`, and integrate its absolute value over a period. The sum of these integrals over the grid, divided by `π`, is `A_M`. The source proves

```text
C = (4/π) lim_M A_M,    |(π/4)C − A_M| ≤ 2/(2M+1).
```

The same positive constant governs the norm of the full actual centered error, not just its Fourier prefix. The proof combines one-sided local asymptotics, a period partition and the uniform Fourier tail. It is not a formal theorem giving an arithmetic closed form or numerical interval for `C`, nor an atomic weak-limit theorem for arbitrary test functions.

The exact joined source was independently rebuilt under strict Lean; all 21 new printed endpoints use only standard axioms. With the pinned setup below, run `sh replay-actual-log-leading.sh`.

## Weak concentration on rational points

For every continuous real period-one test function `ψ`, `Stein61Rate.centered_log_moment_weak_rational_atoms` proves that integrating the actual absolute centered error against `ψ` on one period, then multiplying by `n/log n`, converges to the absolutely summable series `Σ_{r∈ℚ∩[0,1)} ψ(r)·mass(r)`. Thus on the circle the limiting mass is carried by rational points. The original error is the difference between `G_n` and its almost-everywhere log-sine limit.

The weight `mass(r)` is `4/π²` times the period mean of the absolute value of the resonant sine profile whose frequencies are the positive integers `m` with `m·r` integral and coefficients `1/[m(4m²−1)]`. The source proves every `mass(r)` is positive, the total is finite, and the sum of all weights equals the exact L¹ leading coefficient above. Periodic tests combine the two sides of the seam. This is a weak-limit statement on the circle, not convergence in total variation, a result for arbitrary discontinuous tests, or a totient/zeta evaluation of the total.

The exact full source was independently compiled in strict Lean; the printed endpoints use only standard axioms. With the pinned setup below, run `sh replay-actual-rational-atoms.sh`.

## Arithmetic formula for each atom and the total

For a reduced rational `k/q` on one period, the atom weight depends only on its positive denominator `q`: `rationalAtomMass_coprime_grid_odd` proves it equals

```text
(8/π³) Σ_{j≥1, j odd} 1 / [q j² (4(qj)²−1)].
```

The proof reindexes resonant modes by `m=qj`, evaluates the absolute mean using the sign of the full sine profile on each half-period, and groups the absolutely summable atoms by their unique reduced denominators. There are `φ(q)` atoms in denominator `q`, including the zero point at `q=1`. Thus `Stein61Rate.centeredL1LogCoefficient_totient_odd` identifies the actual leading coefficient `C` as the convergent sum of the displayed weight multiplied by `φ(q)` over `q≥1`. It is not a ζ-function simplification or a certified decimal interval.

The exact 18 printed endpoints were independently replayed with warnings as errors; only standard axioms are used. Run `sh replay-actual-totient-odd.sh` with the pinned setup below.

## Riemann zeta series for the leading constant

The sharp constant also has the following convergent series, where `s` ranges over positive integers:

```text
C = (8/π³) Σ_{s≥1} 4^(−s) (1−2^(−(2s+2))) · ζ(2s+2)ζ(2s)/ζ(2s+1).
```

`Stein61Rate.centeredL1LogCoefficient_positiveZeta_series` proves the identity using the real positive-integer Dirichlet sums. `Stein61Rate.ofReal_positiveZeta_eq_riemannZeta` identifies them with Mathlib's Riemann zeta function at integer arguments greater than one. The proof uses an absolutely summable geometric expansion, the odd-integer part of each zeta sum and the Dirichlet convolution identity `Σ_{d|n} φ(d)=n`. No numerical interval, elementary closed form or analytic-continuation claim is made.

The exact joined stream and all seven new printed endpoints were independently replayed with warnings as errors using only standard axioms. Run `sh replay-actual-zeta-series.sh` with the pinned setup below.

## Growing windows and the logarithmic profile

The uniform-window estimates also control growing windows. Let `U=|u|→∞` while `q²U/n, qU²/n, U/q² → 0` and maintain coprime numerator and denominator. For the **actual finite absolute-sine sum**, `Stein61Mesoscopic.nearCusp_mesoscopic_limit` proves
```text
q²[f_n(p/q+u/(nq))−f_n(p/q)] − (π/6) log U → B.
```
The Lean example `nearCusp_linear_window_example` takes `p=1, U=q, n=q⁵`. The hypotheses are sufficient, not claimed necessary. If `s={U}`, subtract also `π(s²/2−s³/3−s/6)/U` from the universal profile minus its log term and constant. Its absolute error is at most `π/(192U²)` for `U≥1`. This is an explicit upper bound, not a claim that the error-bound coefficient is optimal.

The integral constant satisfies `π(1/2−1/192) ≤ B ≤ π/2`. The same strict Lean source proves that `B/(2π)` is the limit of
```text
Σ_(k<N) k log k − (N(N−1)/2 + 1/12) log N + N²/4,
```
with error at most `1/(384N²)` for positive integer `N`. Switching to the sum through `N` adds exactly `N log N`, matching the usual [Glaisher–Kinkelin defining limit](https://dlmf.nist.gov/5.17.E7). This identifies `B` as `2π log A` for the standard constant `A`; the precise machine theorem is the limit of the displayed normalized sum, not an identity with an imported special-function constant. No compact-manifold generalization is asserted.

For the exact ten new endpoints, run `sh replay-mesoscopic.sh`. Both source and argument were independently checked and all endpoints use only standard axioms.

## Elementary formula for the rational weights

At the reduced point `k/q`, including `0/1`, the weight of the actual weak-limit atom simplifies to
```text
w(q) = (4/π²) tan(π/(4q)) − 1/(πq).
```
The leading constant for the actual whole L¹ error is also `C = Σ_(q≥1) φ(q) w(q)`. These statements refine the odd-mode expression and the ζ series above; they do not claim an elementary closed form for the total. The proof combines the classical cotangent partial fractions already in Mathlib, subtraction of the even terms, the odd Basel sum, and the exact link to the actual rational atom and its denominator. The concentration limit itself is still the weak limit with continuous period-one test functions established in the earlier source.

The new endpoints, including `Stein61Rate.rationalAtomMass_coprime_grid_tan` and `Stein61Rate.centeredL1LogCoefficient_totient_tan`, use only standard axioms. Run `sh replay-actual-atom-tan.sh` to replay the independently checked exact source.

## The mass above a reduced-denominator cutoff

For each reduced rational point with denominator `q`, its actual weak-limit atom weight satisfies
```text
π/(48q³) ≤ w(q) ≤ π/(48q³) + π/(144q⁵).
```
The remainder coefficient here is a bound, not claimed optimal. Define `T(N)` as the sum of those atom weights on the circle whose reduced denominators are strictly greater than `N`. Then
```text
N·T(N) → 1/(8π).
```
This is a summation of weights of the **already formed weak-limit measure**. It is not a simultaneous cutoff on the finite absolute-error densities, which are absolutely continuous. The main endpoint `Stein61DenominatorTail.rationalDenominatorTail_limit` uses the arithmetic denominator of the actual rational in `UnitRat`.

For the aggregate limit, group exact rational atoms by their reduced denominators. Apply Möbius inversion to the resulting totient series to write it as an absolutely convergent product-indexed sum. Elementary reciprocal-square tail comparisons and dominated convergence give `N·Σ_(q>N) φ(q)/q³ → 6/π²`. The error in the displayed per-atom bound contributes zero to the scaled remainder.

Replay the exact combined source with `sh replay-farey-denominator-tail.sh`. It uses the previously verified tangent-formula files and four new, hash-pinned parts. All new printed declarations depend only on standard Lean axioms. Both the mathematical scope and exact strict source were independently checked.

### An explicit bound at every positive cutoff

For integer `N ≥ 1`, write `H_N = Σ_(d=1)^N 1/d`. The exact endpoint `Stein61DenominatorTail.rationalDenominatorTail_explicit` proves
```text
|N·T(N) − 1/(8π)| ≤ (π/48)(2H_N + 1)/N + π/(144N²).
```
For the totient contribution, splitting the Möbius index at `N` bounds the normalized error by `(2H_N+1)/N`. The remaining per-atom error contributes at most `π/(144N²)` to the scaled tail. This is an explicit error bound, not a next-term asymptotic or an optimality claim. Its scope is the same weak-limit measure, not the prelimit absolute-error densities.

Run `sh replay-farey-quantitative.sh` to hash-check and strictly replay the exact joined source. The endpoint and its two quantitative precursors were checked with only standard Lean axioms.

### The large-denominator atoms equidistribute

Let `ν₍>N₎` be the restriction of the actual rational weak-limit atomic measure to points of reduced denominator greater than `N`. Then `N·ν₍>N₎` converges weakly to `1/(8π)` times uniform probability measure on the circle. The endpoint `Stein61DenominatorTail.rationalHighDenominator_weak_tendsto` states precisely convergence against every continuous complex-valued test on the unit circle. For a nonzero integer Fourier mode `m`, the normalized coefficient has absolute value at most `π σ₁(|m|)/(72N)` for every positive integer `N`, where `σ₁(k)` is the sum of the positive divisors of `k`.

The proof groups by the actual reduced rational denominator. It evaluates the reduced-residue Fourier sums by Möbius inversion and complete geometric sums, uses the cubic atom bound on the nonconstant modes and the previously proved mass law at mode zero, and finally uses density of trigonometric polynomials. The argument is a standard [Ramanujan-sum](https://ramanujan.sirinudi.org/Volumes/published/ram21.pdf) equidistribution method applied to these specific atom weights; it is not a claim of a general number-theoretic novelty. The limit is weak, not total variation; the cutoff is applied after forming the limiting measure, not at a resolution growing with the original sample size.

Replay using `sh replay-farey-equidistribution.sh`. The author and a separate reviewer checked the exact source (`ebd6002e4621c32b8fa5ef680333ecb77aebae266b372685e239e9b70a7380c9`) with warnings as errors and only standard axioms at the named endpoints.

### An explicit discrepancy for smooth periodic tests

For the fixed limiting atomic measure above, let `ν₍>N₎` be its reduced-denominator restriction, and `T(N)` its mass. For every period-one `C³` test `g : ℝ → ℂ` and positive integer `N`,
```text
|∫ g d(N·ν₍>N₎) − N·T(N) ∫₀¹ g(x) dx|
  ≤ ζ(3) ∫₀¹ |g'''(x)| dx / (1728N).
```
This compares with uniform measure of the **same mass**. To compare with `1/(8π)` times probability Haar for a general test, add the earlier mass error multiplied by the absolute mean of the test. The displayed bound is unaffected by constants added to the test. It is not a finite-original-sample error bound or a claim that the coefficient is optimal.

The proof combines the signed-mode estimate with three integrations by parts, absolute uniform convergence of the Fourier series and the exact divisor identity `Σₘ₌₁∞ σ₁(m)/m³ = ζ(2)ζ(3)`. The endpoint is `Stein61DenominatorTail.highDenominator_periodic_C3_discrepancy`. Run `sh replay-farey-smooth-discrepancy.sh` to replay the exact independently verified source, SHA-256 `a7b02f0d450a7dfddeda721d3160a9c51cace3be46cb94fa445ba0fa91885b64`.

### Two derivatives also suffice for an explicit bound

For the same high-denominator tail and its own mass, all period-one `C²` tests `g : ℝ → ℂ` satisfy, for integer `N ≥ 1`,
```text
|∫ g d(N·ν₍>N₎) − N·T(N) ∫₀¹ g(x) dx|
  ≤ π³ ∫₀¹ |g''(x)| dx / (1296N).
```
The two-derivative proof retains the gcd in the Ramanujan bound, sums the nonzero signed frequency terms jointly with the denominator tail, and applies the result to the uniformly convergent Fourier series of the test. It does not claim an optimal coefficient or a bound for the finite original trigonometric sums. The comparison to fixed-mass uniform measure again adds the separate mass error for a test of nonzero mean.

Exact endpoint: `Stein61DenominatorTail.highDenominator_periodic_C2_discrepancy`. Run `sh replay-farey-c2-discrepancy.sh` to verify exact SHA-256 `ee9f2350235e05935f01fc00a9aa52b1dcceb301a35fe216e5590e5bd2bd5944` with warnings as errors. The author and a separate reviewer independently checked and replayed the complete source.

## Exact replay

Lean 4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory run `lake update`, `lake exe cache get`, then `sh replay.sh` for the original parabolic source `sh replay-critical.sh` for the uniform and critical first-window extensions, and `sh replay-all-windows.sh` for the full bounded-window profile, `sh replay-global.sh` for the global centered series, `sh replay-ae.sh` for the almost-everywhere extension, `sh replay-l1.sh` for L¹ and mean zero, `sh replay-maxima.sh` for the moving envelope and maximum convergence, and `sh replay-rational.sh` for the rational rate. For the arbitrary-numerator critical extension, run `sh replay-arbitrary-critical.sh`.

The exact source, including the full critical-family extension, was independently replayed with warnings as errors; the targets use only `propext`, `Classical.choice`, and `Quot.sound`.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [MIT](LICENSE).
