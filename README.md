# Verified mathematics results

**[Browse research by problem and repository](PROBLEM-INDEX.md).**

Public staging for results with a complete mathematical argument, strict Lean checking, and independent replay. Each result has a standalone project and an explanation of the exact statement checked. Inclusion here is not a claim of historical priority.

[Three preprints and Lean supplements](manuscripts/) cover Steinerberger section 28, hypergraph switches and caterpillar twins.

| Problem | Result |
| --- | --- |
| [#436c](wowii-436c/) | The two-independence bound involving the Welsh–Powell invariant and the first zero in Havel–Hakimi. |
| [#325](wowii-325/) | The well-total-domination implication using the catalogue's **closed** neighborhood; not a claim of catalogue acceptance; a 7-vertex Lean counterexample separates the open reading. |
| [REGS: hypergraph degree switches, Q1](regs-hypergraph-switches/) | Unbounded switch-size obstructions at every fixed uniformity k ≥ 3, even up to isomorphism. |
| [#247](wowii-247/) | Lean verification of the prior 37-vertex example, and an exact family with unbounded gap at every fixed regular degree d ≥ 7. |
| [REGS 2011 Q1: bounds for topological-order separation](regs-extension-ratio/) | All-orders factorial-scale lower bound with per-vertex exponential base above 1/2, Euler zigzag upper bound, and finite-poset compatibility. |
| [REGS: a Node–Kayles checkpoint on C4 ladders](regs-c4-ladder-checkpoint/) | Exact coordinate proof for a reachable position; does not determine the initial even-ladder winner. |
| [REGS: edge-disjoint caterpillar twins, Problem 5](regs-caterpillar-twins/) | Matching Θ(n^(2/3)) bounds for connected edge-disjoint isomorphic subtrees, verified in Lean. |
| [#232](wowii-232/) | Lean proof of the catalogue bound and its stronger component-sensitive form for each total dominating set. |
| [Steinerberger §52: row projection complexity](steinerberger-52/) | Lean lower bound for actual matrices in every dimension n ≥ 2 under individual row projections; the log-free upper bound is credited to prior work. |
| [Steinerberger §28: optimal fixed-volume shells](steinerberger-28-shell/) | In dimension at least four all minimizing regions are translated shells up to null sets; in dimension one the exact minimum is attained only by intervals up to null sets. Both results are Lean-verified. |
| [Steinerberger §28: the planar disk](steinerberger-28-planar/) | Sharp explicit coefficient for the extended distance variance, with equality exactly for translated disks up to null sets. |
| [Steinerberger §28: the three-dimensional ball](steinerberger-28-dim3/) | Sharp explicit coefficient for three-dimensional extended distance variance, with equality exactly for translated balls up to null sets. |
| [Steinerberger §28: the four-dimensional ball](steinerberger-28-dim4/) | Sharp explicit fourth-dimensional extended-variance coefficient, with equality exactly for translated balls up to null sets. |
| [Steinerberger §28: a hole in dimension five](steinerberger-28-dim5/) | A positive-hole shell attains the minimum extended variance in dimension five, and no optimizing region has a convex representative up to null sets. |
| [Steinerberger §28: exact five-dimensional shell](steinerberger-28-dim5-exact/) | Sharp constant and a unique optimal radius ratio, with equality up to translation and null sets. |
| [Steinerberger §28: positive inner radius in all dimensions at least five](steinerberger-28-positive-hole/) | Every fixed-volume optimizer is a translated positive-hole spherical shell up to null sets, with no convex representative; covers extended variance. |
| [Steinerberger §28: exact six-dimensional shell](steinerberger-28-dim6/) | Sharp variance coefficient, unique optimal radius ratio, and a classification of all Borel minimizers up to translation and null sets. |
| [Steinerberger §28: exact seven-dimensional shell](steinerberger-28-dim7/) | Sharp variance coefficient and unique optimal radius ratio, with all minimizers sharing a positive-hole shell up to translation and null sets. |
| [Steinerberger §28: exact eight-dimensional shell](steinerberger-28-dim8/) | Sharp extended variance and the unique optimal positive-hole shell, with an exact radius-ratio bracket. |
| [Steinerberger §28: exact nine-dimensional shell](steinerberger-28-dim9/) | Sharp extended variance and the unique optimal shell; a one-sign-change polynomial proves uniqueness throughout the open ratio interval. |
| [Steinerberger §28: exact ten-dimensional shell](steinerberger-28-dim10/) | Sharp extended variance at every fixed positive volume, with a unique optimal shell and a certified ratio bracket. |
| [Steinerberger §28: exact eleven-dimensional shell](steinerberger-28-dim11/) | Sharp extended variance and a unique optimal shell determined by an exact, globally isolated stationary ratio. |
| [Steinerberger §28: common shell-variance formula](steinerberger-28-shell-geometry/) | Exact variance series for positive-inner-radius shells and a general reduction to the stationary ratio for centered optimizers. |
| [Steinerberger §28: conditional middle-even scalar certificates](steinerberger-28-middle-even-scalar/) | Exact Lean scalar root certificates for even dimensions 10–32 under explicit approximation hypotheses; not a geometric optimizer theorem. |
| [Steinerberger §28: middle-even shell cutoff](steinerberger-28-middle-even-cutoff/) | Exact proof that shells above explicit radius-ratio thresholds have greater variance than the equal-volume ball in even dimensions 10–32. |
| [Steinerberger §28: exact middle-odd scalar certificates](steinerberger-28-middle-odd-scalar/) | Unique roots and stationary points of explicit scalar formulas for odd dimensions 13–31; not a geometric optimizer theorem. |
| [Steinerberger §28: exact shells in odd dimensions 13–31](steinerberger-28-middle-odd/) | Sharp extended variance at every fixed positive volume, with unique optimal shells and certified ratios in ten odd dimensions. |
| [Steinerberger §28: exact shells in even dimensions 10–32](steinerberger-28-middle-even/) | Sharp extended variance at every fixed positive volume and a unique optimal shell in twelve even dimensions. |
| [Steinerberger §28: all-dimensional proof index](STEINERBERGER-28.md) | Sharp fixed-volume distance variance and the unique optimal shape in every positive integer dimension, with exact replay links. |
| [Steinerberger §28: sharp series value in dimension at least 33](steinerberger-28-ge33-explicit/) | Exact convergent series at the unique stationary radius ratio, with a full Borel attainment and classification theorem. |
| [Steinerberger §28: canonical shell in dimension at least 33](steinerberger-28-ge33-canonical/) | At each finite positive volume, every optimum agrees up to translation and null sets with the very same positive-hole shell. |
| [Steinerberger §61: cusp profiles, global limit and maxima](steinerberger-61-cusp/) | Uniform cusp profile and critical exceptions, global log-sine limit, L¹ convergence, and convergence of centered maximum values. |

Historical partial research (paused after the external full-proof submission; see [status and source](PROBLEM-INDEX.md)): [#384b formalized 33-vertex reduction](wowii-384b-order33/). If there is a counterexample, there is a connected one with at most 33 vertices. [The latest Lean classification](wowii-384b-order33-odd-high-residual/) excludes two of the four prior 33-vertex cases; two remain. See the [earlier supporting lemmas and the all-order proof for at most six distinct triangle counts](wowii-384b-lemmas/).

Proof prose is CC BY 4.0. Lean source is MIT.
