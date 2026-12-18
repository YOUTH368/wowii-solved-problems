<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: the exact variance series for the optimal high-dimensional shell

For every integer dimension d ≥ 33, the true normalized shell variance S_d(t) has exactly one stationary inner-to-outer radius ratio t* in (0,1), and t* minimizes it. Here normalization fixes the shell volume to that of the unit d-ball. At any prescribed positive finite volume v, the sharp extended variance among all Borel regions is

```
c_d * v^(2/d),       c_d = ω_d^(-2/d) * S_d(t*)
```

where ω_d is the volume of the unit d-ball in the ambient Euclidean volume measure. A positive-hole shell attains the minimum; every minimizing region agrees almost everywhere with a translate of that same shell, and none has a convex representative. Nonintegrable squared pair distances are assigned infinite extended variance.

## The exact symbolic function

Let a_0=1 and a_(j+1)=a_j (j−1/2)(j−(d−1)/2)/[(j+1)(j+d/2)]. Set Q=1−t^d and

```
W(t) = Σ_j a_j · [2d²/(d+2j)] · [(1−t^(2d+1))/(2d+1) −
                                  (t^(d+2j)−t^(2d+1))/(d+1−2j)]
S_d(t) = ([2d/(d+2)] · (1−t^(d+2)) · Q³ − W(t)²) · Q^(−4−2/d).
```

In odd dimensions skip zero-coefficient terms, including the resonant denominator. The series uses the [verified common shell geometry](../steinerberger-28-shell-geometry/) and equals the actual variance, not an approximation. The substitution u=t^d/(1−t^d) has strictly positive derivative on (0,1), allowing the [high-dimensional stationary-window theorem](../steinerberger-28-ge33-canonical/) to give the exact unique t*. This gives an exact symbolic value, not a numerical bracket or a claim about an elementary closed form.

Exact Lean endpoint: `VarianceHighExplicit.prescribed_volume_high_canonical_shell_evariance_explicit`. Final source SHA-256: `8ef00768eb46311cc0bf0813a6b0bc82d76203a03ecc30c03c11662d48d5471a`. The ambient statement holds for any finite-dimensional real inner-product space of dimension d≥33, with the indicated volume measure. Its only axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The [original problem](https://faculty.washington.edu/steinerb/openproblems.pdf) is §28. No priority claim. AI assistance was used.

## Exact replay

Use a checkout of this entire repository. In this directory run `lake update`, `lake exe cache get`, and `sh replay.sh`. Replay hashes 19 exact sources and recompiles in a fresh directory (Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, warnings as errors).

[Proof prose: CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); [Lean code: MIT](LICENSE).

Independent review verified the stationary reparametrization, sharp-value formula, and Borel transfer. All 19 source hashes were checked; the two new modules and the three high-dimensional predecessor modules were freshly recompiled in strict mode over 14 independently replayed common modules.
