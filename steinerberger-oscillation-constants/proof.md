<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# The finite-q constant and optimality

Write `Q=q/(q−1)`, `r=p/Q` and `V=∫|f'|`, with all integrals taken over one period. Partition the period into `N` monotone arcs (for example, at the finite set of derivative zeros). The variation `a_j` of an arc is the length of its value interval, and the lengths sum to `V`. The chain rule applied to a primitive of `|u−c|^r` gives
```text
∫ |f−c|^r |f'| = Σ_j ∫_(value interval j) |u−c|^r du.
```
The cheapest interval of length `a_j` is the interval centered at `c`: by differentiating the integral with respect to its shift, it decreases until the distances of the two ends from `c` are equal and increases afterwards. The integral there is `2(a_j/2)^(r+1)/(r+1)`. Jensen's inequality in the arc index yields `V^(r+1)/(2^r(r+1) N^r)` as a lower bound for the weighted variation. Hölder bounds it above by `(∫|f−c|^p)^(1/Q) (∫|f'|^q)^(1/q)`.

## An elementary near-extremizer construction

For a paper proof at any prescribed period and even positive `N`, let a rising arc traverse `[-1,1]` with velocity proportional to
```text
v(u) = (|u|+ε)^(p/q) min{1, sqrt((1−|u|)/η)}
```
for `ε>0, 0<η<1`. Its inverse travel time is the integral of `1/v(u)`; the endpoint singularities are integrable and the velocity tends to zero at both ends. Append the falling time reverse and repeat. A common positive speed factor `A` sets the period. This gives a periodic C¹ function with exactly `N` critical points, `V=2N` and center zero. Changing variables to the value coordinate gives the two moments
```text
∫|f|^p  = (N/A) ∫_(−1)^1 |u|^p/v(u) du,
∫|f'|^q = N A^(q−1) ∫_(−1)^1 v(u)^(q−1) du.
```
In their Hölder product the powers of `A` cancel. First as `η→0` for fixed positive `ε`, the endpoint caps disappear by dominated convergence, with an integrable inverse-square-root majorant for the inverse speed. Then as `ε→0`, both value-coordinate integrals converge to `∫_(−1)^1 |u|^r du = 2/(r+1)`: the first integrand is bounded by `|u|^r` after removing the caps and the second converges uniformly. The product tends to `2N/(r+1)`, equal to the lower bound at `V=2N`. Thus the numerical constant cannot be improved, even when the period and the positive even count are fixed.

The independent Lean construction uses smooth arcsin triangular waves and a positive change of time instead of inverse square-root endpoint caps. The machine-checked prescribed-period theorem constructs exactly two critical points, and integer-frequency dilation proves the full even-count statement for the observation interval. Its prescribed period need not be the least positive period. See the [main README](README.md) for references and precise scope.
