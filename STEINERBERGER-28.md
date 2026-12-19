<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: sharp fixed-volume distance variance

The [original problem](https://faculty.washington.edu/steinerb/openproblems.pdf#page=30) asks how to minimize the variance of the Euclidean distance between two independent uniform points in a region of prescribed volume. For every positive integer dimension d and every positive finite volume v, the minimum is attained and every minimizing region agrees with one fixed shape up to translation and sets of Lebesgue measure zero. The minimum has the scaling form `c_d v^(2/d)`. Borel competitors are unrestricted in shape or boundedness. A competitor with an infinite second moment of the pair distance has extended variance ∞.

| Dimensions | Unique optimal shape, up to translation and null sets | Exact Lean proof and sharp value |
| --- | --- | --- |
| 1 | Interval | [Line result](steinerberger-28-shell/#dimension-one-the-exact-minimum-and-all-optimizers); the minimum is `v^2/18`. |
| 2, 3, 4 | Solid ball | [Dimension 2](steinerberger-28-planar/), [dimension 3](steinerberger-28-dim3/), [dimension 4](steinerberger-28-dim4/); explicit elementary sharp coefficients. |
| 5–11 | Spherical shell with positive inner radius | [5](steinerberger-28-dim5-exact/), [6](steinerberger-28-dim6/), [7](steinerberger-28-dim7/), [8](steinerberger-28-dim8/), [9](steinerberger-28-dim9/), [10](steinerberger-28-dim10/), [11](steinerberger-28-dim11/); exact sharp values and certified inner-to-outer radius ratios. |
| 12–32 | Spherical shell with positive inner radius | [Odd 13–31](steinerberger-28-middle-odd/) and [even 10–32](steinerberger-28-middle-even/); exact sharp values and strict rational ratio brackets. |
| ≥33 | Spherical shell with positive inner radius | [Exact series](steinerberger-28-ge33-explicit/) and [canonical optimizer](steinerberger-28-ge33-canonical/); the exact sharp value is the actual convergent shell-variance series evaluated at its unique stationary ratio, with the volume factor. This is an implicit characterization, not a numerical interval or elementary formula for the radius. |

In particular, a hole becomes necessary in dimension 5. For d≥5 no optimizer has a convex representative, even after changes on null sets. The results are separate exact Lean modules, not a claim that one Lean theorem combines the dimension cases. Each package documents the selected endpoint, its exact source hashes and the strict replay command. The [common geometry package](steinerberger-28-shell-geometry/) separates the true angular and radial integration and stationarity reduction from dimension-specific root certificates.

## Relation to prior work

[Frank and Matzke](https://doi.org/10.1007/s00205-025-02084-1) solve an optimization problem for the same attractive–repulsive pair kernel over unconstrained probability measures, and derive the angular hypergeometric expression used here. This differs from fixed-volume optimization over uniform distributions on regions. Their results also imply a positive lower bound for each dimension and, with elementary one-dimensional comparison, the sharp interval result. [Bakó–Szabó and Fodor](https://doi.org/10.30757/ALEA.v23-21) compute the distance distribution in prescribed shells, rather than minimizing variance across all regions. The emphasis here is sharp fixed-volume classification and its formal verification. No priority claim is made.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean sources: MIT, with licenses in the proof packages. AI assistance was used.

## Further result: a strict gap for convex competitors

For each dimension `d ≥ 5` and prescribed positive finite volume, the infimum of the distance variance over measurable convex regions is strictly above the unrestricted minimum. The [Lean convex-gap proof and exact replay](steinerberger-28-convex-gap/) certify a uniform positive gap in each fixed dimension and volume for extended variance, including competitors with infinite second moments. They do not compute the gap or formalize the whole-sequence stability statement.

## Further result: the convex minimum is attained

For every positive finite prescribed volume and every positive dimension, a compact convex region attains the minimum of the same extended distance variance among measurable convex regions. The [Lean convex-attainment proof and exact replay](steinerberger-28-convex-attainment/) establish existence, not the shape or value of the convex optimum. Together with the separate gap for `d ≥ 5`, both minima are attained and the convex one is strictly larger.

## Local behavior at the ball

The [Lean annular local-optimality result](steinerberger-28-local-annulus/)
shows that in every positive dimension the uniform unit ball is strictly
optimal against distinct centered capped probability laws agreeing with it
off a sufficiently thin concentric annulus. It also proves a quantitative
lower bound by a positive multiple of the second radius-moment surplus.
This is not a global optimization result among convex sets. The separate
[boundary derivative and bulk identity](steinerberger-28-ball-boundary/)
are the geometric inputs.
