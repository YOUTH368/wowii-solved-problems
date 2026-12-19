<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: the ball is strictly optimal against thin-annulus changes

Let β be the uniform law on the open unit ball of a positive finite-dimensional
real inner-product space. Among centered probability laws dominated by
Lebesgue volume divided by the unit-ball volume, β strictly minimizes
the variance of the distance between two independent points against every
distinct law that agrees with β off a sufficiently thin concentric annulus.
The theorem requires neither convexity, radial symmetry, nor a smooth
boundary for the competing law.

The precise Lean endpoint `Stein28ActualLocal.strict_local_ball_variance_off_annulus`
gives a number `0 < δ ≤ 1/2` and uses equality of the measures' restrictions
outside `closedBall 0 (1+δ) \ ball 0 (1−δ)`. The companion
`Stein28ActualLocal.local_annular_ball_variance` uses the equal inner-core
mass condition and concentration on the outer closed ball. It gives a
uniform `η>0` multiplying the increment in second radius moment as a
lower bound for the increment in the actual pair-distance variance.
The second-moment increment is positive for a distinct competitor.
Neither δ nor η is given numerically.

The proof decomposes the measures into a common part and positive
added/removed parts. The open-ball distance potential has the exact
boundary derivative and bulk-to-boundary identities recorded in the
[geometric prerequisites](../steinerberger-28-ball-boundary).
A Jensen bound yields a strict margin at radius 1. The negative-type
distance-mean bound in the pinned dependency controls the first moment
of pairwise distances under transport; centering identifies the second
pairwise moment with twice the second radius moment. The strict margin
survives on a sufficiently thin annulus and gives the claimed lower bound.

This is **local** in the specified sense. It does not solve global
optimization among convex bodies. In dimensions where the earlier
[global analysis](../STEINERBERGER-28.md) gives a better shell, there is
no contradiction: the thin-annulus result does not permit moving mass
deep inside the ball. AI assistance was used. No priority claim is made.

## Quadratic bound and a direct region corollary

Under the same centered cap, core-mass, and outer-concentration conditions,
`Stein28ActualLocalQuantitative.local_ball_variance_spilled_mass` gives
a constant `κ>0` such that the variance increment is at least
`κ·(μ(Bᶜ))²`, where `B` is the open unit ball. The probability mass
removed from `B` equals the probability spilled outside. A shell
volume estimate forces a squared-radius deficit of at least
`w²/(4d)` for removed mass `w`, which supplies the quadratic bound.
The constant is not asserted sharp.

`Stein28ActualLocalRegions.strict_local_ball_variance_regions` gives
the direct corollary for measurable regions of exactly unit-ball volume,
with centered uniform law and lying between the specified concentric
inner open and outer closed balls. It compares distinct uniform laws,
so regions that differ only on a null set are not required to have
distinct variance. The theorem does not assume convexity or give a
global convex optimum.

## Reproduce

Lean 4.33.1, Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.
Use the [pinned positive-hole project's BandBase](https://github.com/YOUTH368/wowii-solved-problems/tree/c0b021b58025df368bb4a34da27ede7e2a10e0ee/steinerberger-28-positive-hole).
Run `lake update` and `lake exe cache get` in that project; then from
this directory run `sh replay.sh /path/to/steinerberger-28-positive-hole`.
The script rebuilds the hash-pinned BandBase and concatenates the two
source parts with no separator. The joined source SHA-256 is
`a727ab4937314084bf89126fff74fa0c4a59eafb07d907f48ee92d06d4045fa6`.
Author and independent exact strict replays both passed; the endpoints
use only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

Lean code: [MIT](LICENSE). Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The quadratic and region corollaries and the shell-volume helper are
separate exact Lean modules. Their hashes are in `SHA256SUMS`; author
and independent exact strict replays and scope checks passed.
