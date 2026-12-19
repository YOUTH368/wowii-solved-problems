<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: boundary and bulk identities for the unit ball

In any positive finite dimension `d`, let `e` be a unit vector and let
`U(r) = ∫_{‖y‖<1} ‖r e - y‖ dμ(y)` for an additive Haar measure `μ` on
a real inner-product space. The exact Lean endpoint
`Stein28BoundaryOfBall.unit_ball_boundary_derivative` proves that the
actual function is differentiable at 1 and that
`2 d U′(1) = (d + 1) U(1)`. It uses unnormalized Haar measure in the statement
and does not assume integrability separately.

The proof differentiates the norm under the integral. After the translation
and reflection `z = e - y`, a positive ray in direction `θ` intersects the
translated ball at `0 < ρ < 2⟨e,θ⟩`. Polar integration then compares the
radial integrals of `ρ` and of the constant cosine `⟨e,θ⟩` on each ray.

This geometric identity is a step toward local stability at the ball for
[Steinerberger's two-point distance variance problem, §28](https://faculty.washington.edu/steinerb/openproblems.pdf).
It does not itself prove a variance inequality, local optimality, or any
claim about the optimum within convex bodies. AI assistance was used.

## Exact boundary-to-bulk identity

For the same open unit ball `B`, with canonical Euclidean volume,
`V = vol(B)`, and `I = ∫_B ∫_B ‖x−y‖ dx dy`, the exact identity is
`(2d+1) I = 2d V U(1)`. Here `U(1) = ∫_B ‖e−y‖ dy` is again
unnormalized; dividing the identity by `V²` relates the pair mean to
the normalized boundary potential. Lean works in every positive finite
dimension with a unit `e`, without a separate moment assumption.

The two polar radii split into two triangles of equal contribution.
On the triangle with smaller radius `s ≤ t`, substitute `s=t v`;
the weighted radial integral has power `t^(2d)`. Isometry invariance
then makes the remaining ball-to-boundary integral independent of the
unit boundary direction. This gives the factor `2d/(2d+1)` after
normalization. This is not itself a variance or optimality result.

## Reproduce

Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.
Run `lake update`, `lake exe cache get`, then `sh replay.sh`.
Author and independent exact strict replay both passed, and all printed
endpoints use only `propext`, `Classical.choice`, and `Quot.sound`.
The Lean source SHA-256 is `9b47b32aaf0fad72042449c5ca3728fb5d4017b239e922e4edb7ba00d7424bd3`.

Lean code: [MIT](LICENSE). Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

`Stein28BallBulkBoundary.unit_ball_bulk_boundary_identity` is in
`Stein28UnitBallBulkBoundary.lean`, SHA-256
`8aeee8f88355a5a99524877458ae873f0f7c8dbbe851ce76fc95e7cc4d3aa091`.
Author and independent fresh strict replay and scope checks passed.
The bulk file includes the derivative declarations, so the replay runs
the two files separately rather than importing both into one file.
