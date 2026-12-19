<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: the boundary derivative of the unit-ball distance potential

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

## Reproduce

Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.
Run `lake update`, `lake exe cache get`, then `sh replay.sh`.
Author and independent exact strict replay both passed, and all printed
endpoints use only `propext`, `Classical.choice`, and `Quot.sound`.
The Lean source SHA-256 is `9b47b32aaf0fad72042449c5ca3728fb5d4017b239e922e4edb7ba00d7424bd3`.

Lean code: [MIT](LICENSE). Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
