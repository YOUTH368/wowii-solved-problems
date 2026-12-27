# Finite exact affine epigraph for vertex-specific parity costs

The finite assignment-price reduction is now machine-checked for every feasible quota on a duplicate-free finite vertex list and a complete duplicate-free category list. No prior optimal physical assignment is assumed. The proof constructs an optimum, rules out negative exchange cycles, chooses shortest-weight paths with minimum tight depth, and obtains an attaining integer price vector from a universal parent enumeration depending only on costs (not quotas).

For m items and d categories at most (1+(d-1)m)^d candidates suffice. Every candidate, including arbitrary cyclic predecessor choices evaluated with finite fuel, gives a valid affine lower bound. There is an attaining candidate, hence the complete finite set of affine inequalities is equivalent to existence of a physical assignment at the requested quota and threshold. If original costs have absolute value at most H, every candidate price has absolute value at most 2dH and every affine constant at most m(H+2dH). For the six parity signatures these bounds give the polynomial-size, polynomial-bit-length affine epigraph in the mathematical complexity argument.

**Verification:** 8 new Lean modules / 34 independently strict checkpoints with exact source, compiled-object and log matches; 118 pinned modules / 659 base checkpoints. Standard Lean axioms only. See MODULES.txt, verification/EXACT-BUILD-HASHES.txt, independent review and exact source and replay logs.

The theorem starts from a feasible quota represented by a physical assignment. Arithmetic feasibility of arbitrary quota counts and full flow-epigraph wiring are separate, not assumed proven here. The finite optimum existence proof is an exhaustive search, not a certified efficient minimum-cost assignment implementation. Fixed-parameter time follows from the paper's fixed-dimensional integer programming argument; Lean does not implement Lenstra or establish whole-algorithm bit runtime. The unrestricted parity-ordering problems (including Problem 14) are not resolved.

Actual Lean tests compare the finite candidate epigraph with exhaustive assignment for 385 generated quota instances with signed costs and two or three categories; additionally two explicit examples verify exact expected costs. These tests supplement, not replace, the proofs.

Proof code MIT; explanatory material CC BY 4.0. The private mathematical manuscript is not part of this release.
