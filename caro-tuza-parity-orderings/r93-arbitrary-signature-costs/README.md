# Arbitrary vertex-specific parity signature costs

This extension formalizes local graph-order and finite assignment components for general nonnegative integer penalties depending on six realizable local states (earlier-neighbor parity, earlier-neighbor emptiness, later-neighbor emptiness). Costs can differ arbitrarily between vertices of one graph label. A quota-constrained assignment reconstructs actual vertex orders with the assigned costs. Optimal finite assignments admit integer price certificates without assuming a linear-programming duality theorem.

**Verification:** 10 new Lean modules and 42 independently strict checkpoints, with exact source, compiled-object and log matches; 96 pinned base modules / 575 checkpoints. All endpoints use only standard axioms. See `MODULES.txt`, `verification/EXACT-BUILD-HASHES.txt` and the exact source and replay logs.

The paper-level argument combines fixed-dimensional integer transition counts, a finite assignment epigraph and separator-profile dynamic programming. It gives a fixed-parameter exact optimizer for arbitrary vertex-specific costs without refining graph labels by penalty values, under the bounded deletion-to-local-neighborhood-diversity parameter. The paper-level finite price forest enumeration and bit complexity, complete heterogeneous global executable optimizer, and final weighted cover aggregation are not formalized Lean claims. Earlier unweighted executable optimizer is separate. This work does not resolve Caro–Tuza Problem 14 or the general parity-order existence conjecture.

Independent exact integer tests cover 104 cost matrices, 3,999 quota optima, including 946 full finite forest enumerations. Graph tests compare 165 arbitrary signature-cost minima with all physical permutations. These tests are regression evidence, not proofs of the universal statements.

Private manuscript is not included in this package. Proof code is MIT; explanatory material CC BY 4.0.
