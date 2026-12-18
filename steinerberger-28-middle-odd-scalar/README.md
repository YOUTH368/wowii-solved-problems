<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: exact middle-odd scalar certificates

For each odd dimension parameter d = 13, 15, …, 31, the explicit rational polynomial `MiddleZ.Odd.fExact d` has exactly one zero in (0, 1), and the explicit normalized scalar objective `MiddleZ.Odd.objective d` has exactly one stationary point there, at that same root. The specialized theorems have no approximation assumptions.

| d | Exact open bracket for the root |
|---:|:---|
| 13 | (0.78659715, 0.78659716) |
| 15 | (0.81731501, 0.81731502) |
| 17 | (0.84021818, 0.84021819) |
| 19 | (0.85797683, 0.85797684) |
| 21 | (0.87216046, 0.87216047) |
| 23 | (0.88375542, 0.88375543) |
| 25 | (0.89341412, 0.89341413) |
| 27 | (0.90158587, 0.90158588) |
| 29 | (0.90859051, 0.90859052) |
| 31 | (0.91466202, 0.91466203) |

The objective is N_d(t)·(1−t^d)^(−4−2/d), with N_d the finite polynomial encoded in `nExact`. The certifying stationarity numerator is obtained by canceling t^(d−1) from the derivative expression, and an exact Möbius transform exposes a single sign change. The root and derivative results are respectively `MiddleZ.Odd.scalar_root13` through `scalar_root31` and `MiddleZ.Odd.objective_stationary13` through `objective_stationary31`, on the odd indices.

These are exact scalar theorems for explicit formulas motivated by [Steinerberger §28](https://faculty.washington.edu/steinerb/openproblems.pdf). This folder does **not** establish that the scalar objective equals the variance for Euclidean shells, does not classify optimal regions, and is not a proof of the geometric problem in these dimensions. It makes no priority claim. AI assistance was used.

## Reproduce

From a checkout of the whole repository, run `lake update`, `lake exe cache get`, and `sh replay.sh` in this directory. The script copies two source-only dependencies from the sibling [even-scalar release](https://github.com/YOUTH368/wowii-solved-problems/tree/76938e42c6183c374c1dd8d096e28148a024a62b/steinerberger-28-middle-even-scalar), checks all seven source hashes, and compiles everything in a fresh directory under Lean 4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` with warnings treated as errors. The theorems print only standard axioms.

[Proof prose: CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); [Lean code: MIT](LICENSE).

Independent review reconstructed all ten rational certificates and freshly recompiled all seven source files, including both dependencies, with warnings as errors. All printed endpoint axioms are standard.
