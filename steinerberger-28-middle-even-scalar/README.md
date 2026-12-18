<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: conditional scalar root certificates for even dimensions 10–32

This Lean package certifies the numerical part of a proposed route to the middle-dimensional cases of [Steinerberger §28](https://faculty.washington.edu/steinerb/openproblems.pdf#page=30). For every even dimension from 10 through 32, an explicit rational polynomial `F24` and rational interval endpoints `a,b,c` are fixed. The endpoints `conditional_station_root10` through `conditional_station_root32` prove that a real function has exactly one zero on `[0,c]`, strictly inside `(a,b)`, **if** it is continuous on `[a,b]`, differs in value from `F24` by at most 1/1000 on `[0,c]`, and satisfies the stated differentiability and derivative error bound of 1/1000 on `(a,b)`.

This package does **not** identify the geometric stationary function, prove its approximation hypotheses, exclude stationary points above `c`, or establish fixed-volume optimizer uniqueness. Those require separate analytic and geometric work.

The 36 polynomial sign certificates use exact balanced-radix integer witnesses proved sound in Lean. Witness generation is not trusted: the kernel checks the witnesses. The certificate facts are axiom-free, and the 12 exact rational polynomial identities and 12 root theorems use only `propext`, `Classical.choice`, and `Quot.sound`. An independent review rebuilt all four source modules with strict warnings and independently recomputed the 12 rational polynomials and 36 sign checks.

## Replay

Use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory run `lake update`, `lake exe cache get`, then `sh replay.sh`. It checks the raw hashes, reconstructs `EvenMiddleData.lean` by exact concatenation, checks its module hash, and compiles the four modules in dependency order. Final wrapper SHA-256: `8656933e3cfd1a0f69fb6ad233597df0127fd9104187084a8401f49df61166a8`.

[Proof prose: CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); [Lean source: MIT](LICENSE). AI assistance was used. No priority claim.
