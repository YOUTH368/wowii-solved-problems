<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# WOWII #384b: the remaining cases at order 33

[The original UHD conjecture](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) bounds the two-domination number of a finite connected simple graph with more than two vertices by `floor(n − t/2)`, where `t` is the number of distinct incident-triangle counts, including zero when realized.

The exact theorem `Wowii384b.Kernel.exists_catalog_counterexample_le_32_or_rich_order33` proves that an original counterexample implies another genuine connected counterexample, no larger than the original. It has **either** 3–32 vertices **or** exactly 33 vertices in canonical form, with a degree-one leaf of triangle count zero and the following remaining combinations. Here `h` is the number of vertices of degree at least three; the mask is the normalized six-bit cap code defined by the Lean sources.

| `t` | `h` | Remaining mask codes |
| ---: | ---: | --- |
| 31 | 29 | 60–63 |
| 31 | 30 | 61–63 |
| 33 | 31 | 54, 55, 57–63 |
| 33 | 32 | 58–63 |

When `h = t − 1`, a remaining 33-vertex graph also has a degree-three vertex with no degree-one neighbor. Lean checks the exact finite arithmetic screen and its link to actual omission sets. The result **does not exclude the remaining 33-vertex cases**, prove an unconditional 32-vertex reduction, or settle the conjecture.

## Reproduction and scope of review

Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. First build the [pinned order-33 package and its four predecessors](https://github.com/YOUTH368/wowii-solved-problems/tree/fbcbff3250f9da87ffb37dcb782a7266f9bcd812/wowii-384b-order33) in dependency order. Point the environment variables `b37`, `b36`, `b35`, `b34`, and `b33` to those exact directories and then run `sh replay.sh` here. `SHA256SUMS` pins this package's 16 sources in compilation order; `CLOSURE_SHA256SUMS` pins all 185 sources, in dependency order. The final source is SHA-256 `4509f598bcccfdfd557bc5cbe05896211ab5abb0cc953b230212663b02a41096`.

An independent reviewer matched all 185 hashes, checked the catalogue semantics and the case distinctions, recomputed the baseline arithmetic rows separately, and compiled the exact source chain with warnings as errors using only independently built project outputs. The final theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. AI assistance was used. No priority or catalogue acceptance claim is made.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [MIT](LICENSE).
