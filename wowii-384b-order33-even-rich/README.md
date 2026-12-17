<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# WOWII #384b: excluding the richest even-high 33-vertex case

[WOWII #384b](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) asks whether the two-domination number of a connected finite simple graph on more than two vertices is at most `floor(n − t/2)`, when `t` is the number of distinct incident-triangle counts.

The Lean theorem `Wowii384b.Kernel.exists_catalog_counterexample_le_32_or_narrow_order33` starts from an actual counterexample and produces a connected counterexample of no larger order. It has 3–32 vertices, **or** it is a canonical graph on exactly 33 vertices with a degree-one zero-triangle leaf and one of these combinations. Here `h` counts vertices of degree at least three, and the mask is the normalized cap code of the linked predecessor package.

| `t` | `h` | Remaining mask codes |
| ---: | ---: | --- |
| 31 | 29 | 60–63 |
| 31 | 30 | 61–63 |
| 33 | 31 | 54, 55, 57–63 |

The previous fourth case `(t,h)=(33,32)` is excluded. For `h=t−1` the retained 33-vertex case still requires a degree-three vertex with no degree-one neighbor. These conclusions do **not** establish a reduction to 32 vertices or resolve the conjecture.

The structural theorem `no_failure_even_rich_single_leaf` handles all canonical graphs with `n=t=2m+1`, `h=2m`, `m≥16`, and an actual degree-one leaf. The proof uses balanced maximum cuts. At most two high vertices have just two crossing neighbors. Exchanging one omitted vertex for a safe pair then bounds the triangle counts of the regular vertices on each side. The leaf contributes no triangle; the relative twin argument does not require equal adjacency to the leaf. This is a symbolic argument, not graph enumeration.

## Replay

Use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. First build the [pinned 185-source order-33 residual classification](https://github.com/YOUTH368/wowii-solved-problems/tree/55a23c83a2e903f9ebaa1bc0df35048112ab0067/wowii-384b-order33-residual) and its predecessors using their exact manifests. Set `b37`, `b36`, `b35`, `b34`, `b33`, and `res33` to those directories; run `sh replay.sh` here. This package adds two exact Lean files; `CLOSURE_SHA256SUMS` pins all 187 sources in dependency order. Final file SHA-256 `c43673beee1e23b3d76d3d08597ecf1f2c9942b659d0094685c7a0709603a864`.

The source scope and mathematical argument were independently examined. All predecessor source hashes were checked, and the two new files were independently replayed with warnings as errors over independent predecessor outputs. The final endpoints use only `propext`, `Classical.choice`, and `Quot.sound`. AI assistance was used; no priority or catalogue acceptance claim.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [MIT](LICENSE).
