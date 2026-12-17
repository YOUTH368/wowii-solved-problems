<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# WOWII #384b: a 34-vertex reduction

[The original UHD conjecture](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) asks whether the two-domination number of a connected finite simple graph on more than two vertices is at most `floor(n − t/2)`, where `t` counts distinct incident triangle counts, including zero when it occurs.

`Wowii384b.Kernel.exists_catalog_counterexample_le_34` proves that **if the conjecture is false, there is a connected counterexample on 3–34 vertices and no more vertices than the original failure**. It eliminates every remaining canonical case on 35 vertices. It does not exhaust orders 3–34 or settle the conjecture.

The last case has 35 distinct counts and 33 vertices of degree at least three. Each checked arithmetic profile chooses up to two genuine centers in the graph. A nearly saturated center can lack an edge between two neighbors. For that pair the proof counts additional cases where the exceptional blocker is marked; these cases are disjoint from the ordinary omission events and use only actual adjacency to certify two retained neighbors. Exact signed score lower bounds sum to more than 17, yielding a set of at least 18 omitted vertices. The 512 cases are integer score profiles, not an enumeration of 512 graphs or of small graphs.

## Exact replay

Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Compile the matching predecessors first: [order 37](https://github.com/YOUTH368/wowii-solved-problems/tree/c5380cd5fdf64764332ed978efcc486046c039b1/wowii-384b-order37), [order 36](https://github.com/YOUTH368/wowii-solved-problems/tree/3d68f07f410b0b0c7374470252955e5d2607666e/wowii-384b-order36), then [order 35](https://github.com/YOUTH368/wowii-solved-problems/tree/b5260e18f4f1b25dd9fa7baa648587a5fc5ba559/wowii-384b-order35). From this directory, set `b37`, `b36`, and `b35` to those compiled project directories and run `sh replay.sh`. The numerical module can take several minutes. `CLOSURE_SHA256SUMS` also lists the exact source closure in build order.

The source was independently replayed with warnings as errors. Its final theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. No external numeric script is trusted by the proof. AI assistance was used. No priority or catalogue acceptance claim is made.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [MIT](LICENSE).
