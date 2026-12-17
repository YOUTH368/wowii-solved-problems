<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# WOWII #384b: a 33-vertex reduction

[The original UHD conjecture](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) asks whether the two-domination number of a finite connected simple graph on more than two vertices is at most `floor(n − t/2)`, where `t` counts distinct incident triangle counts, including zero when realized.

`Wowii384b.Kernel.exists_catalog_counterexample_le_33` proves that **if the conjecture is false, there is a connected counterexample on 3–33 vertices and no more vertices than the original failure**. The proof eliminates every remaining canonical case on 34 vertices. It neither checks all graphs on 3–33 vertices nor settles the conjecture.

For the order-34 residual at t=33, the proof uses real near-cap structure and low-degree vertices to construct at least 17 omitted vertices. At t=31, at most one selected cone center, an actual retained zero leaf and the positive low vertices give a signed first-moment lower bound from which a genuine omitted set of at least 16 follows. In both cases the number is `ceil(t/2)`, enough for the original floor inequality. Lean checks the arithmetic tables and the transfer to actual two-domination witnesses. This is not a finite-graph enumeration and does not trust an external numerical procedure.

## Exact replay

Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Compile the verified predecessors in order: [order 37](https://github.com/YOUTH368/wowii-solved-problems/tree/c5380cd5fdf64764332ed978efcc486046c039b1/wowii-384b-order37), [order 36](https://github.com/YOUTH368/wowii-solved-problems/tree/3d68f07f410b0b0c7374470252955e5d2607666e/wowii-384b-order36), [order 35](https://github.com/YOUTH368/wowii-solved-problems/tree/b5260e18f4f1b25dd9fa7baa648587a5fc5ba559/wowii-384b-order35), [order 34](https://github.com/YOUTH368/wowii-solved-problems/tree/a53568c11ab93ffee118cc190cadefc25dca957f/wowii-384b-order34). Set `b37`, `b36`, `b35`, and `b34` to those four directories and run `sh replay.sh` from this directory. `CLOSURE_SHA256SUMS` lists the exact full source closure in dependency order.

The exact chain was independently replayed with warnings as errors. The final targets use only `propext`, `Classical.choice`, and `Quot.sound`. AI assistance was used; no priority or catalogue acceptance claim.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [MIT](LICENSE).
