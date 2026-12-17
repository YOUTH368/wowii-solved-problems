<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# WOWII #384b: a 37-vertex reduction

[UHD’s official statement](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) asks whether the two-domination number of a finite connected simple graph on more than two vertices is at most floor(n − t/2), where t is the number of distinct per-vertex triangle counts.

The literal numerical theorem `Wowii384b.Kernel.exists_catalog_counterexample_le_37` proves that **if there is a counterexample, some connected counterexample exists with 3 to 37 vertices and no more vertices than the original failure**. The proof excludes the remaining canonical graphs of orders 39 and 38. It marks selected saturated ranked clique centers and checks exact integer scores for a finite family of arithmetic profiles. In the exceptional profile at order 38, the proof uses either a real low-degree pair, or the two distinct high neighbors of a degree-two singleton. These are actual graph witnesses, not an enumeration of graphs. The conjecture and the remaining orders **are not settled**.

The [separate supporting project](../wowii-384b-lemmas/) includes the theorem for at most six distinct counts at every order. Do not mix independent copies of the canonical setup in one Lean module.

## Replay exact modules

Lean 4.33.1; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory, after `lake update` and `lake exe cache get`:

```sh
lp="$(lake env printenv LEAN_PATH)"
lean_bin="$(lake env which lean)"
for f in Anchor41 Order39Numeric Order39Structure Order39MarkReserve Order39Budget Order39Tight Order39Close AlwaysCapKernel AlwaysCapNumeric AlwaysCapRank AlwaysCapMarkSum AlwaysCapGraphSetup AlwaysCapClose AlwaysCap38Numeric AlwaysCap38Rank AlwaysCap38Ord AlwaysCap38Exception AlwaysCap38Close Order37Reduction; do
  LEAN_PATH="$PWD:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$PWD" -o "$f.olean" "$f.lean" || exit 1
done
```

The exact chain was independently replayed; final outputs list only `propext`, `Classical.choice`, and `Quot.sound`. SHA-256 of `Order37Reduction.lean`: `c3593050a1984c827f2aed7b6921990bf65ebccf1e82110cad1f0262ffc759cb`. The source includes the prior reduction proof bodies without importing their old compiled final modules.

No claim of priority. The work used AI assistance. Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [MIT](LICENSE).
