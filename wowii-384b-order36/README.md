<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# WOWII #384b: a 36-vertex reduction

[The original conjecture](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) bounds the two-domination number of a connected finite simple graph on more than two vertices by `floor(n − t/2)`, where `t` counts distinct per-vertex triangle counts, including zero if it occurs. A vertex outside the retained set needs two distinct neighbors inside it.

`Wowii384b.Kernel.exists_catalog_counterexample_le_36` proves that **if the conjecture is false, there is a connected counterexample on 3–36 vertices, no larger than the original counterexample**. It excludes 37 vertices in the canonical reduction. It does not check the remaining orders exhaustively or settle the conjecture.

The ordinary ranked marking argument leaves two exceptional profiles at order 37. When there are 36 high vertices, the proof uses their distinct sorted counts and credits a degree-one leaf only when one is actually present. When there are 35 high vertices, the proof handles single- and double-center configurations with actual edge witnesses; in a nearly saturated cap, the endpoints of the missing edge are not credited as supports. In all cases it certifies a set of at least 19 omitted vertices. The [separate all-order theorem](../wowii-384b-lemmas/) settles the conjecture when there are at most six distinct triangle counts.

## Replay

Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Follow the [order-37 replay](https://github.com/YOUTH368/wowii-solved-problems/tree/c5380cd5fdf64764332ed978efcc486046c039b1/wowii-384b-order37) first. Then, from this directory, with `base` pointing to the verified order-37 checkout directory containing the compiled Lean modules:

```sh
base="$(cd "$base" && pwd)"
lp="$(cd "$base" && lake env printenv LEAN_PATH)"
lean_bin="$(cd "$base" && lake env which lean)"
for f in AlwaysCap37Numeric AlwaysCap37Screen Near37Structural Near37MixedDual Near37MixedApply Near37SingleNumeric Near37DoubleActual Near37Profile High36Numeric High36Geometry High36Weighted High36Close Single37Local Single37Weights Single37Geometry Single37Setup Single37Marginal Single37Close Order36Final; do
  LEAN_PATH="$PWD:$base:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$PWD" -o "$f.olean" "$f.lean" || exit 1
done
sha256sum -c SHA256SUMS
```

The exact chain was independently replayed with warnings as errors. The final theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. No external graph search is trusted by the proof. The work used AI assistance. No claim of priority or catalogue acceptance is made.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [MIT](LICENSE).
