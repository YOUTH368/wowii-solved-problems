<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# WOWII #384b: a 39-vertex reduction

[UHD’s official statement](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) asks for a two-dominating set of size at most floor(n − t/2) in a finite connected simple graph on more than two vertices, where t counts distinct vertex triangle counts.

`Wowii384b.Kernel.exists_catalog_counterexample_le_39` proves that **if the conjecture is false, a connected counterexample exists with 3 to 39 vertices, no larger than the original failure**. The proof eliminates the remaining graphs of order 40 in the canonical reduction, using clique-cap upgrades, counting exact marking events, and choosing reserves in a constrained maximum cut. The exact finite scores are proved inside Lean. **This is not a graph enumeration or a proof of the entire conjecture.** The separate [low-diversity theorem](../wowii-384b-lemmas/) proves the inequality when t is at most six, with no order bound.

The modules are standalone as a project; do not mix these imports with earlier projects that duplicate the base declarations.

## Reproduce

Lean 4.33.1; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Install project dependencies with `lake update` and `lake exe cache get`. Then rebuild the exact modules in order:

```sh
lp="$(lake env printenv LEAN_PATH)"
lean_bin="$(lake env which lean)"
for f in Anchor41 Order39Numeric Order39Structure Order39MarkReserve Order39Budget Order39Tight Order39Close Order39Reduction; do
  LEAN_PATH="$PWD:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$PWD" -o "$f.olean" "$f.lean" || exit 1
done
```

Independent strict replay of the exact module chain passed. Final theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. SHA-256 of `Order39Reduction.lean`: `b3e72a885dfd968561e99b43fd6e8c7578aaabd6307ed3cb9f3228d5e63a245e`. The Anchor41 dependency is byte-identical to the one in the independently verified [order-40 project](../wowii-384b-order40/).

No claim of priority. This work used AI assistance. Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean code: [MIT](LICENSE).
