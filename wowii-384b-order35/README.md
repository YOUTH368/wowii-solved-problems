<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# WOWII #384b: a 35-vertex reduction

[The UHD conjecture](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) asks whether a connected finite simple graph on more than two vertices has two-domination number at most `floor(n − t/2)`, where `t` counts distinct numbers of triangles incident to each vertex, including zero if it occurs.

The exact Lean theorem `Wowii384b.Kernel.exists_catalog_counterexample_le_35` proves that **if there is a counterexample, there is a connected counterexample on 3–35 vertices and no more vertices than the original counterexample**. The new argument excludes the remaining canonical graphs of order 36. It does not exhaust the smaller orders or settle #384b. The proof checks ranked marking scores with verified integer certificates, then constructs actual 18-vertex omission witnesses. When a near-saturated degree-nine center can have two missing pairs, invalid witness slots are removed or charged as defects; the resulting two-domination witnesses use only original graph edges. The remaining exceptional profile needs two genuine centers. `StableExtension36.lean` gives a separate supporting stable-cut lemma, not a dependency of the final reduction.

## Exact replay

Use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Start by following the [pinned order-37 replay](https://github.com/YOUTH368/wowii-solved-problems/tree/c5380cd5fdf64764332ed978efcc486046c039b1/wowii-384b-order37), then the [pinned order-36 replay](https://github.com/YOUTH368/wowii-solved-problems/tree/3d68f07f410b0b0c7374470252955e5d2607666e/wowii-384b-order36). Set `b37` and `b36` to those two compiled directories. From this directory run:

```sh
b37="$(cd "$b37" && pwd)"
b36="$(cd "$b36" && pwd)"
lp="$(cd "$b37" && lake env printenv LEAN_PATH)"
lean_bin="$(cd "$b37" && lake env which lean)"
sha256sum -c SHA256SUMS
for f in AlwaysCap36Screen StableExtension36 Pos34Geometry Pos34Close CapDefects36 Near36Numeric Near36Dual Near36Weights Near36Profile AlwaysLow36 Near36DoubleActual Single36Geometry Single36Setup Single36Marginal Single36Close Order35Final; do
  LEAN_PATH="$PWD:$b36:$b37:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$PWD" -o "$f.olean" "$f.lean" || exit 1
done
```

The exact chain was independently replayed with warnings as errors. The target prints only `propext`, `Classical.choice`, and `Quot.sound`. No external graph search is trusted by the proof. AI assistance was used. No priority or catalogue acceptance claim is made.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [MIT](LICENSE).
