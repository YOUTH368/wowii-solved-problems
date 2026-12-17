<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# WOWII #384b: a 40-vertex reduction

[The UHD catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) asks whether every finite connected simple graph on more than two vertices satisfies the stated two-domination bound in terms of distinct per-vertex triangle counts.

The endpoint `Wowii384b.Kernel.exists_catalog_counterexample_le_40` proves that **if there is any counterexample, some connected counterexample has between 3 and 40 vertices and is no larger than the original**. The accompanying canonical result retains the triangle-edge shape and odd distinct-count condition. The proof closes the cases of order 41, including the final case of 39 high-degree vertices, using a constrained maximum cut and an exact integer marking certificate for the cap patterns. The 64 patterns are degree-upgrade masks, not a graph enumeration. We do not claim that all graphs of order at most 40 have been checked or that the conjecture is solved.

See the [separate supporting-lemma project](../wowii-384b-lemmas/) for the every-order theorem when at most six distinct counts occur and earlier stages. The two projects can be replayed independently; do not import both copies of the canonical setup in the same Lean module.

## Reproduce in sequence

Lean 4.33.1; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Keep these as two modules, not one concatenated source. From this directory:

```sh
lake update
lake exe cache get
lp="$(lake env printenv LEAN_PATH)"
lean_bin="$(lake env which lean)"
LEAN_PATH="$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$PWD" -o Anchor41.olean Anchor41.lean
LEAN_PATH="$PWD:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$PWD" -o Order40.olean Order40.lean
```

The exact sources were replayed independently in this sequence. SHA-256:
- `Anchor41.lean`: `1a6ab8c37988f97a4dfd7b689a0e45f655bb45bd26be1e8071c15861a8d1280b`.
- `Order40.lean`: `b625100b2c4ea5aeda0076b2447043e0fba65781ee2a4f560e6e6934589b53d1`.

The final statements use only `propext`, `Classical.choice`, and `Quot.sound`. No external collection of cases is trusted. This work used AI assistance and makes no priority claim. Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [MIT](LICENSE).
