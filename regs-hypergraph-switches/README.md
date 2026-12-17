# Degree-preserving switches in simple uniform hypergraphs

This answers [REGS, Vertex Degrees in Uniform Hypergraphs, Question 1](https://dwest.web.illinois.edu/regs/hypdeg.html) in the negative. On 12 fixed vertices there are exactly two simple 3-uniform realizations of a certain vertex-degree vector. They differ by four deleted and four inserted edges, so no sequence of degree-preserving moves of size at most three connects them. More generally, for every fixed budget there are two simple 3-uniform realizations that cannot be joined using moves within that budget.

- **Lean-verified scope:** `RegsHyperSwitch.rules_out_three_switch_connectivity` proves the finite labeled obstruction. `only_two_realizations` proves that these are the only realizations, and `edge_change` computes the difference. The proof uses no `sorryAx`; the top-level axiom print lists `propext`, `Classical.choice`, and `Quot.sound`.
- **Lean-verified family:** `RegsHyperSwitchFamily.arbitrarily_large_switches` proves that for every budget `b`, there are simple 3-uniform realizations on `3(b+4)` labeled vertices with the same vertex degrees that cannot be connected by moves deleting at most `b` edges. This uses the general weight and cyclic matching arguments, not a search over graphs.
- **Mathematical scope beyond Lean:** [Paper proof](proof.md) also proves the nonisomorphism of the two realizations and extends the unbounded switch-size result to every fixed uniformity greater than three. These two extensions are not formalized here.

## Reproduce

With `elan` and the pinned Lean/mathlib versions:

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true RegsHyperSwitch.lean
lake env lean -DwarningAsError=true RegsHyperSwitchFamily.lean
```

Finite source SHA-256: `9b7c1ddd30ad6eb066a64bebb16dcd8f5f48c300651b27ee5b24584e55a84a68`.

Family source SHA-256: `045c15f4db32191b82b676d2ef5a0fb80087d21b2f0264836e0abb3ccbe84256`.

The threshold-weight method has direct antecedents cited in the paper proof. No claim of historical priority is made. The construction and formalization were developed with AI assistance and independently replayed against the same source.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean code: [MIT](LICENSE).
