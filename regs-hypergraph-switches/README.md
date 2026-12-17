# Degree-preserving switches in simple uniform hypergraphs

This answers [REGS, Vertex Degrees in Uniform Hypergraphs, Question 1](https://dwest.web.illinois.edu/regs/hypdeg.html) in the negative. On 12 fixed vertices there are exactly two simple 3-uniform realizations of a certain vertex-degree vector. They differ by four deleted and four inserted edges, so no sequence of degree-preserving moves of size at most three connects them.

- **Lean-verified scope:** `RegsHyperSwitch.rules_out_three_switch_connectivity` proves the finite labeled obstruction. `only_two_realizations` proves that these are the only realizations, and `edge_change` computes the difference. The proof uses no `sorryAx`; the top-level axiom print lists `propext`, `Classical.choice`, and `Quot.sound`.
- **Mathematical scope beyond Lean:** [Paper proof](proof.md) gives arbitrary switch sizes for every fixed uniformity at least three and explains why the two original realizations are nonisomorphic. These general claims are not formalized in this release.

## Reproduce

With `elan` and the pinned Lean/mathlib versions:

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true RegsHyperSwitch.lean
```

Source SHA-256: `9b7c1ddd30ad6eb066a64bebb16dcd8f5f48c300651b27ee5b24584e55a84a68`.

The threshold-weight method has direct antecedents cited in the paper proof. No claim of historical priority is made. The construction and formalization were developed with AI assistance and independently replayed against the same source.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean code: [MIT](LICENSE).
