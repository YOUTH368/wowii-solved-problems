# WOWII #232: radius and eccentricity of the periphery

For a finite simple connected graph with at least two vertices, let `r` be the radius, `B` be its set of vertices with maximum eccentricity, and `e = max_x min_{b ∈ B} dist(x,b)`. If `γₜ` is the total domination number, then **`r + e ≤ 2γₜ`**. This is the full assertion of [Written on the Wall II #232](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) on the domain where a total dominating set exists. If every vertex is peripheral, `e = 0`.

- `Wowii232.conjecture232` is the end-to-end Lean theorem. It uses the minimum size of a vertex set in which every graph vertex, including each selected vertex, has a neighbor.
- `Wowii232.radius_add_le_of_triple` proves the more general bound `r + s ≤ 2|S|` for any total dominating set `S` whenever three vertices have pairwise distances at least `s`.
- `Wowii232.radius_add_peripheralEcc_le_by_components` verifies the stronger bound `r + e ≤ |S| + 2c` for every total dominating set `S`. Here `c` is the actual number of connected components of the induced graph `G[S]`, not a decomposition supplied as a hypothesis. `connected_envelope_by_components` verifies the connector budget used for that result. The [paper proof](proof.md) gives the same bound in ordinary graph notation.

The Lean proof finds a small connected set containing the total dominating set and works in a spanning tree of that set. Its tree-distance argument is independently checkable and applies to all finite sizes. The paper explains the related published constructive radius proof and the distinct #233 result; no claim of historical priority is made. The work was developed with AI assistance.

## Reproduce

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true WOWII232.lean
```

The verified source SHA-256 is `e7fba7c9a897dde2c36f5374964233e2bf7f7502c1a21b62ee727827b37346cc`. The three standard axioms reported are `propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx`.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean code: [MIT](LICENSE).
