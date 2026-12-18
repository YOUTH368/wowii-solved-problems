# Edge-disjoint connected twins in caterpillars

This answers [REGS 2012, Problem 5](https://dwest.web.illinois.edu/regs/isomsub.html) up to absolute constants. Among all n-vertex caterpillars, the minimum of the largest size of a pair of isomorphic, connected, edge-disjoint subgraphs is Θ(n^(2/3)), with size measured in edges per copy. The copies may share vertices. The result removes both logarithmic factors in the bounds reported in the [REGS 2012 results](https://dwest.web.illinois.edu/regs/12results.html).

The [paper proof](proof.md) gives a reflection argument for the lower bound and a caterpillar with heavy vertices at classical Erdős–Turán ruler positions for the upper bound. Both graph-theoretic bounds themselves are formalized:

- `CaterpillarTwins.universal_lower_threshold`: every n-vertex caterpillar has such a pair of at least k edges per copy if `72*k^3 < n^2`.
- `CaterpillarTwins.existential_upper_threshold`: at every order `n ≥ 512`, there exists a caterpillar in which any such pair of at least m edges per copy satisfies `m^3 ≤ 5832*n^2`.

A caterpillar is represented up to graph isomorphism as a path with leaves attached to its vertices. The two copies are injective images of the same finite connected simple graph with disjoint images of its edges. Together the finite inequalities imply the stated order of growth. The lower certificate also permits `k=0`; the two singleton images can then coincide because their edge sets are empty. When `k>0`, edge-disjointness forces the copies to be distinct, and the usual positive-size interpretation and asymptotic result are unchanged. The top-level proofs use only `propext`, `Classical.choice`, and `Quot.sound`, and were replayed independently.

## Reproduce

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true REGSCaterpillarTwins.lean
```

Source SHA-256: `4f23c38a604f107d5faf770dfc2c033073b3952cea4512e7fd56e3e80f33e4ba`.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean code: [MIT](LICENSE).
