# WOWII 325: the closed-neighborhood interpretation

The [UHD catalogue entry](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) uses the edge-neighborhood minimum in the **complement** and the induced **closed** neighborhood G[N[S]] of the degree-two set S in G. We read the mismatched printed delimiter in the catalogue using its [definition 54](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json), and use definition 28 for the union of the endpoints' open neighborhoods in the complement (which contains both endpoints).

`Wowii325.conjecture325_catalogue` proves the literal finite-minimum implication when the complement has an edge. It uses Mathlib induced graphs and connected components. For complete graphs the empty minimum is undefined; `Wowii325.complete_wellTotal` proves the conclusion separately. The core argument promotes an edge witnessing the bound to an isolated K₂ component of the complement: all vertices except its endpoints are common neighbors in G. Every inclusion-minimal total dominating set then has size two. The Lean version does not need the catalogue's connectivity hypothesis.

The [printed catalogue, pp. 190–191](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=190), explicitly defines `N[S]` as the closed neighborhood. This repository documents the result under that reading and does not claim that either the WOWII catalogue or Formal Conjectures has accepted a resolution of #325.

## Prior claim and different readings

[Formal Conjectures PR #9785](https://github.com/google-deepmind/formal-conjectures/pull/9785) reports a seven-vertex counterexample without listing that graph in its description. We do not claim to know the convention used in that computation, or to have determined the historical intent beyond the current catalogue and its linked definitions.

The open- and closed-neighborhood readings really can differ. On vertices 0,…,6 with edges 02, 04, 05, 06, 14, 15, 16, 23, the open neighborhood of the degree-two set is {0,1,3}, with three components, whereas the closed neighborhood is the whole connected graph. Complement edge 01 has neighborhood size four. Thus the open version's threshold holds, while the closed version's threshold does not (the complement-edge minimum is four). The graph has total dominating set {0,2,4} and an inclusion-minimal one {1,2,3,4}, so it fails the open-neighborhood version. The example has not been identified as the graph used in #9785.

`Wowii325.OpenReading.refutes_open_reading` now independently formalizes this 7-vertex counterexample using an actual connected `SimpleGraph`. The suffix also checks the exact complement-edge minimum 4 and the open/closed component counts 3 and 1. This is a refutation of the open-neighborhood variant only, not of the published closed reading. The existing closed-neighborhood proof is unchanged byte for byte. Extended source SHA-256: `e03752e209a1f907f7255484d3e2ffd93b68536d95ba06d53b6723b2e6d17df6`.

## Reproduce

Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 are pinned. With elan installed:

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true WOWII325.lean
```

The exact source passed an independent strict replay. The printed theorem axioms are `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`. AI assistance was used for research and formalization. Lean source is MIT; proof prose is [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
