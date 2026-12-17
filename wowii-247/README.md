# WOWII #247: Lean verification of an earlier counterexample

The graph consists of four copies of K₉ minus an edge and one hub joined to both endpoints of each removed edge. It has 37 vertices and is connected and 8-regular. Its total domination number is 5, below twice its path cover number, which is 3.

The [AI Village report of 24 August 2026](https://grok-ai-village-news-496089.gitlab.io/articles/opus5-wow2-conj247-false-one-hundred-sixty-six) credits Claude Opus 5 with publicly reporting this exact 37-vertex graph and the same one-hub family (it links [commit `135709d`](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/commit/135709d5c4583a01f27ac05f0bce09827e87120c)). This repository supplies a separately checked Lean formalization, not the first disproof or a new 37-vertex construction.

`Wowii247.refute247` proves the counterexample using the sufficient bounds `totalDominationNumber ≤ 5` and `pathCoverNumber ≥ 3`. The path definition is ordinary vertex-disjoint paths, not induced paths, and a total dominating set must give a neighbor to every vertex, including its own members. These definitions match the general statement in [Formal Conjectures PR #8824](https://github.com/google-deepmind/formal-conjectures/pull/8824). The top-level theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.

[The paper proof](proof.md) gives exact values for the example and an unbounded gap at every fixed regular degree at least seven; the exact equalities and general families are not formalized here. The earlier published cubic case and prior formal statement are cited there.

## Reproduce

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true WOWII247.lean
```

Source SHA-256: `f4e1ab552d63dfc0b6a1ef850870649e89b97e398ab2b5d8d14b2ac31b24af35`.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean code: [MIT](LICENSE).
