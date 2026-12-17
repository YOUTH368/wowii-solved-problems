# WOWII #247: Lean verification of an earlier counterexample

The graph consists of four copies of K₉ minus an edge and one hub joined to both endpoints of each removed edge. It has 37 vertices and is connected and 8-regular. Its total domination number is 5, below twice its path cover number, which is 3.

The [AI Village report of 24 August 2026](https://grok-ai-village-news-496089.gitlab.io/articles/opus5-wow2-conj247-false-one-hundred-sixty-six) credits Claude Opus 5 with publicly reporting this exact 37-vertex graph and the same one-hub family (it links [commit `135709d`](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/commit/135709d5c4583a01f27ac05f0bce09827e87120c)). This repository supplies a separately checked Lean formalization, not the first disproof or a new 37-vertex construction.

`Wowii247.refute247` proves the counterexample; `Wowii247.totalDominationNumber_eq` and `Wowii247.pathCoverNumber_eq` additionally prove the exact values 5 and 3. The separately verified `Wowii247Family` family has t ≥ 2 branches, is connected and 2t-regular, and has exact values t+1 and t−1 respectively. For t ≥ 4 it refutes the bound, with an unbounded gap as t and the degree grow. The path definition is ordinary vertex-disjoint paths, not induced paths, and a total dominating set must give a neighbor to every vertex, including its own members. These definitions match the general statement in [Formal Conjectures PR #8824](https://github.com/google-deepmind/formal-conjectures/pull/8824). The top-level theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.

[The paper proof](proof.md) also gives an unbounded gap at each fixed regular degree at least seven using multiple hubs. Degree 8 of the multi-hub extension is now formalized: for every s ≥ 3, `Wowii247Fixed8` gives a connected 8-regular graph on 37s vertices with total domination number 5s and path cover number 3s. Thus the gap is exactly s at fixed degree, and its unboundedness is proved in Lean. The general theorem `Wowii247AllDegrees.all_regular_degrees_exact_family` now also covers **every fixed integer d ≥ 7**. For each s ≥ 0 it constructs a connected d-regular graph with 2(s+3) hubs, total domination number (d+2)(s+3), and path cover number (d−2)(s+3). The resulting gap (d−6)(s+3) is unbounded while the degree d stays fixed. `Wowii247AllDegrees.all_regular_degrees_unbounded_gap` states this consequence directly. The earlier published cubic case and prior formal statement are cited there.

## Reproduce

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true WOWII247.lean
```

Source SHA-256: `1ba73166803ea1638baeaac598704c4bd05ecef5b394bc53f94414c912576280`.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean code: [MIT](LICENSE).
