# WOWII 436c: two-independence and the first Havel–Hakimi zero

The [UHD catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) asks whether, for a connected simple graph on more than three vertices, the two-independence number is at most `k · WP(complement G) + Δ(G[D])`. The set D consists of neighborhood dominators and k is the first step of Havel–Hakimi that produces a zero. Theorem 2.1 of DeLaViña and Pepper's [*Graffiti.pc on the k-independence number of a graph*](https://www.researchgate.net/publication/239522657_Graffitipc_on_the_k-independence) gives the general bound `β₂(G) ≤ WP(complement G) + 1` in the catalogue's notation. It leaves only `k=1` and `Δ(G[D])=0` for this argument; this reduction does not depend on a catalogue comment. The [related DeepMind PR #9783](https://github.com/google-deepmind/formal-conjectures/pull/9783) mentions #436c but does not formalize it. No claim of first solution is made.

## Lean scope

`Wowii436c.conjecture436c` bounds **every** two-independent set. Its hypotheses on k are only that k≥1 and that if k=1 the explicit first reduction of the nonincreasing degree sequence produces a zero. Thus it applies at the catalogue's first-zero index without computing later reductions. Re-sorting the first reduced row cannot change whether it contains a zero. `cutoff_iff_orderStatistic` verifies the degree-rank test defining the Welsh–Powell invariant of the complement using the degrees of G, in agreement with [UHD definitions 110, 113, 118 and 120](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json). Neighborhood domination here uses a distinct adjacent witness with closed-neighborhood containment. Allowing self-domination would enlarge D and only weaken the proposed upper bound.

If the general bound is not enough, choose a maximum two-independent set I with as many leaves as possible. A vertex x in I then sees every vertex outside I and exactly one vertex inside, so x is a neighborhood dominator. Replacing x with any leaf outside I would improve the leaf count. Every leaf support is also in I, since a support outside I would be adjacent to x and also be a neighborhood dominator. The leaf–support pairs force |I|≥p+2 for p leaves (a direct three-vertex choice works for p=1). It follows that every degree is ≤n−p−1, contradicting the first-step zero, which requires maximum degree ≥n−p.

## Reproduce

Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 are pinned. With elan installed:

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true WOWII436c.lean
```

The exact source passed an independent strict replay. The printed theorem axioms are `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`. AI assistance was used for research and formalization. Lean source is MIT; proof prose is [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
