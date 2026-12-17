# WOWII 393c: independent Lean verification

This repository independently reconstructs and checks the intersection version of Written on the Wall II #393c, as presently stated by the [official UHD catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json). This is a reproduction, not a first solution. Credit for the earlier public proof and formalization goes to Jonas J. Gebendorfer (RhudeJJJJ); see [issue #7266](https://github.com/google-deepmind/formal-conjectures/issues/7266), [PR #7380](https://github.com/google-deepmind/formal-conjectures/pull/7380) and the [pinned prior Lean source](https://github.com/RhudeJJJJ/formal-conjectures/blob/91c08d593e6cec256e585630e31039b7847fea0d/Proofs/PendantTwoDominationProof.lean).

## Statement and proof

Let P be the set of degree-one vertices, S=N(P), X=V\N(S), and let B be the vertices with exactly one neighbor in P∪S. Set D=X∪S∪B. Every leaf belongs to B, so P∪S⊆D. Every vertex outside D has a neighbor in S (it is outside X), and does not have exactly one neighbor in P∪S (it is outside B). It therefore has at least two neighbors in D. Thus |D|≤|X|+|S|+|B|.

The Lean theorem `Wowii393c.conjecture393c` is stated as an explicit two-dominating witness of the bounded size. This gives the upper bound on the minimum two-domination number. Here `N` means the open neighborhood, and each vertex **outside** the witness must have two distinct neighbors in it.

## Verify

Install elan, then from this directory run:

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true WOWII393c.lean
```

Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Independent second replay passed; the theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. The reconstruction and checking used AI assistance.

Code is MIT; this mathematical write-up is [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
