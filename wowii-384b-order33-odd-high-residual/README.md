<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# WOWII #384b: only odd high-vertex counts remain at order 33

[The original conjecture](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) concerns the two-domination number of finite connected simple graphs on more than two vertices. The exact Lean endpoint `Wowii384b.Kernel.exists_catalog_counterexample_le_32_or_order33_t_minus_two` starts from an actual counterexample and produces an actual connected counterexample of no larger order. It is on **3–32 vertices, or on exactly 33 vertices** in canonical form with a degree-one zero-triangle leaf and one of these two parameter pairs:

| Distinct triangle counts `t` | Vertices of degree at least 3 `h` | Remaining normalized mask codes |
| ---: | ---: | --- |
| 31 | 29 | 60–63 |
| 33 | 31 | 54, 55, 57–63 |

The previously remaining `(31,30)` branch is now ruled out as well as `(33,32)`. The proof does **not** eliminate the two odd-high 33-vertex cases, give an unconditional reduction to 32 vertices, or settle the conjecture.

The symbolic exclusion of `(31,30)` uses disjoint adjacent supports of the two degree-two vertices, changes along a maximum cut, and weighted counting of pairs whose omission would fail. In the terminal case three special degree-three vertices lie on one side, and repeated legal exchanges force a degree cap incompatible with the sorted triangle counts. The final graph witnesses are checked in Lean, not supplied by a finite-graph search.

## Conditional refinement of the `(31,29)` branch

`Wowii384b.Kernel.odd_order33_t31_h29_disjoint_split_forces_large_fragile` applies when a canonical 33-vertex counterexample with `(t,h)=(31,29)` has three degree-two vertices with pairwise disjoint support pairs, each crossing a maximum cut whose larger high-vertex side has size 15. It proves that some high vertex on that side has exactly two neighbors outside that side, counting low vertices as well as high vertices across the cut. This excludes the subcase in which all vertices on the larger high side have at least three neighbors outside it. It does **not** prove the support-pair hypothesis, exclude the remaining fragile case, or strengthen the unconditional size reduction above.

The new module uses only `propext`, `Classical.choice`, and `Quot.sound`. Its scope, argument, and strict Lean replay were independently checked against the exact source and independently replayed predecessors. Source SHA-256: `1c7813452c73fca2e7e8c0f9e0800e5d9f5693ba427ab839ea30369157a951b3`.

The follow-up `Wowii384b.Kernel.odd_order33_t31_h29_split_degree_four_fragiles_le_two` adds a restriction under the **same support-pair hypothesis**: among the 15 high vertices on the larger side of the chosen cut, at most two have graph degree four and exactly two neighbors outside the side. The companion `OddFragileBudget.lean` bounds the degree-three cases separately. The degree-four bound uses actual graph exchanges to show that a hypothetical triple blocks too many omissions for the supply of distinct triangle counts. It still does not derive the support-pair hypothesis or rule out this entire canonical branch. Both modules were independently audited and strictly replayed on the exact source. The joined exclusion source SHA-256 is `ad29daf961ca3ddae4a78276319f6ed7099b005dd8926df69a897df29f7f2f61`.

The separate theorem `Wowii384b.Kernel.odd_order33_t31_h29_lowTwo_independent` proves that in the canonical `(31,29)` order-33 case, the three degree-two vertices cannot be adjacent to one another. It starts from an actual failing graph and a maximum cut with a 15-vertex high side, **without assuming disjoint split supports**. A finite blocking budget for adding two vertices to the omitted side supplies the contradiction in the adjacent-low branch. The two other exceptional support types (a low supported wholly on the larger side, or two splits sharing the small-side support endpoint) are not excluded here. The joined source SHA-256 is `b49544ff26437a6629035fce77e51d49bba01263a8906f6c3497f0ab22cfbf4f`; the exact source, graph argument and strict replay were independently checked.

### Further restrictions in the two remaining parameter pairs

- **`(31,29)`: repeated small-side support.** `Wowii384b.Kernel.odd_order33_t31_h29_repeated_B_reduces_to_Aonly` treats three split support pairs with a repeated small-side endpoint. It constructs a maximum cut whose larger high side contains both supports of a degree-two vertex. This reduces the repeated-support case to the same-side-support case; it does not exclude that case. Exact joined SHA-256: `5369d7b90675e7425580645608d0c51e8e14e41bd8c3d11db8053ebb7c939a58`.
- **`(33,31)`: a larger high side with all outside counts at least three.** `Wowii384b.Kernel.t33lo_clean_large_has_two_internal_branching` proves that the 16-vertex larger high side then contains at least two distinct vertices with at least two same-side high neighbors each. The outside count refers to all graph neighbors outside the high side, not merely ordinary crossing degree. There is no split-support hypothesis and no whole-branch exclusion. Exact SHA-256: `3c007a52314f86bfb06b7950e9f84869a584c5087a9eeec6697e65bbaf93dc0c`.

The two exact source files and their mathematical scope were independently checked and replayed in strict Lean; their printed endpoints use only standard axioms.

### Complete support geometry for `(31,29)`; the clean-cut case of `(33,31)`

- **`(31,29)`: disjoint split supports are necessary.** `Wowii384b.Kernel.odd_order33_t31_h29_disjoint_split_supports` starts with an actual connected canonical failing graph and **any** maximum cut with a designated 15-vertex high side. It proves that all three degree-two vertices have adjacent high support pairs that cross that very cut, with all six support vertices distinct. There are also at most two degree-four high vertices on the larger side with exactly two effective outside neighbors. The proof combines adjacent-low exclusion, a reduction from repeated small-side supports, and the new full exclusion of same-side supports. The surviving disjoint-split graphs are **not** excluded. Exact combined endpoint source SHA-256: `ababdd0b817774359e80ba2397555470df7aa4b5ed3c0fc21d2b7b4ecc2fb793`.
- **`(33,31)`: both sides clean.** `Wowii384b.Kernel.t33lo_both_clean_split_actual` proves the sole degree-two vertex has adjacent high supports that cross the chosen maximum cut whenever each high vertex on **both** sides has at least three neighbors outside its own high side. This excludes same-side support only under that condition. Exact joined SHA-256: `027e63f1b2be7b77ccf4c7f6e994e5c42f2cabb3f886d39ac6602b6fcf55d6e5`. `OddT33BothClean` includes the declarations of `OddT33CleanBranching`; downstream sources should import one, not both.

The six-piece same-side reduction, the final same-side exclusion, and the disjoint-split theorem were independently audited and strictly replayed. The actual both-clean theorem was independently audited and replayed as well. Printed endpoint axioms are standard.

### Effective fragile-vertex and internal branching bounds

Call a high vertex effectively fragile if it has exactly two graph neighbors outside its own high side.

- **`(33,31)`: at most four effective fragiles in total.** `Wowii384b.Kernel.t33triple_total_effective_fragiles_le_four` gives this bound for the chosen maximum cut with a 16-vertex larger high side, without assuming either side is clean. At most two fragiles have degree four (all in the larger side) and at most two have degree three. The proof handles both configurations of the low vertex's support pair.
- **`(31,29)`: no degree-four effective fragile on the larger side.** `Wowii384b.Kernel.odd_order33_t31_h29_ordinary_internal_branching_bound` gives at most one effective fragile on the smaller side and at most `7 + 2|F_B|` high vertices on the 15-vertex larger side with two or more high neighbors there, where `F_B` is the smaller side's effective fragile set. In particular, at least six vertices on the larger side have internal degree at most one, and at least eight if `F_B` is empty. The intermediate source files separately bound pools excluding the relevant fragile vertices or their marked neighbors; a neighbor outside the smaller high side need not be an internal high neighbor.

These are bounds on surviving candidates, not exclusions of either entire branch. All three exact modules were independently audited and strictly replayed over exact dependencies.

**`(31,29)`: identical small-side rows cannot occur with two degree-four fragiles and no degree-three fragile.** `Wowii384b.Kernel.odd_order33_t31_h29_two_tied_no_ordinary_distinct_rows` takes the disjoint split support geometry established above. If there are exactly two effective degree-four fragiles on the larger side and no effective degree-three fragiles, those two vertices have different neighbor sets in the smaller high side. It does not require those sets to be disjoint and does not exclude the differing-row case. The exact source SHA-256 is `e4707410707619ef836bc384ac132d65622f34a6120093a8b370a4d6de82c986`; the scope, proof, and strict replay were independently verified.

### Split-support refinements

- **`(31,29)` retargeting.** `OddLowRetargetBlocker` applies to an eligible pair of large-side highs in the disjoint split geometry. The pair can retain two outside neighbors after both enter the smaller-side omission, and neither touches an effective fragile on that side. Swapping appropriate smaller-side support sites with their low vertices shows that at least one original row-three blocker must be outside those released support sites and have no adjacency to them. This is not a uniqueness statement.
- **`(33,31)` stronger branching restriction.** `Wowii384b.Kernel.t33lo_split_clean_large_has_three_internal_branching` assumes split support and at least three effective outside neighbors for each high in the 16-vertex large high side. It forces at least three distinct highs there to have at least two same-side high neighbors, with no cleanliness assumption on the small side. `Wowii384b.Kernel.t33lo_both_clean_split_support_is_internal_branching` also proves the large-side support itself has at least two internal high neighbors when both sides are clean. Neither result rules out the surviving split case.

The exact modules were independently checked and strictly replayed; all printed endpoints use only standard axioms.

**`(33,31)`, both-clean case.** `Wowii384b.Kernel.t33lo_both_clean_has_four_large_internal_branching` requires at least three effective outside neighbors for every high on both sides of a maximum cut with a 16-vertex larger high side. It forces at least four highs on the larger side to have at least two same-side high neighbors each. The endpoint derives split support rather than assuming it. This excludes at most three branching vertices under the two clean-side hypotheses, not the entire case.

`OddOrdinaryRetainedMark.lean` independently verifies a smaller-side omission exchange: under its retained-neighbor and nonmark conditions, the remaining mark is an obstruction only when its original outside count is three and it sees both supplied support vertices. This does not yet imply any exhaustive ordinary-fragile profile exclusion. These two modules were independently strictly replayed; all printed endpoint axioms are standard.

**`(31,29)`, ordinary fragiles.** In an actual canonical failing graph with a selected max cut whose larger high side has size 15, `odd_order33_t31_h29_one_ordinary_impossible` rules out having exactly one effective fragile vertex of degree three. Consequently, `odd_order33_t31_h29_ordinary_fragiles_exactly_two` shows that if the larger side has no effective fragile of degree four, there must be exactly two effective fragile vertices in total (both degree three). This does not rule out the two-ordinary case. The exact source was independently reviewed and strictly replayed, with six standard-axiom checks. It includes the retained-mark exchange declarations; downstream users should not import it together with `OddOrdinaryRetainedMark`.

## Replay

Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. First rebuild the [pinned 187-source even-rich predecessor](https://github.com/YOUTH368/wowii-solved-problems/tree/a77df00858062408ab2dc4a31b1fd58a7f76923a/wowii-384b-order33-even-rich) and its dependencies. Set `b37`, `b36`, `b35`, `b34`, `b33`, `res33`, and `even33` to the corresponding directories. From this package run `sh replay.sh`. It concatenates the six exact parts into `Order33T31Close.lean` the two exact triple-exclusion parts into `OddTripleCanonicalExclusion.lean`, the three exact adjacent-low parts into `OddOrder33PairedExclusion.lean`, and the two exact repeated-support parts into `OddOrder33RepeatedBReduction.lean`, without inserting separators, also joins the two same-side exclusion files and the two both-clean files, verifies all twenty-six module source hashes, and checks all twenty-six modules with warnings as errors. The source SHA-256 of the two-case reduction is `2cbb7533bb0ea1e694e0e97ccf8518e0a885dcf7302584dd4f8d61cf008804f3`; `CLOSURE_SHA256SUMS` pins the whole 213-source closure.

For the two-case reduction, scope and rigor were independently checked, and the exact two original modules were strictly replayed using independently verified unchanged predecessors. Both final theorems use only `propext`, `Classical.choice`, and `Quot.sound`. AI assistance was used. No priority or catalogue acceptance claim is made.

[Proof prose: CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); [Lean code: MIT](LICENSE).
