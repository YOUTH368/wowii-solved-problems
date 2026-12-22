<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# WOWII #384b: only odd high-vertex counts remain at order 33

**Status update, 22 December 2026.** This package records our independent partial results, not a complete solution. An external full Lean proof has been published at [shuo44345-hub/wowii-384b-proof, commit 26bed061](https://github.com/shuo44345-hub/wowii-384b-proof/tree/26bed06175449a587d8eba338254d859a3f31b8c). [Formal Conjectures PR #10928](https://github.com/google-deepmind/formal-conjectures/pull/10928) reports an independent source rebuild and a matching final theorem declaration; its status change is awaiting external-proof registration and is not yet merged. We have checked the pinned public theorem header and citation, but do not claim to have independently rebuilt the external 703-module project. Further duplicate proof work is paused. The historical statements below describe the scope of **our** reduction only.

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

**`(31,29)`, placement and marks of the ordinary fragiles.** `odd_order33_t31_h29_ordinary_fragiles_two_large_no_small` strengthens the preceding ordinary case: if no large-side effective fragile has degree four, its two degree-three effective fragiles are both on the larger high side, they are nonadjacent, and there is no smaller-side fragile. `odd_order33_t31_h29_two_ordinary_mark_sets_differ` rules out equality of their smaller-side neighbor sets. This earlier theorem excludes equality only. The following theorem also excludes a single shared neighbor. The two exact modules were independently compiled separately in strict Lean; all printed endpoints use only standard axioms.

**`(31,29)`, disjoint ordinary crossing rows.** `Wowii384b.Kernel.odd_order33_t31_h29_two_ordinary_mark_sets_disjoint` proves that the two degree-three effective fragiles have disjoint smaller-side neighbor sets in the actual canonical failing case with no larger-side degree-four effective fragile. The proof excludes all single-overlap edge patterns by exact omission exchanges; the preceding proof excludes identical sets. This theorem alone does not eliminate the disjoint-row profile. The following exclusion does. The exact joined source is `52e5f7f6bcbd47b1d70ccfd54efe10d5fee90cd960f5d072145c06fa21d7edfd`; independent strict replay and scope audit passed, with five standard-axiom checks.

### No ordinary-only larger side in `(31,29)`

`Wowii384b.Kernel.odd_order33_t31_h29_maxcut_large_has_degree_four_fragile` starts from an actual connected canonical failing graph at `(n,t,h)=(33,31,29)` and any chosen maximum cut with a designated 15-vertex larger high side. It proves that the larger side has a high vertex of graph degree four with exactly two neighbors outside that high side. The theorem assumes neither support labels nor the existence of such a vertex. It completes the exclusion of the ordinary-only subcase, including the previously surviving two degree-three fragiles with disjoint smaller-side neighbor sets. Together with the earlier upper bound of two, this leaves one or two degree-four effective fragiles on that side. Those remaining profiles and the `(33,31)` branch are **not** eliminated.

The exact joined source SHA-256 is `9477de58c339cf7133327c04d7fd99b0a86ab6279a09c75b5852efa5dfb03072`. The independent reviewer audited the original graph exchanges and recompiled the exact overlap predecessor and final module separately in strict Lean. All three printed final-module endpoints use only standard axioms.

### Additional restrictions in the two odd-high cases

For `(33,31)`, `Wowii384b.Kernel.t33lo_clean_small_has_two_internal_edges` proves that the 15-high side contains at least two internal edges if each of its vertices has at least three graph neighbors outside that high side. Here edges count unordered pairs, and outside neighbors include low vertices. This uses an arbitrary high coloring with 16 highs on the other side; neither a maximum cut nor cleanliness on the larger side is assumed. The proof rules out the case of one internal edge by bounding pair blockers, then finds too many distinct triangle counts below 24. The preceding one-edge theorem rules out independence. Neither the whole `(33,31)` case nor the conjecture is closed.

For `(31,29)`, `Wowii384b.Kernel.odd_order33_t31_h29_large_degree_four_fragile_flip_profile` describes the exact transport of effective degree-four fragile vertices when one such vertex on the larger side is flipped in a maximum cut. The new larger side contains it and precisely the old smaller-side graph-degree-four neighbors that originally had three crossing neighbors; at most one additional vertex qualifies. A high split support next to any tied larger-side high has graph degree at least five. Under the separate assumption that no maximum cut of the indicated flipped orientation has two effective degree-four fragiles, `odd_order33_t31_h29_single_d4_at_most_one_fresh_added_site` bounds the number of eligible fresh addition sites by one. These are restrictions on the one/two-fragile cases, not their exclusion.

The two exact sources were independently reviewed and strictly replayed with pinned dependencies; all printed endpoints use only the standard three axioms.

### A maximum cut with two co-located effective fragiles in `(31,29)`

`Wowii384b.Kernel.odd_order33_t31_h29_exists_maxcut_with_two_large_fragiles_one_D4` proves that starting with a chosen maximum cut whose larger high side has size 15, there is a maximum cut with a degree-four effective fragile and another distinct effective fragile of degree three or four on the same 15-high side. The proof can use the original cut or flip a tied degree-four vertex. It does not assert this co-location in every maximum cut. Both the mixed degree-three/four and two-degree-four profiles remain possible at this stage. No 33-point residual or conjecture closure is claimed.

This verified joined module includes the earlier transport declarations and fresh-site bound; do not import it alongside `OddSingleD4FreshBound`. Replay compiles both modules separately. Exact joined SHA-256 `4bda188d0902923eee2375177506e59a01ada27b19340dee452603db93a7900d`; all 13 printed endpoints checked using only standard axioms in independent strict replay.

### Reach a maximum cut with exactly one larger-side degree-four fragile

`Wowii384b.Kernel.odd_t31_h29_reachable_one_degree_four_fragile` starts with any specified maximum cut of an actual connected canonical failing graph with `(n,t,h)=(33,31,29)`. There is a finite sequence of genuine degree-four tied-vertex flips leading to a maximum cut with 15 highs on its larger side and exactly one degree-four effective fragile there. The proof shows that if every cut reachable by these flips had two such fragiles, the mobile high vertices would reduce to a triangle with a forced support pattern. Counting distinct triangle incidences with that pattern yields a contradiction.

This shows that it suffices to search for counterexamples in this parameter case using a cut with a single larger-side degree-four effective fragile. It does not rule out two such fragiles in other cuts of the same graph, nor does it assert co-location of a degree-three fragile in the particular chosen endpoint. The earlier co-location and current reachability theorems have separately existential conclusions. No parameter case is excluded in its entirety.

The final exact joined Lean source SHA-256 is `9403b415da6d0c141068a2cfd8cff7f263a513f1f7c62691d17f50f8a761db83`. The author and a separate neutral reviewer checked the actual graph-to-flip projection, terminal rank argument, and exact strict Lean replay. All 46 printed endpoints use only standard Lean axioms.

### Refined co-location and a local fresh-candidate bound

In the actual `(33,31,29)` failing configuration, `odd_order33_t31_h29_exists_maxcut_D4_triangle_refined_normal_form` produces one maximum cut with one of three configurations on its 15-high side: two effective degree-four fragiles; co-located degree-four and ordinary degree-three fragiles with the latter having triangle count two; or a restricted configuration with a co-located ordinary degree-three fragile of triangle count three. In the last case there are precisely two larger-side fragiles and none on the smaller side. The pair is nonadjacent, the ordinary vertex has a smaller-side neighbor outside the degree-four vertex's smaller-side neighbor set, and every common smaller-side neighbor has at least four graph neighbors outside the smaller high side. The witnesses in this statement and the separately proved one-degree-four reachable-cut statement need not coincide, so the first alternative cannot be deleted here.

There are also at most three fresh eligible vertices relative to any chosen larger-side degree-four fragile. A fresh eligible vertex is a distinct larger-side nonneighbor of it, has at least two neighbors outside the smaller high side, and is adjacent to none of the old smaller-side effective-outside-two rows. The bound improves to one when that particular flip does not create a maximum cut with two degree-four fragiles on its new larger side. This is a bound on candidates, not a claim they exist.

The exact joined source `06bb8f6a759c9a96d3df5787d453f1f4a0979ecc5e04078543344fd35edb56a3` was independently strictly replayed, with 18 printed endpoints using only standard axioms. This module contains earlier transport and co-location results, so it is compiled separately from `OddSingleD4FreshBound` and `OddSingleD4MixedReduction`; downstream code should not import these overlapping modules together.

### Four smaller-side edges in the both-clean `(33,31)` case

`Wowii384b.Kernel.t33lo_both_clean_small_side_at_least_four_edges` strengthens the earlier two-edge threshold when both high sides at the same maximum cut are effective-clean. Its hypotheses concern an actual connected canonical failing graph at `(n,t,h)=(33,33,31)` with 16 and 15 high vertices on the two sides. Every high vertex has at least three graph neighbors outside its own high side; low vertices count as outside neighbors. The smaller side then contains at least four internal edges. The earlier two-edge lemma has weaker hypotheses and remains applicable with only smaller-side cleanliness.

The proof bounds the number of branching vertices on the larger side and forces two smaller-side vertices with triangle counts four and five if a three-edge smaller side survives earlier counts. Their matched partners and the other high vertices then give too many distinct low triangle counts. This rules out at most three smaller-side edges in this both-clean branch, not all such cuts or the entire 33-point case.

The exact joined source SHA-256 is `2c66865b693765a8fb702482c9e498c2d7fe6026580f47e59b574c1be845fcd7`. The author and a separate reviewer checked the actual graph hypotheses and replayed the exact Lean source in strict mode. Its five printed endpoints use only the standard axioms.

### At most four moving vertices in the degree-four flip component

For an actual connected canonical failing graph at `(n,t,h)=(33,31,29)`, start at any maximum-cut coloring. Allow only single-vertex flips at degree-four vertices with two neighbors on each side. The union of vertices that can be flipped somewhere in this reachable component has size at most four. If that union has size four, there is one fixed color whose number of moving vertices in every reachable coloring is either one or two. Also, each individual reachable coloring has at most two degree-four tied vertices.

The cap does not require two ties at the starting coloring or at all reachable colorings. It does not cover flips at vertices of other degrees or prove that the four-vertex case cannot occur. The endpoints are `odd_t31_h29_d4_mobile_card_le_four_unconditionally`, `odd_t31_h29_four_mobile_inner_levels`, and `odd_t31_h29_d4ties_card_at_most_two`. The exact joined source `a93ebe919a848288f4948f33ac18b9a0588037b818593654713e195f0d705c85` was strictly replayed by the author and by an independent reviewer; all 50 printed endpoints use only standard axioms. This module includes the earlier reachability module's source, so import one or the other, not both.

### Five smaller-side edges in the both-clean `(33,33,31)` case

`Wowii384b.Kernel.t33lo_both_clean_small_side_at_least_five_edges` strengthens the four-edge result above under exactly the same hypotheses. It rules out the case of exactly four internal smaller-side edges by splitting the number of larger-side vertices of internal degree at least two into five or six, then further splitting by the number of vertices of internal degree at least three. The remaining internal edge counts on the 15-vertex side are five through seven. This is not an exclusion of the whole both-clean case.

The exact joined SHA-256 is `1f5788363a82bd97dc6cc3b6decbadf99c8f40f4e92a0dd69c504d5db3a8f242`. The author and an independent reviewer strictly replayed the same source and separately checked the scope; all ten printed endpoints use the standard axioms. The module includes the four-edge proof, so downstream code should import one or the other, not both.

### At most three moving vertices and four cuts in the degree-four flip component

The later `odd_t31_h29_d4_mobile_card_le_three` strengthens the four-site cap above to three under the same graph and starting-cut hypotheses, with no extra clean-cut or tie-count assumption. Assuming four moving sites, the proof produces five **genuine reachable maximum cuts**, not a hypothesized pattern, and then rules out their exact configurations. With exactly three moving vertices, their induced graph is a three-vertex path (a separate no-triangle result together with a mobile-neighbor result).

The Lean endpoint `odd_t31_h29_d4_no_five_reachable_cuts` proves that five distinct reachable maximum cut colorings are impossible. In particular, any flip path with no repeated coloring has at most three steps. Walks that revisit states, flips not at a degree-four tie, and graphs outside the actual canonical `(n,t,h)=(33,31,29)` failing branch are not covered. This constrains the component but does not rule out the branch or prove #384b.

The exact joined source SHA-256 is `b0433b84b00dab35d9991e0fa973a60c4007f6813596324f6e3dbccd09bb82db`. The author and a separate reviewer checked the mathematical scope and strictly replayed the exact source with only standard axioms at the named endpoints. This final combined module contains overlapping earlier source; import it instead of its predecessor modules when using these endpoints.

### The three-moving-vertex case requires an ordinary fragile vertex

In the same actual canonical failing `(33,31,29)` branch, start at any specified maximum-cut coloring. If its degree-four single-flip component has exactly three moving vertices, `odd_t31_h29_three_mobile_reachable_ordinary_fragile` produces a reachable maximum cut with an effective degree-three fragile on its 15-high side. The companion theorem `odd_t31_h29_three_mobile_unique_ordinary` proves that the graph contains exactly one degree-three high vertex. The existence statement is for **some** reachable cut, not necessarily the starting cut or a terminal one.

The proof derives a four-state maximum-cut frame and rules out the configuration where all four cuts lack an ordinary effective fragile. In that configuration one can retain a suitable old vertex and omit two new leaves while preserving two retained neighbors per omitted vertex, contradicting failure. The formal result leaves the ordinary three-site case and the shorter components open; it does not resolve #384b.

Author and separate reviewer strictly replayed exact source `cbff1b1a1b247d0b1ada1d76e5ae1b81cbe250786d69ffd8a4e4b7365d34074d` and checked the scope independently. It includes overlapping earlier source: use this module rather than importing its predecessors together.

### A larger-side ordinary fragile at a one-tie terminal cut

Under the same exactly-three-mobile hypotheses, the Lean theorem `odd_t31_h29_three_mobile_one_d4_and_ordinary_terminal` selects a reachable maximum cut with exactly one degree-four tie and an effective degree-three high on the same 15-high side. The earlier uniqueness theorem identifies which degree-three high this must be. Thus the two properties occur in the **same** cut; this is not asserted for other cuts, and the remaining profile is not excluded.

The exact combined source SHA-256 is `256c35cf31d49882ff169c16ff0bdd7f4435344d9bbcccd11e56050d133dd8ef`. Author and an independent reviewer strictly replayed the exact source and checked the scope. Import this combined module instead of earlier overlapping modules if using this endpoint.

### All three neighbors of the ordinary fragile are high

The general lemma `odd_t31_h29_effective_degree_three_has_only_high_neighbors` applies to an effective degree-three fragile on the 15-high side of any maximum cut in the same canonical failing `(33,31,29)` branch. All three graph neighbors are high. The specialized endpoint `odd_t31_h29_three_mobile_ordinary_terminal_high_split` applies this to the reachable one-tie terminal maximum cut when there are exactly three mobile vertices: the ordinary fragile has exactly two neighbors on the opposite high side and one on its own high side. This is a further restriction, not an exclusion of the remaining branch.

The exact combined source SHA-256 is `2acbebe6d3e23efcc9733dd967853864488d9f11cfda61d5edf7db3f8634dd39`. Its mathematical scope and its strict replay were independently verified, and the endpoints use only standard axioms. Use the combined module instead of separately importing its overlapping predecessors.

### Exclusion of the entire both-clean `(33,33,31)` profile

The endpoint `Wowii384b.Kernel.oddu_no_actual_both_clean_t33_high31` excludes an actual connected canonical failing graph with 33 vertices, 33 distinct triangle counts, and 31 high vertices **if it has a genuine maximum cut** with high sides of sizes 16 and 15 for which both sides are effective-clean. Here effective-clean means every high vertex has at least three full-graph neighbors outside its own high side, including any low neighbors. This excludes that maximum-cut profile, not all of the `(33,33,31)` case or the full conjecture.

The earlier lower bound was five smaller-side edges. A recoloring involving the degree-two low vertex gives an upper bound of six, and the tight six-edge configuration is impossible. For five edges, an omission exchange forces two distinct blocking vertices for each of certain pairs of smaller-side matched endpoints. Triangle-rank bounds and incidence counts give too few available blockers. The final wrapper joins the separately checked lower bound and the new exclusions.

The exact six-edge source is `95ff2fa093c4cf3dfadcf99cb1f0dac952224746d21fa8d9cfe36db0b6c02a19`; the joined five-edge exclusion is `44b1c2d01320429071fcd98b9d2c28efd49de84bf2de27c53a3b3654773e656b`; the wrapper is `97055d8c0172beae4499214da43b7bc8579d1cb1cd666d5e6a739efc6ab4a9cc`. The author and a separate reviewer strictly rebuilt the exact modules using only standard axioms and independently checked the proof scope.

### Three moving vertices are impossible in the other 33-point profile

For an actual connected canonical failing graph in the separate `(n,t,h)=(33,31,29)` case, start at any maximum-cut coloring and allow only single flips at balanced degree-four vertices. The endpoint `Wowii384b.Kernel.odd_t31_h29_three_mobile_impossible` excludes exactly three moving vertices in its reachable component. Together with the previous cap, `odd_t31_h29_d4_mobile_card_le_two` proves that there can be at most two such vertices. The companion endpoint `odd_t31_h29_d4_no_four_reachable_cuts` rules out four distinct reachable maximum-cut colorings, giving at most three reachable colorings in the same component.

The proof selects a real terminal maximum cut with an ordinary effective fragile and separates the cases in which it is adjacent to the terminal degree-four vertex or not. In each case a suitable exchange would let sixteen vertices be omitted while each retains at least two retained neighbors, contradicting failure. This is a restriction on the specified flip component, not a count of arbitrary walks or an exclusion of cases with zero, one or two moving vertices. It does not solve #384b.

Exact joined source SHA-256: `84cae5295296eb3ea7f8581dc8b9b5ce3e9d02eca7606092d24f0452c4212706`. The author and a separate reviewer strictly replayed identical source and independently checked the scope. This combined module contains the earlier overlapping reachability, projection, and terminal modules; do not import these together.

### A normal form for the remaining `(33,33,31)` maximum cuts

In the same connected canonical failing `(33,33,31)` case, `oddu_actual_33_surviving_fragile_nonempty_and_bounded` proves that any actual maximum cut with high sides 16/15 has one to four effective fragile high vertices in total. When the larger side is clean, `oddu_actual_33_large_clean_small_fragile_normal_form` gives one or two smaller-side fragiles. Each is a degree-three vertex with one matched smaller-side neighbor and exactly two larger-side neighbors. Their larger-side neighbor pairs are disjoint. If one of those pairs is adjacent, it is disjoint from the larger-side neighborhood of any other matched smaller-side endpoint not in that fragile's edge. This last statement does not cover unmatched endpoints.

Two additional endpoints apply when the larger side is clean. If the degree-two low vertex has split supports, the smaller-side matching has at most six edges. If instead the smaller side is known to have exactly two effective fragiles, remove their two disjoint pairs of larger-side neighbors: among the remaining larger-side vertices there are at most five with internal degree at least two, at most four with internal degree at least three, and at most three nonedges between vertices of internal degree at least two. Internal degree here is still counted in the full larger high side.

The exact source `119147c7048728d2db8b4b2e6706d4d83c14dfedb667bc27a3a0ce1540d973dc` was strictly replayed by the author and independently. It restricts the remaining profiles; it does not exclude them.

### No common degree-three neighbor across a two-tie maximum cut

In the actual canonical failing `(33,31,29)` case, suppose a genuine maximum cut has two distinct degree-four ties on its 15-high side. The endpoint `Wowii384b.Kernel.odd_t31_h29_two_ties_no_ordinary_common_support` rules out an opposite-side degree-three high vertex adjacent to both ties. It does **not** assume global uniqueness of degree-three high vertices.

The proof first handles a unique degree-three high by deriving and contradicting a fixed-side role frame. Without uniqueness, two distinct degree-three highs would consume both low triangle ranks. A common opposite degree-three neighbor prevents either tie from having five triangles, because a saturated tie would make the two ties have equal triangle counts. These facts rule out the multiple-degree-three case under the same common-support assumption. This does not exclude all two-site flip components or resolve #384b.

The exact joined source SHA-256 is `4e0db99e46c3cb32b418f6aa593be018a37c317dffba4bb9c5589e07f92625eb`. The author and an independent reviewer strictly checked the exact source and its scope, and the named endpoints use only standard axioms. This combined module includes earlier overlapping proof source.

## Replay

Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. First rebuild the [pinned 187-source even-rich predecessor](https://github.com/YOUTH368/wowii-solved-problems/tree/a77df00858062408ab2dc4a31b1fd58a7f76923a/wowii-384b-order33-even-rich) and its dependencies. Set `b37`, `b36`, `b35`, `b34`, `b33`, `res33`, and `even33` to the corresponding directories. From this package run `sh replay.sh`. It concatenates the six exact parts into `Order33T31Close.lean` the two exact triple-exclusion parts into `OddTripleCanonicalExclusion.lean`, the three exact adjacent-low parts into `OddOrder33PairedExclusion.lean`, and the two exact repeated-support parts into `OddOrder33RepeatedBReduction.lean`, without inserting separators, also joins the two same-side exclusion files and the two both-clean files, and appends the exact mobile-cap suffix to the reachability module in a separate module, verifies all 48 module source hashes, and checks all 48 modules with warnings as errors. The source SHA-256 of the two-case reduction is `2cbb7533bb0ea1e694e0e97ccf8518e0a885dcf7302584dd4f8d61cf008804f3`; `CLOSURE_SHA256SUMS` pins the whole 235-source closure.

For the two-case reduction, scope and rigor were independently checked, and the exact two original modules were strictly replayed using independently verified unchanged predecessors. Both final theorems use only `propext`, `Classical.choice`, and `Quot.sound`. AI assistance was used. No priority or catalogue acceptance claim is made.

[Proof prose: CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); [Lean code: MIT](LICENSE).

## Standalone local rank-five exception lemma

[local-graph-lemma](local-graph-lemma/README.md) contains a separately
replayable finite SimpleGraph result bounding a shared non-neighbour of
the two ties under explicit low-degree disjoint-mark and distinct-rank
hypotheses. Independently checked in strict Lean. It does not yet connect
the maximum-cut cap test to these hypotheses and is not an elimination
of the full residual.

The same [local package](local-graph-lemma/README.md) now contains the
independently replayed candidate-pair avoiding capped rows lemma, allowing
ordinary degree-three vertices under the explicit outside-neighbour
margins. This is a conditional local ingredient and not a full residual
closure.

A further [conditional Q-side margin module](local-graph-lemma/OddQMargin.lean)
formalizes the local unmarked cap and marked local-flip implications.
It does not derive the whole structural bridge or close the conjecture.

The [capped split-support rank bound](local-graph-lemma/OddSplitRankLowSwapJoined.lean)
now derives the required local unmarked-neighbour restriction by an
explicit 16-omission low swap, yielding rank at most four under the
stated row and cap hypotheses. The full residual remains open.
