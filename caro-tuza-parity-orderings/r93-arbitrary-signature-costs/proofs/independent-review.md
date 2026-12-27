# R93 independent review — signature-cost ordering only
No Problem 14 research was continued after explicit stop.

## Mathematical verdict
The manuscript's general six-signature per-vertex nonnegative integer cost theorem is sound on source-first review. For fixed separator permutation and profile, transition counts retain all required labels and actual full categories. Each physical vertex can be assigned to any occurrence of its refined label; transportation quotas partition the occurrence word by six signatures.

The price epigraph is exact. For any prices, the lower bound follows by summing the chosen per-item reduced costs. In an optimal assignment the alternative-category digraph has no negative simple directed cycle, because different origins have different assigned items, so cyclic reassignment preserves all quotas and strictly improves the cost. A negative closed walk would decompose into a negative simple cycle. Adding a root with zero arcs makes every category reachable. Shortest distances are integers and satisfy the necessary difference inequalities, giving equality. Choose predecessor arcs from lexicographically (weight, number of arcs) shortest paths; the arc-count coordinate strictly decreases along the parent pointers, establishing a root arborescence whose distances are those prices. The encompassing graph has at most 1+(d−1)m incoming edges per category, hence at most (1+(d−1)m)^d choices, independent of quotas. The lemma covers empty item sets and d=1; signed costs are allowed internally. The price bit length is O(input coefficient bits + log d), including per-item sums with log m.

For d=6, the extra y_a variables are ≤ the number of refined labels (bounded by k+t2^k), and the new inequalities total O(n^6) since each used class is nonempty. Nonnegative costs give integral optimal y_a and a polynomial-bit upper bound on the local optimum. Fixed integer dimension therefore suffices for a FPT proof; binary search adds only polynomial input size. Physical assignment reconstruction either uses min-cost flow or residual optimization. Separator final cost is a function of the merged six-state summary, so no loss in retaining only the least-cost component row for each profile. Projection amalgamation is unchanged.

A compact alternative uses continuous transport cells z_{v,c}, integral margins fixed by arc counts, and Lenstra §5 mixed integer programming (https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1983i/art.pdf), fixed number of integer variables. Fractional support cycles show every extreme point integral. This is exact and has O(6n) continuous variables. No new claim about the underlying LP theorem.

## Strict Lean scope
- AssignmentPrices (4): exact quota-price identity, dual lower and equality, optimality certificate.
- CategorySlots (5): count-matched assignment lifted into actual category word with exact cost.
- AssignmentExchange (5): concrete cyclic/permutation reassignment preserves quota and decreases cost.
- ActualArcCategories (3): full actual graph neighbor signature sequence equals accepted augmented arc label/signature sequence.
- ActualSignatureAssignment (3): accepted actual augmented flow counts and pair quotas yield physical ordering with exact heterogeneous signature charge.
- Independent replay of author's ShortestPrices (4) and BoundedShortestPrices (5): actual walk reduction and attained shortest-price feasibility under nonnegative closed walks.

These are local correctness components; full heterogeneous executable optimizer, forest enumeration and its completeness, fixed-dimension runtime/bit complexity are paper-level, not Lean runtime guarantees. Earlier unweighted complete reference optimizer remains separate.

## Independent tests
test_prices.py: exact integer brute quota optima with signed costs; PASS 104 matrices, 3999 quotas, including 946 checks over full finite forest candidate sets. No testing is presented as a proof of universal result.

R93-ASSIGNMENT.sha256 records own five sources, objects, strict logs. author-replay/R93-NEUTRAL.sha256 records exact independent peer replay source, object, logs.

## Final independent replay supplement

ClosedCycleReduction (5), OptimalAssignmentPrices (5), and OptimalDuality (3) were independently recompiled in addition to the first nine peer checkpoints. All 22 peer checkpoints have byte-identical source, object, and strict log. The final `OptimalDuality.optimal_dual_exists` endpoint constructs attaining integer prices directly for an optimal quota assignment, without assuming duality. All five local-bridge modules (20 checkpoints) were also independently replayed. Total: ten modules, 42 new strict checkpoints. Finite forest enumeration and end-to-end heterogeneous algorithm complexity still remain paper-level. The separate 165-graph exhaustive comparisons also passed.
