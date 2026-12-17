# Verified mathematics results

Public staging for results with a complete mathematical argument, strict Lean checking, and independent replay. Each result has a standalone project and an explanation of the exact statement checked. Inclusion here is not a claim of historical priority.

| Problem | Result |
| --- | --- |
| [#436c](wowii-436c/) | The two-independence bound involving the Welsh–Powell invariant and the first zero in Havel–Hakimi. |
| [#325](wowii-325/) | The well-total-domination implication using the catalogue's **closed** neighborhood; not a claim of catalogue acceptance; a 7-vertex Lean counterexample separates the open reading. |
| [REGS: hypergraph degree switches, Q1](regs-hypergraph-switches/) | Simple 3-uniform counterexamples for every fixed switch-size budget, verified in Lean. |
| [#247](wowii-247/) | Lean verification of an earlier public 37-vertex 8-regular counterexample to the total-domination bound. |
| [REGS: edge-disjoint caterpillar twins, Problem 5](regs-caterpillar-twins/) | Matching Θ(n^(2/3)) bounds for connected edge-disjoint isomorphic subtrees, verified in Lean. |
| [#232](wowii-232/) | Lean proof of the catalogue bound and its stronger component-sensitive form for each total dominating set. |
| [Steinerberger §52: row projection complexity](steinerberger-52/) | Strict Lean replay of a matching worst-case projection lower bound; the log-free upper bound is credited to prior work. |
| [Steinerberger §28: optimal fixed-volume shells](steinerberger-28-shell/) | In dimension at least four all minimizing regions are translated shells up to null sets; in dimension one the exact minimum is attained only by intervals up to null sets. Both results are Lean-verified. |
| [Steinerberger §28: the planar disk](steinerberger-28-planar/) | The same-area disk minimizes distance variance, including the extended-variance case; equality for capped laws is characterized up to translation. |

Ongoing research: [#384b formalized supporting lemmas](wowii-384b-lemmas/). The conjecture itself and the graph-order reductions are not proved by these files.

Proof prose is CC BY 4.0. Lean source is MIT.
