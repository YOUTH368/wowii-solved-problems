# R88 executable directed Euler extraction and positive count certificates

This round upgrades the prior R87 *existential* multigraph degree-balance/connectivity proof to an actual deterministic executable witness extractor. It is part of R84's existing parity-ordering FPT mathematical argument; no new parameter family or unrestricted conjecture is claimed.

## New executable construction

**GreedyTrail.lean** (6 strict endpoints). pickOutgoing scans the edge-occurrence list for the first edge leaving a vertex and removes exactly that occurrence. Its returned residual list is proven permutation-correct; none means no outgoing occurrence exists. greedyTrail has explicit fuel, constructs a maximal directed walk when its fuel is the edge count, and returns terminal/used/rest. Unconditionally, used++rest is the original multiset in some order and used is a real walk from the initial vertex to the returned terminal. Under the source-target imbalance equations, that terminal is the desired endpoint and residual degrees are balanced, with no unused outgoing edge there.

**ExecutableEuler.lean** (9 strict endpoints). cutWalk deterministically splits a walk at the first occurrence of a chosen vertex, preserving all occurrences and both walk semantics. extendOnce scans the remaining edges for a source vertex on the current walk, splits there, greedily extracts a closed circuit from the residual, and splices the circuit into the walk. Its success theorem under the R87 balance/connectivity premises proves strict decrease in remaining edge count. completeExec repeats this step with explicit fuel equal to the number of residual occurrences. eulerExec first runs greedyTrail and then completeExec if the endpoint is correct. eulerExec_sound proves that any actual returned some word is a permutation of the input multiset and a source-target Walk; eulerExec_success proves termination with some word under the degree-balance and weak-support-connectivity conditions; eulerExec_iff proves exact equivalence between a successful extraction and these conditions. The executable definitions use ordinary list operations, DecidableEq, finite fuel, and no classical choice. Existential correctness proofs may use standard classical axioms. This verifies executable deterministic reconstruction but does not assert a formal running-time bound or optimal implementation.

**CheckedExtraction.lean** (4 strict endpoints). checkedExtract calls the finite positive-support and integer-count checker (FiniteCountChecker) before running eulerExec on the real multigraph expanded from the proposed count function. The positive support is computed from actual counts, not a separately forgeable input. Under explicit endpoint/label-universe coverage and distinct enumerated edge types, the actual returned witness has exact per-edge multiplicities, directed walk semantics, required emission counts, and weighted objective. It returns some word iff checkCounts succeeds, and none iff checkCounts rejects. There is no reliance on an external Euler theorem or an unverified solver for a positive certificate. This is a checker/extractor; it does not search for a valid count vector using Lenstra or certify that an external solver's negative response is correct.

## Actual Lean execution

ExtractionTest.lean uses the actual executable eulerExec and checkedExtract on every 3-vertex directed multigraph count vector with at most five occurrences (including loops) and all nine source-target choices. It independently searches legal paths by choosing every possible remaining occurrence, and checks the output walk, exact arc multiplicity, label counts and cost. Lean #eval output:

    (18018, 0)
    some [(0, 1), (1, 1), (1, 0)]
    none
    some [(0, 1), (1, 1), (1, 0)]
    none

Thus 18,018 cases passed with zero failures. Example 1 requires splicing the unused loop at vertex 1 into an already closed 0→1→0 greedy trail; example 2 consists of disconnected balanced loops and is rejected; examples 3–4 use the checked extractor, accepting an exact cost certificate and rejecting the same counts with incorrect cost.

All three new proof modules / 19 printed axiom endpoints strictly author-compiled using Lean 4.33.1, -j1 -DElab.async=false -DwarningAsError=true, standard axioms only. Independent reviewer replay is separate. Exact prior generic count-flow and parent's finite certificate checker are dependencies, not counted as new. The author's later duplicate generic ExecutableWordLift.lean is intentionally excluded from publication/counts because the parent's ExecutableLabelLift provides the same mathematical/computational role and integrates the concrete graph witness. 
