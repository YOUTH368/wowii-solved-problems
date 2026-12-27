# Independent review: TwinCoverGraphV2

Verdict: PASS for the exact seven incremental propositions, not a full parity-ordering optimizer.

The reviewed source is byte-identical to the author version. A separate clean directory was used, inherited LEAN_PATH and LEAN_SRC_PATH unset, core Lean 4.33.1, strict invocation:
```
lean -j1 -DElab.async=false -DwarningAsError=true -o TwinCoverGraphV2.olean TwinCoverGraphV2.lean
```
SHA-256 source: 4656736a14231538f5ba16c63d44bfc67f23730ce7b7c6b709dddfd976099d8a.
SHA-256 object: 39a294d6a36594cef2bca56c797b5fb8cfc3099bb491e7dd657cd26b893ff8e2.
Source and compiled object match the author artifacts exactly. Output reports 25 checked names and no axioms beyond propext, Classical.choice and Quot.sound. No sorry/admit/custom axiom/native_decide/unsafe source declarations. Compared to R83 TwinCoverGraphFinal, all 18 preceding checked declarations are unchanged; the seven additions are:

- mergeAll_length: arbitrary many rows of common gap-count k merge into exactly k gaps, including the zero-row case.
- mergeAll_perm: flattened merge is a multiset permutation of flattened inputs without requiring equal row lengths.
- mergeGaps_empty_projection and mergeAll_empty_projection: a filter excluding every input element excludes every output element.
- mergeAll_selected_projection: when all rows have equal lengths and all rows except the selected row have empty filter projections, the merged gap-by-gap projection equals that selected row's projection.
- assembled_witness: if supplied rows contain no cover vertices, the schedule is a multiset permutation of all supplied labels plus the supplied cover labels, and its cover projection equals the specified cover order.
- assembled_clique_exact: given exactly |cs|+1 gaps in all rows, no occurrences of the selected component in any other row and all entries of the selected row belonging to that component, the merged gap-by-gap projection reproduces the row and the scheduled clique projection equals its flattening.

Proof review: mergeGaps concatenates corresponding gaps and returns a residual list when either side is exhausted; mergeAll starts from k empty gaps and folds this operation over the row list. Inductions preserve all claimed lengths, permutations and filter projections. scheduled inserts one cover label between successive gaps when both inputs have entries; hence a normal well-formed schedule of k+1 gaps and k cover labels places exactly the designated component subsequence in each designated gap. Empty gap lists and empty cover lists are handled by the equations. Existing count formulas use membership exclusion of the current outside vertex, which is satisfied for a genuine ordering without repeated labels. The adjacency model assigns a single common outside-to-cover mask to each clique and no inter-clique edges, consistent with the true-twin clique structure.

Limits / guard against overinterpreting the statements: assembled_witness does not assert pairwise distinctness, row length or exact equality to an externally specified graph vertex set; these need to hold of the input data for it to be a graph-ordering witness. Example cs=[1,1], rows=[] satisfies its premise but repeats a cover label; consequently this theorem alone cannot imply a duplicate-free graph ordering. If cs=[1] and a row has three gaps rather than two, it still asserts a multiset permutation but not correct placement in the intended two gaps. assembled_clique_exact adds the length and row exclusivity assumptions, but the last expression only compares the overall selected-clique subsequence, not explicit cumulative earlier-neighbor counts at arbitrary positions. Taken together these give useful compositional witness assembly building blocks. No objective-function preservation or optimality for global graph orders, finite graph bijection/coverage proof, or DP recurrence correctness has been established by these seven additions. The masked adjacency's B argument need not be symmetric or irreflexive in this source, so it must be specialized appropriately when interpreting the model as a simple graph.
