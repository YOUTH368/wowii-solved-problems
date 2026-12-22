# Conditional local rank-five exception lemma for WOWII 384b

This standalone finite SimpleGraph result is a local ingredient for the
canonical n=33, t=31, h=29 residual, not a proof of the conjecture or
an elimination of that residual. It uses the incident-triangle rank
defined by the size-three clique finset, matching the official statement.

Under the stated disjoint marked-neighbour sets, degree at most four
on marks, own tie adjacency, distinct triangle ranks on marks and ties,
and tie ranks between two and four, there is at most one common
non-neighbour of both ties that sees marks in both sets. Supporting
lemmas control rank at a missing neighbour pair and characterize the
unique missing pair for rank five.

The full max-cut derivation of these hypotheses and the 16-vertex
omission argument have not been formalized here. Do not cite this
as a solution of WOWII #384b.

## Verification

Lean 4.33.1, Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474.
The frozen source is 8586 bytes; strict author and separate independent
source-first replay exited 0, four printed standard-axiom checkpoints.
Run `lake update`, `lake exe cache get`, then `sh replay.sh`.
Source code MIT. This research was developed with AI assistance.
