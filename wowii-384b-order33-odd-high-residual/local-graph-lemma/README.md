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

## Candidate pair avoiding capped rows

`OddCandidate.lean` gives an independently checked finite SimpleGraph
candidate-pair lemma. With disjoint A and Q, at least four candidates
in a matching-induced S subset of Q, capped rows Z with at least three
neighbours outside A and at most one outside Q, distinct incident
triangle ranks at least two on Z and two excluded rank-2-to-4 ties,
there are two nonadjacent candidates whose omission together with
A minus any retained w leaves at least two neighbours for every Z row.
Ordinary degree-three vertices are allowed under these hypotheses.
This only handles the capped rows: it does not derive the margins or
certify all other omitted vertices, hence is not a complete branch proof.

Exact source 12705 bytes, SHA-256 7f19bc37d67c2cdaacb3e88aed4c1e36185427d4b29276bedea5ab0ad85095a7.
Independent source-first mathematical audit and exact fresh strict Lean
replay passed, all three checkpoints standard axioms only.

## Conditional Q-side margin reduction

[OddQMargin.lean](OddQMargin.lean) proves actual finite SimpleGraph
lemmas deriving the unmarked outside-A cap from the local 16-omission
test; rank at least two implying degree at least three; the unmarked
outside-Q profile (at least three outside-Q neighbours or the
specified degree-three profile); and marked outside-Q margin at least
three under an explicit local maximality inequality after the
balanced-tie flip. The module does not derive the local flip
maximality hypothesis from a global maximum cut or prove the full
canonical residual closure. It is a conditional graph ingredient.

Exact source 6028 bytes, SHA-256
6e53a98ea4f8fd6d9b3716f366370cefab713b01af57f013c05164f2401ec0f2.
Source-first mathematical audit and independent exact strict replay
passed, all four named checkpoints standard axioms.

## Composed capped split-support rank bound

[OddSplitRankLowSwapJoined.lean](OddSplitRankLowSwapJoined.lean)
formalizes the local omission cap and the actual low-vertex swap
for finite SimpleGraph. In particular, under the specified
disjoint A/Q rows, A size 15, split low vertex of degree two,
two tie rows missing the unmarked Q vertices and having the
specified outside-A margin, all other A rows having outside-A
margin at least three, at most three marks, and absence of a
feasible 16-vertex omission, any capped split support whose
only possible outside-Q neighbour is its split low has triangle
incidence rank at most 4. This derives the unmarked-Q-neighbour
restriction from the explicit omission test, rather than assuming it.
It does not establish the inherited margins, existence of such
split supports, a complete remaining structural branch or WOWII #384b.
The exact 12191-byte file passed strict independent source-first
replay, five printed standard-axiom checks.
