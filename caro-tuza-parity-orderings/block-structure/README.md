# Parity-constrained vertex orders: formal pieces of the block algorithm

Companion to the parameterized partial results for Workshop 2024 §7, Problems 7.1 and 7.2 ([original problem list](https://arxiv.org/abs/2411.10046)). This is not an unrestricted polynomial-time solution and not a full executable, formally verified block algorithm.

The Type-A rule permits zero or odd numbers of earlier neighbors in a vertex order; Type B additionally permits a vertex with no later neighbors. The defect counts violated vertices. The mathematical paper-level result (see PROOF.md) computes the optimum and a witness in fixed-parameter time in the maximum neighborhood diversity of all noncycle blocks, and in linear word-RAM time when every block is a clique or cycle.

## What is actually formalized
- BlockSignature (9 checkpoints): actual incoming/outgoing counts have a parity/zero signature; merge is associative and commutative and exactly adds counts, and penalties express the Type A/B tests.
- SignatureBuckets (4): clique rank-signature bucket arithmetic and bounds.
- HallDefect (2): exact minimal number of unpreferred finite slot assignments equals Hall deficiency, with attained minimum and budget iff.
- HallProfileCost (3): for arbitrary baseline+unit-span cost profiles, optimal slot assignment cost equals baseline sum plus Hall deficiency, including a four-bin specialization.
- ActualOneSumOrder (10): for arbitrary finite induced sets in a SimpleGraph meeting at exactly one root and with no edges crossing between their exclusive vertex sets, any two actual injective integer-rank orders glue to a single injective order preserving actual earlier/later neighbor counts away from the root, summing them at the root. Exact iff for any full signature profile.
- ActualBlockSequence (2): for a **supplied** certified list of one-root-attached actual graph pieces, all local rank orders glue into an actual global rank order realizing aggregate signatures.
- ActualOneSumDefect (2): actual attainable costs on such a graph one-sum (including the no-cross-edge premise) are exactly the attainable paired local order costs, counting non-root penalties once and evaluating the root after merge.

Three further modules extend these interfaces:
- AttachedUnitSpan (4): exact attained minimum profile and unit-span property for any nonempty set of attainable attached candidates.
- ActualCliqueSlots (10): bijective rank-slot assignments and actual induced clique orders are equivalent at the full vertex-signature profile; the arbitrary child cost and fixed parent-signature specialization is exact.
- ActualSeparatorRank (6): any two finite injective local integer-rank orders agreeing on their arbitrary shared vertex separator admit a single actual injective order on the union preserving all within-piece comparisons. This is a core ingredient for bag joins, not yet shared-edge signature bookkeeping or a complete treewidth optimizer.

These exact endpoints are not a formal algorithm for obtaining the block-cut tree, deriving its certificate from an arbitrary graph, carrying out all recurrence/assignment interfaces, reconstructing the full dynamic program, or verifying an external solver's running time. The complete block algorithm and complexity in PROOF.md remain paper-level. The general-separator theorem is an order-gluing ingredient for a prospective treewidth extension, not a proof of the full algorithm. Lean rank functions are injective on a finite vertex set, encoding a genuine order; no claim is made here of formalizing the conversion to a sorted executable list.

## Reproducibility
Lean 4.33.1, Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474, pinned external dependencies in EXTERNAL-REVISIONS.tsv. All ten project sources had strict author and independent strict replay passes. New targets were compiled from sources using previously verified independent predecessor objects; object and log digests matched the author version byte-for-byte. The 52 named axiom reports are standard Lean axioms or subsets. This is compositional independent replay with pinned cached external dependencies, not a separate cold rebuild of this exact source-only staging directory.

The stage contains no .olean files. Source and receipt checksums are provided, and compared object hashes are evidence only. Validate both receipt sets with:
    python3 check-receipts.py receipts author
    python3 check-receipts.py receipts neutral

The verifier checks logs, not provenance or actual compilation. To replay, prepare pinned Lean executable and Mathlib/transitive olean directories, set LEAN_BIN and MATHLIB_PATH, then run bash replay.sh in a fresh source-only checkout. The caller must verify the external dependency revisions against EXTERNAL-REVISIONS.tsv. It checks source hash validity, compiles in dependency order with -j1 -DElab.async=false -DwarningAsError=true, records each exit and axiom log, and rejects warnings, errors, missing or unexpected axiom reports.

Mathematical exposition CC BY 4.0; Lean and verification scripts MIT. No absolute priority or peer-review claim. The standard block decomposition, flow, and Parikh tools are cited in the paper proof.
