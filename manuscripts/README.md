# Three preprints and Lean supplements

Junyan Huang · Wenzhou University · 18 December 2026

| Preprint | Files | Main result |
| --- | --- | --- |
| Balls and shells minimizing the variance of Euclidean distance | [PDF](variance/preprint.pdf) · [TeX](variance/) | Balls in dimensions 1–4 and positive-hole shells from dimension 5, with a scalar minimum for the sharp constant. |
| Unbounded switch sizes for simple uniform hypergraphs with prescribed degrees | [PDF](hyper/preprint.pdf) · [TeX](hyper/) | Two nonisomorphic realizations at any prescribed exchange size at least three, and a weighted cube for several cycles. |
| Edge-disjoint isomorphic subtrees in caterpillars | [PDF](trees/preprint.pdf) · [TeX](trees/) | Matching bounds of order n^(2/3), asymptotic coefficients and restrictions on leaf positions. |

**Version note.** The first preprint proves the shape classification. Its closing discussion of uniqueness concerns the scope of that proof. The repository's [§28 overview](../STEINERBERGER-28.md) records additional dimension-specific uniqueness results beyond the preprint and the bundled audit. The [hypergraph](../regs-hypergraph-switches/) and [caterpillar](../regs-caterpillar-twins/) projects remain available separately.

These are research preprints. The manuscripts include AI-use disclosures. This archive makes no claim of peer review or historical priority.

## Proofs and reproducibility

- [Proof map](Proof-map.md) lists 24 named results and 15 groups of supporting arguments and references. File and declaration names use the [audit directory](audit/). Line numbers point to the TeX sources above and to the Lean files in this snapshot.
- [Lean supplement index](Lean-index.md) · [verification report](Lean-review.md) · [compiler records](audit/logs/) · [download the Lean archive](Lean-review.zip).
- Lean checks formal statements. The mapping to English prose is an editorial comparison. The records combine new compilations with matching earlier source hashes. They cover 86 input modules and 17 checking programs. The 5,302 theorem entries include generated lemmas, repeated declarations and dependencies.
- Run Python 3.10+ with UTF-8 enabled. From this directory run `python verify_snapshot.py` to validate the archived bytes and compiler records before rebuilding. This consistency test does not invoke Lean.
- For a full replay use Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. The pinned Lake project is in [audit/regs-caterpillar-twins](audit/regs-caterpillar-twins/). After installing its dependencies and Mathlib cache, add the absolute audit directory to LEAN_PATH in the Lake environment and run `python replay.py --all` from audit. This rewrites compiler logs. Use a separate checkout for replay. The archive contains the original environment notes and scripts, excluding compiler binaries and caches.
- To build a preprint, run pdfLaTeX on preprint.tex three times in its own directory. The PDF and TeX files retain the author affiliation and correspondence address.
