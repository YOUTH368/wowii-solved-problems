# Pinned LinearHadwiger near-perfect matching port

Upstream: Sergey Norin and Raphael Steiner, LinearHadwiger, https://github.com/snorin239/LinearHadwiger, commit 9ef0db5fbaba0c4bc15248b9ea83933c262559c1. Copyright 2026 Sergey Norin and Raphael Steiner. Code and repository documentation licensed Apache License 2.0; upstream `LICENSE` and `README.md` retained in `upstream/`. The upstream paper is separately CC BY 4.0 and not included. The original repository includes separate EconCSLib third-party material; none of its Lean source is included or imported in this minimal closure. Its NOTICE/README are retained only as archival attribution context.

`upstream/GITHUB-BLOBS.tsv` records GitHub blob hashes for all retrieved files. `upstream/SHA256SUMS` records exact original bytes; each original hash was checked using `git hash-object` against GitHub. The replay generates the port locally in a temporary directory, retaining the original module hierarchy and adapting two files for Lean 4.33.1. `PORT.patch` records every source change relative to pinned upstream. No new logical assumptions, axioms, or dependency downloads are intended. Original sources are never modified.

Six-module transitive closure:
1. HadwigerLean/Hypergraph/Indexed
2. HadwigerLean/Probability/FiniteBernoulli
3. HadwigerLean/Quantitative/BackwardPotential
4. HadwigerLean/Quantitative/MatchingConstants
5. HadwigerLean/Hypergraph/AlmostPerfectMatching
6. HadwigerLean/Quantitative/MatchingApplication

Upstream Lean v4.32.1/Mathlib commit 520045ab14e26149ee970e2e617ca04b09bde5d6; local port uses existing Lean4.33.1 Mathlib build. Directly reusing upstream compiled files is deliberately avoided.

EndpointAudit.lean is our independent endpoint check (assert_no_sorry and #print axioms). This is a third-party dependency; it is not counted as an original proof result. The near-perfect endpoint alone does not establish the A-perfect translated packing. This port alone does not prove the translated-block packing or Extended Petersen conjecture.

The source-only package distributes unmodified upstream files and a separate compatibility patch, under the upstream Apache-2.0 terms. During replay the patch is applied only to a local temporary copy; no ported source or compiled object is distributed. All temporary port source and object checksums are compared against independently reproduced values.
