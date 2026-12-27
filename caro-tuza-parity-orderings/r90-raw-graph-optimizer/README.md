# End-to-end raw graph parity-order optimization

13 new Lean modules / 53 independently checked endpoints; 80 prior modules / 503 prior endpoints in the two adjacent R88/R89 source packages. All new author and neutral source, compiled object and log bytes match exactly. Core Lean/Std only.

## Main theorem

Given a raw finite vertex list without duplicates and a symmetric Boolean adjacency function, choose thresholds k,t and Type A or Type B objective. The executable `GraphDeletionBridge.rawActualOptimize` runs the actual R89 bounded modulator recognition, constructs the actual connected components of survivors, labels each by the exact finite twin equivalence, constructs the typed graph representation and global signature/count-flow optimization pipeline, and returns an actual raw vertex ordering. Endpoint `rawActualOptimize_correct` proves that every returned ordering is a vertex permutation and achieves the global minimum number of violating vertices among all vertex permutations of the original graph. Endpoint `rawActualOptimize_failure_iff` proves that failure occurs exactly when there is no set of at most k vertices whose removal leaves every component with at most t neighborhood types. This is no longer conditional on a supplied graph representation, component oracle, or type graph.

The decoder gives an exact bijection on valid tags, preserving actual adjacency. The local base type map is formed by the greedy finite twin representative scan; the type adjacency checks actual distinct pairs, with homogeneous cross and internal edges. Recovered components satisfy t-type bound and the refined label count is at most k+t*2^k. The actual typed family discharges all earlier representation and cover inverse conditions. Integer counts, local witnesses, global signature DP, and inverse raw order are from the previously verified executable pipeline.

**Limits:** the reference optimizer uses exhaustive bounded integer-count enumeration rather than a fixed-dimensional ILP implementation. Correctness and recognition search-node bounds are formally verified; the efficient paper-level FPT bit-complexity follows using fixed-dimensional ILP and the polynomial graph recognition, but is not an executable FPT runtime theorem in Lean. The general unrestricted Type-A/B polynomial-time problem remains unsolved by this work. Small actual Lean evaluations supplement the proofs; the reference algorithm may be very slow.

## Prior work and scope

Original question: Caro–Tuza, Workshop on Cycles and Colourings 2024 §7 (https://arxiv.org/html/2411.10046v1#S7); neighborhood diversity: Lampis, Algorithmica 64 (2012), DOI 10.1007/s00453-011-9554-x; scattered graph class deletion Jacob et al. JCSS 138 (2023), DOI 10.1016/j.jcss.2023.05.005; fixed-dimension ILP Lenstra, Math. Oper. Res. 8 (1983), DOI 10.1287/moor.8.4.538. These established tools are not new. Targeted public searches on December 27 did not find the exact combined objective, structure and witness algorithm; no absolute priority claim. AI-assisted research and independent AI Lean replay are not human peer review.

Replay from checkout with adjacent R88/R89 packages using Lean 4.33.1, `LEAN_BIN=/path/to/lean ./replay.sh`.
