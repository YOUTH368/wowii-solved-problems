# Executable integer-flow certificate and global parity-order optimizer

R88 adds **22 new Lean modules / 99 new checked endpoints**; 39 inherited source modules / 293 historical checks are included for replay. All new author and independent compiler records matched exactly. No Mathlib dependency.

R87 formally reduced each refined local graph row to a bounded-dimension integer-flow problem. R88 makes the certificate and witness pipeline executable, rather than proving only existence:

1. A finite Boolean checker validates supplied counts, their actual positive support, finite balance and emission constraints, and exact cost.
2. A deterministic Euler extraction consumes accepted counts and returns the exact directed edge occurrence word, with no untrusted path certificate.
3. Deterministic label lifting produces the actual physical local vertex permutation, proving the requested cover subsequence, cost and profile for the returned order itself.
4. The count table enumerates candidate profiles and charges, at most 6^r(m+1) queries for a cover order of length r and m outside vertices. Each supplied solver answer is checked. Pruning retains genuine physical representatives. A complete positive oracle gives exact signature minima; an incomplete oracle cannot claim absence of solutions. The bounded exhaustive count oracle is proved complete and gives an unconditional executable reference table.
5. Typed components with explicit actual adjacency pullback, injective vertex embedding, base homogeneity, common cover-order mapping and exact vertex-list coverage embed the physical local tables into the original global six-signature DP. Soundness and dominance preserve the global optimum. The constructive common-cover merge reconstructs the actual global vertex permutation.
6. Final endpoint GlobalTypedBridge.typedReferenceOrder_correct proves the returned executable global reference order is globally optimal over all vertex permutations under the stated typed-decomposition representation. GlobalTypedBridge.typedGlobalOrder_correct gives the analogous conditional oracle-driven solver version.

**Scope:** the reference count oracle exhaustively enumerates bounded integer assignments and is not an implemented FPT ILP solver. The external positive solver is not trusted for unchecked positive certificates, but its completeness is a hypothesis for claiming optimality. Lenstra's fixed-dimensional ILP theorem and the whole parameterized bit runtime remain paper-level. The original unrestricted polynomial-time problem is not solved by this work. No priority claim against unknown or private results.

Core result source: EmbeddedGlobalOptimizer.lean. Replay with Lean 4.33.1: LEAN_BIN=/path/to/lean ./replay.sh
