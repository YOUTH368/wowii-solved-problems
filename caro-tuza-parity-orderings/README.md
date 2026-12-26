# Parity vertex orderings of complete multipartite graphs

**Verified special-case result; not a solution of the unrestricted open problems.**

This research note studies the Type-A (odd-or-zero) and Type-B (odd-or-zero, with a sink exception) vertex orderings from Caro and Tuza, and from Section 7 of the 32nd Workshop on Cycles and Colourings problem list (2024).


**Further result (26 December 2026):** [Fixed-parameter algorithm with bounded neighborhood diversity](neighborhood-diversity/README.md). The actual-graph exact-defect-to-support-ILP reduction is independently Lean-verified (11 modules, 67 named checkpoints); the deterministic $2^{O(k^3)}N^{O(1)}$ algorithm follows from an external Parikh-membership theorem, with runtime proof at paper level. General unrestricted complexity remains unresolved here.

## Result

Let a finite complete multipartite graph have $r$ nonempty parts, and let $p$ be the number of parts of odd cardinality. For an ordering of its vertices, let $a(v)$ count adjacent vertices earlier in the order and $b(v)$ count adjacent vertices later in the order.

- Type A requires $a(v)=0$ or $a(v)$ odd.
- Type B also permits positive even $a(v)$ when $b(v)=0$.

Define $e_A$ and $e_B$ to be the smallest number of violating vertices over all orderings, respectively. If $r\le1$, both are zero. Otherwise,

$$
e_A=\begin{cases}1 & p=0,\\ \lfloor(p-1)/2\rfloor & p\ge1,\end{cases}
\qquad e_B=\max(0,\lfloor p/2\rfloor-1).
$$

Consequently A exists iff $r\le1$ or $p\in\{1,2\}$; B exists iff $p\le3$. The difference $e_A-e_B$ is at most one; when $r\ge2$ it equals one exactly when $p=0$, or $p\ge3$ is odd.

Example: $K_{3,3,2}$ has two odd parts, so an A ordering exists. $K_{3,3,3,3,2}$ has four odd parts, so both A and B require at least one violation. This is the exact optimum, not just a bound.

See [Proof](PROOF.md) for the counting argument. For the exact formal declarations, see [MultipartiteGeneralOrder.lean](formal/source/MultipartiteGeneralOrder.lean), [MultipartiteMinB.lean](formal/source/MultipartiteMinB.lean), and [MultipartiteGap.lean](formal/source/MultipartiteGap.lean).

The finite graph is a Lean `SimpleGraph V` with part labeling $f:V\to\mathbb{N}$, satisfying adjacency iff labels differ. The theorem optimizes over permutations of a base list with prescribed part multiplicities; taking a complete duplicate-free enumeration of vertices gives the usual vertex-order problem. Empty part slots are permitted. The proof uses reverse orders, so counting neighbors in the remaining tail is precisely counting earlier neighbors in the forward order.

## Scope and attribution

This is a complete classification and exact optimum for complete multipartite graphs only. It neither decides the unrestricted algorithmic problems nor claims a peer-reviewed result. Caro and Tuza already prove Type B for bipartite graphs and give a sufficient Type A condition covering complete bipartite graphs with at least one odd part; these are prior results, not contributions claimed here. The distinction of the present statement is the exact general multipartite formula including minimum violation counts. Literature search is limited; no absolute priority claim is made.

- Yair Caro and Zsolt Tuza, *Monochromatic Graph Decompositions Inspired by Anti-Ramsey Theory and Parity Constraints*, Mathematics 12 (2024), article 3665. DOI: [10.3390/math12233665](https://doi.org/10.3390/math12233665), Definitions 2–3 and Problems 12–13.
- Alfréd Onderko (ed.), *Open problems of the 32nd Workshop on Cycles and Colourings*, [arXiv:2411.10046v1](https://arxiv.org/html/2411.10046v1#S7), Section 7.

AI-assisted mathematical discovery, formalization, and independent automated checking. Repository release steward: YOUTH368. The proof has not been reviewed by a human journal referee.

## Reproduction

Toolchain Lean 4.33.1; Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. Seven Lean files, 38 named checkpoints, independently rebuilt from exact source with warnings as errors. All objects and logs byte-match the first compilation. See the [source-only formal package](formal/README.md), its exact source hashes, pinned external revisions, module order, genuine compiler receipts, and replay script. The independent replay was compositional, using already-pinned external library objects, not a cold dependency-download run.

This directory is the initial verified staging snapshot pending creation of a dedicated problem repository.

Code: MIT ([LICENSE-MIT](LICENSE-MIT)); prose and proof: CC BY 4.0 ([license](https://creativecommons.org/licenses/by/4.0/)).
