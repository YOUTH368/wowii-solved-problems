<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# One-factorizations for an odd-prime family of extended Petersen graphs

## The statement

Let $k\ge3$ be odd, $n=4k+1$ prime, and $X=\mathbb Z/n\mathbb Z$. For $S\subseteq\{1,\ldots,2k\}$ with $|S|=k$, the extended Petersen graph $XP(2n,S)$ has two copies of $X$. The first layer has edges of undirected cyclic lengths in $S$, the second those in its complement, and there is a spoke joining the two copies of each label. The graph is $(2k+1)$-regular.

Define the admissible set $I_k$ as follows. If $k\equiv3\pmod4$, put $r=3(k+1)/4$, let the ordinary indices be $1,\ldots,k$ except $r$, and let $j(i)$ be the rank of $i$ in their increasing order. Put $s=(5k-1)/2$. If $k\equiv1\pmod4$, put $r=(3k+1)/4$, let the ordinary indices be $2,\ldots,k$ except $r$, and let $j(i)$ again be their increasing rank. Put $s=(5k+1)/2$. In either case set

$$
I_k=\{i\text{ ordinary}:3i\ge k+5,\quad j(i)-1+2i\ne s\}.
$$

**Theorem.** For every subset $J\subseteq I_k$, take $S_J=\{2i:i\in J\}\cup\{2i-1:1\le i\le k,\ i\notin J\}$. Then $XP(2n,S_J)$ has a decomposition into $2k+1$ perfect matchings, hence chromatic index $2k+1$.

The theorem addresses an explicit infinite family of the Horák–Rosa conjecture. It does not establish the conjecture for arbitrary connection sets or composite moduli.

## Key matching criterion

Suppose each of two layers on the same odd number of labels has an edge-disjoint decomposition into $k$ spanning cycles. Suppose a matching in each layer chooses one edge from each cycle and both matchings cover exactly the same set $U$ of $2k$ labels. Their union, with all spokes outside $U$, is a perfect matching. Removing the chosen edge from a spanning odd cycle leaves an even-edge spanning path. Alternation along the path gives two near-perfect matchings, one missing each endpoint of the chosen edge. Therefore for every label in $U$ each layer has exactly one constructed near-perfect matching missing that label. Pair the two matchings with the same missing label and add its spoke. The resulting $2k$ perfect matchings and the first one partition the actual graph edges.

When $n$ is prime, every length $d\in\{1,\ldots,2k\}$ yields a spanning cycle by repeatedly adding $d$ modulo $n$. It is consequently enough to construct a simple cycle of $2k$ labels having alternate lengths $S_J$ and its complement, each length exactly once.

## An explicit cycle

Use a signed integer walk starting at zero, taking two steps for each index $i=1,\ldots,k$. An ordinary unswapped pair of steps is $(-(2i-1),2i)$; a swapped pair is $(2i,-(2i-1))$. Both have net increase one. For special indices use $(2i-1,2i)$. Traverse ordinary pairs in increasing index order, then the special pairs. Every step has absolute value at most $2k<n/2$, so its cyclic length is its absolute value. Exactly the odd-indexed steps along the walk have lengths $S_J$.

**Case A:** $k\equiv3\pmod4$. The only special index is $r=3(k+1)/4$. The $k-1$ ordinary pairs have endpoints $0,1,\ldots,k-1$. Their unswapped middle positions are $j(i)-2i$, distinct because $j(i)$ increases by at most the increase in $i$, and within $[-k-1,-1]$. Their residues are in $[3k,4k]$. The special pair goes from $k-1$ through $k+2r-2=(5k-1)/2$ and ends at $k+4r-2=n$.

**Case B:** $k\equiv1\pmod4$, thus $k\ge5$. The special indices are $1$ and $r=(3k+1)/4$, in that order after the ordinary pairs. Ordinary pair endpoints run from zero to $k-2$. Unswapped middle positions $j(i)-2i$ are distinct and lie in $[-k-2,-3]$, corresponding to residues in $[3k-1,4k-2]$. The two special pairs next visit $k-1,k+1,k+2r=(5k+1)/2$, and end at $k+4r=n$.

For a swapped ordinary index the middle position is $m(i)=j(i)-1+2i$, strictly increasing with $i$. The rank bounds $j(i)\ge i-2$ and $3i\ge k+5$ give $m(i)\ge k+2$, above all ordinary endpoints and the early special labels. In A, $j(i)\le i$ gives $m(i)\le3k-1$; in B, $j(i)\le i-1$ gives $m(i)\le3k-2$. Both lie below the unswapped residue intervals. The remaining possible conflict with the last special middle position is explicitly excluded in $I_k$. Thus the labels are distinct modulo $n$ except for the intended final return to zero. The two alternating sets of edges are the required matchings, so the criterion establishes the theorem.

For example, $k=7$, $n=29$, $J=\{4,5,7\}$ gives $S_J=\{1,3,5,8,10,11,14\}$. The walk in residues is
$$
0,28,1,27,2,26,3,11,4,14,5,19,6,17,0.
$$
It gives fifteen perfect matchings in the graph on 58 vertices.

## What this covers

The admissible interval has at least $k-\lceil(k+5)/3\rceil-1$ indices: omit at most the late special index and one possible equality $m(i)=s$. Hence the construction gives $2^{2k/3-O(1)}$ distinct connection sets for odd $k$ with prime $4k+1$. Dirichlet's theorem supplies infinitely many such primes (those congruent to 5 modulo 8). The multiplier-isomorphism result for squarefree order in Horák–Rosa's paper bounds the number of these connection sets in an isomorphism class by $2(n-1)$; thus at least $2^{2k/3-O(\log k)}$ pairwise non-isomorphic examples are supplied along these primes. These counting and external-number-theory consequences are paper-level, not part of the core Lean endpoint.

## Relation to prior work

The key matching criterion distills the mechanism of Horák–Rosa, Theorem 7, which uses it for balanced connection sets when $k$ is even and $4k+1$ is prime. Their original article also covers small orders; the example $k=3$ alone is therefore not a new discovery. The candidate contribution is the prescribed alternating length partition realized by the signed walk for odd $k$, including its freely swappable indices, and the consequent complete factorization of this family. Plain cyclic rainbow-label existence is not claimed as new; compare the rho-labeling cycle results of Fu and Wu. The unrestricted conjecture remains outside this result. Targeted searches of public literature through 26 December 2026 found no exact matching theorem for this family, not a declaration of historical priority.

- Peter Horák and Alexander Rosa, *Extended Petersen graphs*, Discrete Mathematics 299 (2005), 129–140. [DOI](https://doi.org/10.1016/j.disc.2005.03.023).
- Geňa Hahn, Conjecture 3.1 in [Open problems of the 32nd Workshop on Cycles and Colourings](https://arxiv.org/html/2411.10046v1#S3) (2024).
- Hung-Lin Fu and Shung-Liang Wu, *Cyclically decomposing the complete graph into cycles*, Discrete Mathematics 282 (2004), 267–273. [DOI](https://doi.org/10.1016/j.disc.2003.12.009).
- Related complementary-prism conjecture: [2019 workshop problem](https://www.iam.fmph.uniba.sk/amuc/ojs/index.php/amuc/article/view/1208), with work on many edge-disjoint perfect matchings [DOI](https://doi.org/10.1007/s44425-025-00022-7).

This mathematical construction and formal proof were developed with AI assistance; independent replay is a reproducibility and correctness check, not human peer review.
