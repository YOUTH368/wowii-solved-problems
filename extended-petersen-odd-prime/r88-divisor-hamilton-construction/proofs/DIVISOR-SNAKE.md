# Explicit infinite normalized divisor-direction Hamilton decomposition

Let n=4k+1=A M with A≥3, M≥3 and A odd. (The displayed equality already forces M odd.) On the cyclic group Z/n, consider the simple undirected graph with positive generators 1 and A. There are two length orbits, one edge of each orbit per vertex. The direct construction below partitions them into two actual Hamilton cycles. No BFM theorem is needed for this subcase.

Write A=2L+1 and T=A(M−1)=n−A. Represent a residue by r+A c with 0≤r<A and 0≤c<M. For the first cycle, use the bijective order
  snake(i) = floor(i/M)+A*j(i), i=0,...,n−1,
where j(i)=i mod M if floor(i/M) is even, and M−1−(i mod M) otherwise. In each row this uses all the A-edges that do not wrap the last column back to the first. It joins successive rows by a unit edge at the top of each even row and at the bottom of each odd row, including the final edge from n−1 to 0 (since A is odd).

The complement cycle is another closed formula. For t=0,...,L−1 list the four vertices
  2t, 2t+1, T+2t+1, T+2t+2,
and then list the consecutive integers from A−1 through T. Every vertex occurs exactly once: the quadruples exhaust the low-end vertices 0,...,A−2 and high-end vertices T+1,...,n−1, while the final interval contains the remaining vertices. It uses precisely the previously omitted A-wrap edges, unit edges from low even origins and high odd origins, and the long central run. Its final edge from T to 0 has generator A.

The mathematical proof checks bijectivity of each formula, classifies every consecutive edge including the closure, establishes disjoint actual edge sets (including reversal), and obtains exact coverage from their sizes n+n=2n and the two-orbit edge-cover cardinality. Closed formulas make the proof valid for an infinite divisor-direction family, not just a finite list of moduli.

By unit multiplication one obtains the same actual decomposition for the pair (A u,u) whenever u is a unit modulo n. Sign replacement and swapping the two generators are also exact graph invariances.

Scope: a general normalized nonunit generator may be A v with gcd(v,n/A)=1 but v not congruent to ±1 mod n/A. Its wrap twist need not equal ±1. The present formula handles the normalized divisor directions, not all possible normalized nonunits or all BFM instances. In particular, no claim about arbitrary connection-set EPG edge-coloring is made from this pair decomposition alone.

This construction is a direct specialization of the known row-expansion ideas in Bermond–Favaron–Mahéo, *Hamiltonian decomposition of Cayley graphs of degree 4*, JCTB 46 (1989), DOI 10.1016/0095-8956(89)90040-3. The mathematical result is an instance of that established general theorem, not a new historical Hamilton decomposition existence theorem. The contribution is the explicit closed-form construction and its exact source-level Lean proof where all modules are independently verified.
