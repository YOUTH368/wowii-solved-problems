# Proof of the exact multipartite optimum

Write the nonnegative multiplicities as a list $s$, and let $p(s)$ and $r(s)$ count odd and positive entries, respectively. Construct an order backwards: delete a vertex at each step so that the remaining vertices are precisely its earlier vertices in the eventual order.

## A-type optimum

For deletion from a part of size $x>0$, the earlier-neighbor degree is $N-x$, where $N$ is the total number of remaining vertices before deletion. The A cost is one exactly when this degree is positive and even. Define the potential $F(s)$ to be zero for $r(s)\le1$, one for $r(s)\ge2$ and $p(s)=0$, and $\lfloor(p(s)-1)/2\rfloor$ otherwise.

In a non-edgeless state the degree $N-x$ is positive. If the deleted part is odd, the new number of odd parts is $p-1$ and the degree is odd precisely when $p$ is even. If the deleted part is even, the new count is $p+1$ and the degree is odd precisely when $p$ is odd. Checking these alternatives in the displayed potential shows it cannot decrease by more than the cost of deletion. If deletion leaves at most one nonempty part, the only other part is emptied by deleting its single vertex; its degree is the size of the remaining part. This directly gives the same inequality. From a state with at most one part, every cost is zero. By telescoping, every reverse order costs at least $F(s)$.

For equality, when there are at least two nonempty parts choose an odd part if $p\ge2$, and otherwise a positive even part. Such a choice is possible: if $p\le1$ and there are at least two positive parts, one must be even. The four parity possibilities above give equality in the one-step potential inequality for this rule, including the transition to an edgeless state. Repeat until empty, and reverse the deletions to obtain an order. Thus the A optimum is $F(s)$.

## B-type optimum

For Type B, the sink exception at the start of reverse deletion makes every deletion in its first constant-label block free. Once two different labels have been deleted, every remaining vertex has a neighbor among the already deleted vertices (the forward later neighbors). The first change of label likewise has a later neighbor. Thus after the first block the B costs are exactly A costs. If the first block removes $t\ge1$ vertices from one part, the remaining state $s'$ has a number of odd parts differing from $p(s)$ by at most one.

For $p\ge4$, at least three odd parts remain, so the A lower bound gives

$$
F(s')\ge \left\lfloor(p-2)/2\right\rfloor.
$$

This is also a lower bound for B; for $p\le3$ the proposed lower bound is simply zero.

For $p\ge4$, delete one vertex of any odd part first. It is a legal B deletion (no later neighbors). The rest has $p-1\ge3$ odd parts, and the A-optimal order of the rest has cost $\lfloor(p-2)/2\rfloor$; B never has larger cost than A. If $p=3$, remove one vertex from an odd part first, leaving two odd parts and zero A cost. If $p=0$ and the graph has at least two nonempty parts, remove one vertex of an even part first, leaving one odd part and zero A cost. For $p=1,2$, A already has zero cost. The edgeless cases are trivial. These constructions attain the B lower bound.

These arguments give the stated minimum and existence conditions. The gap is immediate subtraction of the two formulas. In the graph formulation, mapping an actual vertex permutation to its part-label word preserves the exact costs, and any word with the correct label multiplicities lifts to an actual permutation by selecting an unused vertex of each successive specified part.

**Scope:** finite complete multipartite graphs, no unrestricted-graph conclusion.
