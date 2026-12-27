# One-unit cyclic pair: independently checked constructive derivation

**Scope:** a self-contained adaptation of the published row expansion of Bermond–Favaron–Mahéo (BFM), JCTB 46(2) (1989), 142–153, DOI 10.1016/0095-8956(89)90040-3 (original proof Lemma 1 and base cases). This is a proof-development and formalization target for a known restricted theorem, not a mathematical novelty claim for BFM itself. No additional project axiom should be introduced.

## Coordinate normalization

Let n≥5 be odd, 1≤a,b<n/2 distinct, and gcd(n,b)=1 (if a is unit, swap a,b). Put α=gcd(n,a), m=n/α. Then α,m are odd, m≥3 because a is nonzero and n odd, and gcd(a/α,m)=1. Let c ∈ {0,...,m−1} be the solution c·(a/α)≡b (mod m). Since b is a unit, c is a unit mod m. Thus αb≡ca (mod n).

Label the residues by rows i∈{0,...,α−1}, columns j∈Z/mZ, via F(i,j)=ib+ja mod n. Equality of labels implies i=i' on reduction mod α since b coprime to α; within a row, cancel α and use gcd(a/α,m)=1 to get j=j'. The domain has αm=n elements, so F is a bijection. Positive a-edges are vertical in a row: (i,j)→(i,j+1). Positive b-edges are horizontal except for the wrap: (i,j)→(i+1,j) for i<α−1, and (α−1,j)→(0,j+c). For distinct positive folded lengths these orient actual distinct unordered edges of the final simple graph. The argument also handles α=1 with both generators units.

We use temporarily a graph **edge-token** model at smaller odd row counts s≤α, with the same m,c. There are 2sm tokens (vertical/horizontal type, origin row, origin column). Tokens may have parallel endpoint pairs only at the artificial base s=1 with c=±1, but they are distinguishable. All expansions use labeled edge tokens before transporting to the final simple graph. This prevents erroneously collapsing parallel edges in an artificial reduced graph.

## Base s=1

Because c is a unit mod m, the vertical step-1 orbit and horizontal step-c orbit are both Hamilton cycles on the single row, each with m distinct edge tokens. We need a decomposition into two Hamilton cycles such that *each* cycle uses at least one horizontal wrap edge. If c=±1, both token cycles have the same unordered endpoints; exchange one pair of parallel tokens of the same endpoints between the two cycles. Each remains Hamilton, and each now uses at least one horizontal token (m≥3). If c≠±1, exchange the two vertical edges {0,1} and {−c,1−c} with the two horizontal edges {−c,0} and {1−c,1} between the two cycles. All four vertices are distinct, and the two removed vertical edges are oriented in the same positive direction within the vertical Hamilton cycle; removing them leaves two paths (one from 1 to −c and one from 1−c to 0). The inserted horizontal edges connect the two paths crosswise at both endpoints, yielding one Hamilton cycle. Similarly the two removed horizontal edges point in the same +c direction; their remaining paths are connected crosswise by the inserted vertical edges. Each new cycle contains at least one horizontal token (two and m−2 respectively), and the two token sets still partition all edges. Note m=3 forces the c=±1 parallel case; the nonparallel base has m≥5. No case relying on a simple artificial base when c=±1 is valid.

## Two-row expansion

Suppose s odd and a Hamilton token partition C_0,C_1 is given for s rows, with each color using at least one wrap horizontal edge from row s−1 to row 0. For color i∈{0,1}, let J_i⊆Z/mZ be the column origins of those wrap edges in that cycle. Then J_0,J_1 are disjoint, cover all columns and both are nonempty. Let j' be the next column of J_i in increasing cyclic order after j, using the full distance m when J_i consists of one column. For each old wrap edge (s−1,j)→(0,j+c) in C_i, replace it by the path

(s−1,j), (s,j), (s,j+1), ..., (s,j'−1), (s+1,j'−1), (s+1,j'−2), ..., (s+1,j), (0,j+c).

All columns are mod m and the clockwise interval [j,j') is nonempty. For adjacent color-i origins j,j'=j+1, this path has only the two new row vertices and three edges; for a singleton J_i, the interval is the whole column circle exactly once. The paths can be traversed forward or backward according to the orientation of the original Hamilton cycle's occurrence of the old wrap edge. Distinct intervals for the same color are disjoint and cover all m columns, hence their path interiors are disjoint and together contain every vertex in each of the two new rows exactly once. Subdivision by these paths leaves each C_i a single spanning Hamilton cycle.

The new token sets form an exact edge partition, not merely two individually spanning cycles: 
- old non-wrap edges preserve their colors;
- edges (s−1,j)→(s,j) and (s+1,j)→(0,j+c) belong to the old color of column j;
- central horizontal edges (s,ell)→(s+1,ell) belong to the old color of ell+1: this ell is the end of precisely the interval whose next same-color origin is ell+1;
- vertical edges at ell→ell+1 on either inserted row belong to the opposite of the old color of ell+1. Indeed, the edge is inside the interval of a color unless ell+1 is that color's next interval boundary, in which case it is omitted.

These cases cover every new token exactly once. Both cycles still use at least one new wrap edge because the set of wrap-origin columns remains J_i for each color. Thus the induction invariant is preserved. Repeating (α−1)/2 times reaches the original coordinate graph. Transporting through F turns the token partition into an actual unordered-edge partition of the simple two-length Cayley graph because a,b are distinct nonzero non-self-opposite folded lengths, so no duplicate token edges occur in the final graph.

## Mathematical implication for the user's EPG family

For a modulus n=4k+1, suppose each actual layer S and complement admits grouping into pairs with at least one unit and a unit singleton when k odd. For each pair, the above constructive one-unit proof replaces the external general BFM theorem. The existing odd two-orbit shift mechanism and actual key splitting then give the paper-level signed-family graph factorization, without invoking general BFM. This does **not** resolve arbitrary moduli or pair blocks with neither unit, and it does not itself provide a Lean-checked row-expansion theorem. If the formal row-expansion step remains incomplete, claim only the exact formal sublemmas and separately the paper-level result.

## Independent finite evidence

The R86 independent algorithm implements the token model with parallel base token labels and verifies each Hamilton partition at every expansion step by actual degrees/connectivity/coverage. It passed all 4,122 one-unit positive distinct-length pairs at n=25,49,65,77,85,125 and full odd composite examples n=77,k=19. See prior independent_one_unit_construction.py/log and independent_odd_composite_examples.py/log. These are regression tests, not a substitute for the general argument. R87 may extend finite tests to broader odd n and explicit edge cases.
