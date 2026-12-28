# A keyed triple block for a unit and two gcd-three directions

This paper-level construction concerns a cyclic group of odd order n divisible by 3, with n>16. Let a be a unit; let the two remaining directions b,c satisfy gcd(n,b)=gcd(n,c)=3, with distinct unoriented direction orbits. One may prescribe any edge of each orbit, not necessarily vertex-disjoint. Then the corresponding 6-regular circulant admits an exact partition into three Hamilton cycles, one containing each prescribed edge.

## Normalization and the four switches

Multiplication by a^{-1} is a graph isomorphism sending the first direction to 1. Choose the signs and order of the other two directions so that their folded representatives are B>C>0, with both multiples of 3 and 2B<n. Thus B-C>=3 and 2B+3<=n. The pure unit-edge factor initially has one cycle. Each B- or C-edge factor initially has three disjoint cycles exactly on residues 0,1,2 modulo 3, because its gcd with n is exactly 3.

For a direction D and origin x, a rectangle switch exchanges two unit edges {x,x+1}, {x+D,x+D+1} with the two direction-D edges {x,x+D}, {x+1,x+D+1}. The D edges are removed from D's factor and inserted into the unit factor; the opposite transfer is made for the two unit edges. Each switch exchanges whole distinct edges and preserves every vertex degree in both factors.

Perform these switches in order:
- D=B, x=0;
- D=B, x=B+1;
- D=C, x=1;
- D=C, x=B+2.

All eight removed unit-edge starts are distinct and satisfy the strict order
0 < 1 < 1+C < B < B+1 < B+2 < B+2+C < 2B+1.
Moreover 2B+2<n. Hence no wrap occurs in these endpoints. The B direction's four removed origins are 0,1,B+1,B+2. The C direction's four removed origins are 1,2,B+2,B+3. In each factor these four origins are distinct; no two different origins of a fixed nonzero direction of odd order yield the same undirected edge (the alternative equality would force twice the direction to vanish).

## Why all three factors are Hamilton cycles

For each B or C switch, the direction edges are from different residue cycles. In the first B switch the residues are 0 and 1, and in the second B switch they are 1 and 2. The edge of residue 1 used in the second switch differs from that removed in the first. Consequently the second switch connects the already merged 0/1 cycle to residue 2. To see the merge, deleting one edge from each of two disjoint cycles creates two spanning paths; the two exchanged unit edges pair their two pairs of endpoints, joining them into one cycle. The C switches are identical with the residue pairs 1/2 and 2/0. This proves that each direction factor becomes Hamiltonian.

The unit factor remains Hamiltonian after each switch. In a cyclic ordering, removing two oriented edges (i,i+1) and (j,j+1), oriented in the same direction along the cycle, exposes two disjoint paths. Adding the two edges (i,j) and (i+1,j+1) joins the two paths into one cycle; equivalently it reverses exactly the intervening vertex segment i+1,...,j while leaving all other segments unchanged. The first two switches reverse the disjoint vertex intervals [1,B] and [B+2,2B+1]. The next two switches each use edges strictly inside one of these intervals, so their two oriented unit edges are both reversed relative to the initial ordering; they still have the same orientation along the current unit cycle. The inner reversals are disjoint from one another and do not alter the edges of the other interval. Thus the unit cycle remains Hamiltonian after all four switches. (The outer two intervals are disjoint, and the inner edges lie strictly inside because C+3<=B.) This is the reason the general statement is not merely a consequence of an arbitrary Hamilton decomposition plus translation.

The switches are swaps between the three factors, so their disjoint union remains exactly the initial edge set throughout. The final three factors are edge-disjoint Hamilton cycles.

## Prescribed edges

The initial direction factors lose at most 8,4,4 edges respectively. Under any simultaneous translation of the decomposition, each fixed prescribed edge excludes at most as many translations as the number of lost original-direction edges: uniqueness of the orbit start at odd order gives an injective correspondence. In total at most 16 translations are forbidden, and n>16. Choose a remaining translation. None of the three marked edges has been moved out of its original direction factor, so all three marked edges are on distinct Hamilton cycles. Undo the unit multiplication, signs, and ordering to obtain the desired decomposition.

This theorem supplies triple blocks for actual keyed EPG layers, when the rest of the layer is partitioned into the previously verified unit singletons or gcd-compatible pairs. It can repair a cap-three overload provided one can partition all necessary overloaded directions of gcd exactly 3 into these triple blocks. It does not solve arbitrary six-regular circulant key alignment or arbitrary EPGs. The n=15 case is not covered by the cardinality avoidance bound (and n=15 does not have EPG order 4k+1).
