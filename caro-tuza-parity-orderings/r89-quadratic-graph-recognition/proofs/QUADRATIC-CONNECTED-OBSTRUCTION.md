# R89 quadratic connected obstruction for component neighborhood diversity

This round strengthens and formalizes the decomposition-recognition step of the R84 Caro–Tuza parity-order theorem. The existing scattered graph-deletion framework (Jacob et al., JCSS 138 (2023), 103460, DOI: 10.1016/j.jcss.2023.05.005) and ordinary twin/neighborhood diversity theory remain attributed. No novelty claim is made for generic bounded-obstruction branching. The specific sharpened certificate bound here replaces the earlier cubic anchor enumeration by a linear distinguishing anchor set plus bounded-distance connection.

## Main theorem

For a finite list V of vertices and symmetric adjacency A, assume its induced graph is connected in the actual finite-path sense, t≥1, and V contains t+1 distinct representatives pairwise non-twin in V. Then there exist W,R' with:

- W⊆V and the induced graph on W is connected;
- R'⊆W is duplicate-free, with more than t vertices pairwise non-twin already within W;
- |W| as a list is at most max(t+3, 1+2t(t+1)).

The Lean endpoint is NeighborhoodObstruction.quadratic_connected_obstruction in ConnectedObstruction.lean. This is an actual bounded connected induced obstruction, not an assumed bounded-diameter or small-witness hypothesis. Counting a possibly duplicate-containing connection list bounds the number of distinct vertices as well, so no graph-size interpretation is weakened. The representatives themselves are distinct. In particular, deleting vertices outside W cannot fix the >t-type obstruction, because W remains connected and its non-twin witnesses remain in the surviving component.

## Proof structure

1. **TwinRelation.lean (5 checkpoints).** IsTwin on an induced vertex list means adjacency agrees on all vertices other than the compared pair. Reflexivity, symmetry, transitivity for members of an undirected graph, existence of a distinguishing witness from failure of twinhood, and preservation of non-twinhood when the containing vertex set grows.
2. **ConnectedPaths.lean (12 checkpoints).** Actual finite VPath over induced membership; reversal, concatenation, restriction and split at a destination/prefix, yielding standard path-defined connectedness. Any finite reachable pair admits a shortest path (existence proved by induction on a known path length). A shortest path cannot repeat a vertex or have a chord to a nonconsecutive vertex: otherwise split the tail and replace by a shorter path. The shortest path therefore induces a genuine chordless path.
3. **InducedPathTypes.lean (4 checkpoints).** Every induced path with at least four vertices has all vertices pairwise non-twin, proved by internal one-vertex distinguishing witnesses. The proof explicitly handles the four-vertex base case and extends longer paths. A shortest path prefix is still shortest by appending the original suffix; hence a sufficiently long shortest path yields a connected induced obstruction of exactly t+3 vertices (all distinct types).
4. **ConnectedObstruction.lean (5 checkpoints).** If there is a shortest path of length at least t+2 edges, take its t+3-vertex prefix. Otherwise all pairs in the connected graph admit paths with at most t+1 edges. Independently, LinearTwinAnchors.lean proves that the t+1 representatives can be kept distinguished by at most 2t+1 anchors: upon adding each representative, at most one already-distinguished older class can remain a twin, so one extra distinguishing witness suffices. Connect each non-root anchor to a root by a short path of at most t+1 edges. The union list is connected and contains the anchors with length at most 1+2t(t+1). Non-twinhood persists within this larger induced vertex set.

Total 26 new strict printed axiom endpoints across these four files, Lean 4.33.1, warnings-as-errors, single worker, standard axioms only. The parent LinearTwinAnchors.lean is a separate newly proved dependency, not included in the count of 26 here. Independent replay is separate. No sorry/admit/unsafe/native_decide.

## Algorithmic and testing scope

This is the actual graph-specific mathematical obstruction existence and quadratic size proof; it does not separately implement or certify efficient shortest-path search or component recognition. Together with separately certified representatives/components and the bounded branching hit property, it supplies the small-obstruction theorem needed by the parameterized recognition argument. No executable FPT running-time theorem is claimed.

quadratic_obstruction_test.py independently constructs the witness by direct adjacency and BFS, tests the linear anchors and induced shortest-path cases, and checks the deletion-hit consequence. It passed 8,164 connected obstruction cases (946 via long shortest path, 7,218 via bounded anchors) on 1,699 graphs (all labeled simple graphs up to 5 vertices, and 600 randomized graphs up to 20 vertices), plus 21,439 deletion-hit cases. Tests verify the bound and actual connectivity/non-twin separation. They corroborate the formal proof rather than replace it.
