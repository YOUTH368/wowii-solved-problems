<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Doubling can change the outcome in either direction in Simplicial Nim

Let the six vertices be numbered 0 through 5. The facets are the eight edges
`02, 03, 04, 05, 12, 13, 14, 23`. This is the one-dimensional simplicial
complex whose vertices and edges are specified here; in particular, triangles
in its graph are *not* three-element faces.

This is normal play: decrease one heap, or any two heaps that form one of
these edges, by any positive amount on the heaps that change. All vertices
occur in an edge, so keeping one member of a chosen edge unchanged allows every
individual pile move.

| Position | Outcome for the next player |
|---|---|
| `p=(1,1,1,1,1,1)` | winning |
| `2p=(2,2,2,2,2,2)` | losing |
| `r=(0,1,1,1,1,1)` | losing |
| `2r=(0,2,2,2,2,2)` | winning |

The move `p → r` explains why `p` is winning, once `r` is certified
losing. The move `2p → 2r` then proves that `2r` is winning. Both moves
decrease only heap 0. Lean checks `2p` and `r` by the exact losing-position
recurrence on all 729 positions with heap heights 0, 1, or 2. Moves stay in
this box and strictly decrease the total height, so the checked recurrence
determines the actual normal-play outcomes. The arithmetic and certificate
checks use the Lean kernel, with no external solver or `native_decide`.

[Ehrenborg and Steingrímsson (1996), Question 9.1](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v3i1r9)
asked both directions. [Horrocks (2010), §6, Question 29](https://doi.org/10.37236/356)
gave an earlier forward counterexample on a different complex and explicitly
left the converse unresolved in that paper. The example here refutes both
directions on one connected graph complex, with an all-positive witness for
the converse. This is an explicit result, not a priority or minimality claim.
AI assistance was used.

## Reproduce

Lean 4.33.1, Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.
Run `lake update`, `lake exe cache get`, then `sh replay.sh`.
The two public endpoints are
`SimplicialDoubling.reverse_doubling_counterexample` and
`SimplicialDoubling.forward_doubling_counterexample`.

Lean code: [MIT](LICENSE). Documentation and proof prose:
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The source SHA-256 is `6b754f6a9a71e9a5305bb654fe6ef974d9e18a9427a6360024b93bfea3d6c0d2`.

The author and a separate reviewer strictly replayed these exact bytes,
and both endpoints use only standard axioms. The reviewer independently
checked the game rules and the outcome values on all 729 positions.
