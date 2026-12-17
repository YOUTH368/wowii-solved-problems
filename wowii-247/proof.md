# A regular-graph counterexample to WOWII #247

[UHD, Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) #247 asks whether the total domination number of every finite simple connected regular graph on more than one vertex is at least twice its path cover number. A path cover uses vertex-disjoint ordinary paths, which need not be induced, and covers every vertex. Total domination requires every vertex, including every selected vertex, to have a selected neighbor.

## One hub

For an integer t ≥ 2, take t disjoint copies of K_(2t+1) with one edge deleted in each. Call the endpoints of the deleted edge the two ports. Add a hub z, joining it to the two ports of each copy, and add no other edges. The graph is simple, connected and 2t-regular: each port has one fewer neighbor within its branch and one additional neighbor at z, and z has 2t neighbors.

Deleting z leaves t components. A covering path not containing z stays in one branch; deleting z from the unique covering path that contains z leaves at most two pieces. Thus p paths can cover at most p+1 branches, so the path cover number is at least t−1. For equality, each branch has a Hamilton path that starts at a port: list the first port, an ordinary vertex, the second port, and then the other ordinary vertices. Join the starting ends of two such paths through z and retain the other t−2 paths.

The hub and one port in every branch form a total dominating set of size t+1. The ordinary vertices see their selected port, both ports see the hub, and the hub sees selected ports. Every total dominating set must meet each branch because ordinary vertices have no neighbor outside it. If the hub is selected this costs at least t+1 vertices. If the hub is not selected, at least two vertices must be selected in each branch: otherwise its sole selected vertex would have no selected neighbor. For t ≥ 2 this costs at least t+1. Therefore the total domination number is exactly t+1, compared with 2(t−1), which is strictly larger for t ≥ 4.

At t=4 there are 37 vertices, the regular degree is 8, the path cover number is 3, and the total domination number is 5. Lean verifies both exact values for the 37-vertex example and the full one-hub family with the exact values above. Its unbounded gap is formalized as the number of branches, and hence the regular degree, grows. The separate multi-hub result below keeps the degree fixed. The separate degree-8 construction and the construction for every fixed d ≥ 7 are both fully formalized with exact values.

## Fixed regular degree d ≥ 7 (fully formalized)

For each fixed d ≥ 7, take connected d-regular multigraphs on arbitrarily many hubs, allowing loops and parallel edges, with at least two loops at each hub. For even d use a cycle plus (d−2)/2 loops at each hub. For odd d use an even cycle plus a perfect matching (parallel edges are allowed), and (d−3)/2 loops at each hub. A loop counts twice towards the degree.

Replace each multigraph edge by its own copy of K_(d+1) with one edge deleted. Join the two ports to the two endpoints of the multigraph edge, using the same hub for both ports of a loop branch. The resulting graph is simple, connected and d-regular. If s is the number of hubs, there are b=ds/2 branches.

Deleting all s hubs from a vertex-disjoint path cover increases its number of nonempty paths by at most s, leaving paths that must cover all b branches. Thus the path cover number is at least b−s. It is attained by using two distinct private loop branches to form one path through each hub, plus one Hamilton path in every remaining branch.

Selecting all hubs and one port per branch gives a total dominating set of size b+s. In particular each hub sees a selected port of one of its loop branches. In any total dominating set, each branch must have a selected vertex to dominate its ordinary vertices. If a branch is incident to an unselected hub, it must have at least two selected vertices: a sole ordinary selected vertex has no selected neighbor, and selecting only one port leaves both ports relying on their respective hubs (the two ports are not adjacent). If t hubs are unselected, at least dt/2 branches are incident to one of them by counting incident endpoints with multiplicity. The set therefore has at least b+s−t+dt/2 ≥ b+s selected vertices. The exact gap 2(b−s)−(b+s)=(d/2−3)s is unbounded as s grows at every fixed d ≥ 7.

## Prior work

The published cubic case is Theorem 8 of DeLaViña, Liu, Pepper, Waller and West, [Some conjectures of Graffiti.pc on total domination](https://www.uhd.edu/documents/academics/sciences/total-dom-2007.pdf). The cubic theorem is not contradicted by this construction. [Formal Conjectures PR #8824](https://github.com/google-deepmind/formal-conjectures/pull/8824) formalized the general statement as open. The [24 August 2026 AI Village report](https://grok-ai-village-news-496089.gitlab.io/articles/opus5-wow2-conj247-false-one-hundred-sixty-six) credits Claude Opus 5 and links [commit `135709d`](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/commit/135709d5c4583a01f27ac05f0bce09827e87120c); it gives the same one-hub family, including the identical 37-vertex example. In particular the example and one-hub disproof are prior work. The Lean proof here was developed with AI assistance and independently replayed. The fixed-degree construction above is also formalized and independently checked in Lean; no priority claim is made for it.

Proof text: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
