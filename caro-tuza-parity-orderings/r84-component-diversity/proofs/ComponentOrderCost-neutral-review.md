# Independent source-first review: ComponentOrderCost

Verdict PASS for the exact ten checked propositions. No global optimum or whole-graph reconstruction assertion.

Separate clean directory, Lean 4.33.1, inherited LEAN_PATH and LEAN_SRC_PATH unset, strict:
```
lean -j1 -DElab.async=false -DwarningAsError=true -o ComponentOrderCost.olean ComponentOrderCost.lean
```
Source SHA-256 317d3a218ccbcf151b28a7ce3f5a82a2457f5853ebdb262df1ccaef22c7c76f6.
Object SHA-256 718c32007e5a43e68037dce7ab01f1f18b2eaa26094166f2a8e67511057a13b8.
Source, object and log exact match author files; ten displayed axiom results use only propext, Classical.choice, Quot.sound. No forbidden declarations/tactics found.

## Mathematical interpretation

Original [Workshop section 7](https://arxiv.org/html/2411.10046v1#S7) explicitly defines the accepted earlier-neighbor counts as zero or odd for A; B also accepts even earlier counts if no later neighbors. Thus `defect typeB earlier later` is exactly the indicator of an invalid vertex: positive even earlier count, with the later count additionally positive for B. The earlier/later counts in this source refer to occurrence lists; for a true simple graph ordering the lists must represent distinct vertices and omit the current one as appropriate. Component labels and vertex labels specify the tagged vertex set. Adjacency B/C need to be symmetric and loopless on the supplied vertices when specialized to a simple graph. The statements themselves hold for arbitrary B/A/C because the only necessary restriction is absence of edges between distinct outside components.

Any earlier or later neighbor of an outside vertex lies among its own component or the cover; the filter preserves neighbor counts exactly by direct induction on lists, not an approximation. The preservation does not require twin vertices, cliques, bounded component sizes, uniform cover neighborhoods, or bounded treewidth. It does not hold for arbitrary cover vertices if other components can be adjacent, which is correctly excluded from the claim. The partial objective recursively traverses occurrences in order, counting only penalties in the selected outside component. Filtering the initial prefix and the remaining list keeps every selected outside vertex, keeps relative order of cover vertices and the selected component, skips removed vertices, and changes no selected vertex's earlier/later counts. Induction on the remaining list proves equality of sums. Hence full orders with equal projected local suborders have equal contribution from that particular component. Component costs may be minimized independently only after accounting for common cover ordering and the dependence of cover penalties on all components.

The first five endpoints are outside_neighbour_visible, outside_count_preserved, outside_cost_preserved, selectedCost_filter, same_component_view_same_cost. The first three establish the local restriction; the last two lift exact penalty equality to arbitrary lists and partial sums. No defects found. A useful next bridge is reconstructing a joint order from arbitrary local suborders with the same cover projection and summing component partial costs together with separately tracked cover costs. This module does not prove reconstruction, general graph-to-model bijection, optimization, time complexity, or an entire Type A/B existence solution.

## Final five added checkpoints

The extra checked propositions are sum_mask_point (pointwise cost sum equals active-mask multiplicity times cost), exact_partition_cost (a family of masks with exactly one active mask on each remaining occurrence partitions the cost), component_masks_count (a selected outside component represented among duplicate-free ids has exactly one active mask), cover_masks_count (cover occurrences activate exactly the cover mask), and exact_component_decomposition (total cost on the whole word equals cover cost on that word plus the sum of selected-component costs evaluated on the filtered local subwords). This last theorem assumes ids.Nodup and requires every outside component identifier encountered in xs appears in ids. It does not require ids to exclude unused components, which correctly contribute zero. Its proof uses the generalized partition result and then selectedCost_filter, so no unrelated component costs are lost. Neither vertex labels nor the order list itself are required duplicate-free for the list identity; genuine graph orders will have no repetitions. Crucially the cover cost is still evaluated on the full word, not on an isolated cover projection.

This is an exact objective decomposition for arbitrary internally structured outside components, under the mask coverage hypothesis, not an exact global optimality result. The earlier caveats about simple-graph specialization and full-order realization remain. The five new checks supplement the preceding five, and this reviewed final source supersedes the earlier v1 replay artifact.
