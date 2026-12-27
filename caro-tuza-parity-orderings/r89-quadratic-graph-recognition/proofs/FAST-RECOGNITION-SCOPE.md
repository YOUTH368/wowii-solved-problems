# R89 actual connected-obstruction recognition and neutral review

## Independently replayed source audit
Root LinearTwinAnchors (7), ExecutableTwinAnchors (4), TwinRepresentatives (5),
TwinHomogeneity (5); parity author TwinRelation (5), ConnectedPaths (12),
InducedPathTypes (4), ConnectedObstruction (5): exact independent Lean 4.33.1
strict source/object/log correspondence in root-replay and author-replay.
All endpoints use only standard axioms.

The linear anchors argument is sound: starting with all representatives,
one previously added twin class can fail separation from each new
representative. Transitivity within the induced set is justified by symmetric
adjacency and membership of the compared vertices, including the middle
vertex exception. A new witness preserves previous separations. The 2t+1
anchor list bound implies the improved quadratic connected obstruction
bound max(t+3,1+2t(t+1)). In the long-geodesic branch, the actual induced
shortest path prefix has no twins for at least four vertices; base length
four and extension preserving pairwise distinctions are explicit. For a
short diameter the actual paths to a shared root are joined; list lengths
count possible duplicates conservatively. Distinct representatives and
their witness vertices are preserved. Symmetry is essential to the
undirected component interpretation; theorems do not need irreflexive
diagonal beyond their distinct-vertex comparisons.

Greedy executable representative lists are separated and cover every
component vertex; minimum representative cardinality follows by selecting
distinct representatives for pairwise non-twins. Executable labels agree
iff twins, with all distinct cross and internal edge indicators homogeneous.

## New actual executable recognition proofs
- CertifiedDeletionSearch (9): recursive search sound iff returned list
  deletes at most remaining budget, valid vertices all distinct, resulting
  graph acceptable; failure iff none exists, under explicit oracle validity.
- BoundedSearchTree (2): all-node count at most (k+1)b^k with uniform witness
  length b>=1. Not bit complexity theorem.
- AnchorConnectivity (4): alternate rooted reachability proof of connecting
  linear anchors using common-root paths, conditional on their short lengths.
- GraphDeletionBridge (7): exact components by reachable vertices,
  acceptable iff all components have ≤t separated representatives,
  any connected bad subgraph must intersect any acceptable deletion.
- FiniteComponentSearch (5): actual repeated reachability expansion, exact
  components by finite fuel (shortest path simple); induced_nodup duplicates
  the independently proved induced_word_nodup, not a distinct new result.
- ComponentOracle (9): concrete raw adjacency executable whole-component
  oracle and exact deletion witness/failure. Whole-component branching is
  not bounded by t.
- BoundedComponentOracle (11): exact unconditional executable bounded oracle
  via exhaustive subset enumeration, singleton t=0; oracle calls bound not
  polynomial per-call implementation.
- ExecutivePaths (5), ShortestPathExec (2), ExecutableAnchorPaths (3),
  ExecutableBoundedOracle (7): actual bounded path extraction by earlier
  reachability layers, earliest reachable index gives geodesic, executable
  long-path case or linear-anchor short path case, exact raw graph oracle
  succeeds with bounded witness or reports good, exact bounded search
  returns valid deletion or certifies impossible. It does not enumerate
  all subsets. Previous reachTo layer is let-bound rather than recomputed
  per adjacency test; iterations/list scans, length scans, pair scans are
  polynomial in vertex count under adjacency/equality oracle assumptions.
  Formal proof establishes outcome, witness size and tree node bound;
  formal bit-time complexity accounting remains unproved.

R89 author endpoints 64 including duplicate/alternative bridge checks.
Exact source/object/log SHA records in R89-AUTHOR.sha256 and
R89-FAST-AUTHOR.sha256. No GitHub writes by neutral reviewer.
Tests: 9 deterministic cases and 576 finite comparisons with all deletion
subsets, actual Lean #eval. They corroborate code, not replace theorem
verification. For arbitrary externally provided graph data symmetry is
a theorem premise. No unrestricted parity theorem is claimed.
