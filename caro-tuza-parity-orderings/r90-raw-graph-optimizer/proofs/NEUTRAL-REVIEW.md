# R90 neutral replay and independent source audit

Fresh separately compiled copies of all eight author modules; Lean 4.33.1,
one job, synchronous elaboration, warning-as-error. Every copied source,
the printed endpoint log, and the compiled .olean is byte-identical to
the corresponding r90-parity-neutral artifact. 32 actual endpoint checks,
standard axioms only. The additional tiny layout evaluation matches exactly.
The existing modules are pinned prior-round inputs, not counted.

- ComponentPartition: recovered connected components are actual induced
  survivor components; reachability equivalence implies list equality;
  distinct components have no crossing edges. Flatten covers the raw list
  and is Nodup given raw Nodup and symmetric adjacency.
- TaggedLayout/TagBijection: valid raw index tags exactly decode to raw
  vertices. Component and cover tags are disjoint, and valid decoding is
  injective when raw layout has Nodup. The tagged adjacency is exactly
  original symmetric adjacency on all valid tags; no supplied decomposition.
- RawLayout/RawObjectiveBridge: deleting S and concatenating recovered
  components yields a permutation of the original input under the stated
  Nodup/subset assumptions. Translation preserves both counts of before
  and after neighbors, hence the actual entire Type A/B defect cost.
  Optimal tagged order implies optimal original-vertex order against every
  raw permutation. No hidden restriction of the comparison class.
- RawOptimizerBridge: recognized S is supplied by the already verified
  bounded search. Its family validity premise is explicit; exact success
  and exact failure follow from the global reference DP.
- RawActualOptimizer: the actual typed family constructed from finite
  twin classes discharges that premise for every component; no supplied
  encoding or type graph remains. Empty input is handled separately.
  For a symmetric adjacency function and Nodup list, every returned order
  is a raw permutation and minimizes the actual Type A/B objective.
  Failure iff no size-k-or-less deletion produces components with ≤t
  pairwise non-twin representatives. Empty and failure paths checked.
  This is the complete *reference* implementation using exhaustive
  count assignments. It is not a Lean-verified FPT solver or runtime bound;
  polynomial fixed-dimension ILP substitution remains paper-level.

- RawOptimizerParameter: recognized_family_bound transports the successful bounded-deletion result into the actual computed typed-family label bound, via the proven actual family bound.
