# Broader signed masks and the conditional isomorphism quotient

5 new modules / 28 strict independently replayed endpoints; 213 inherited modules / 1145 inherited endpoints from pinned adjacent packages.

Let n=4k+1. All reported exact arithmetic and graph endpoints below are listed in modules.txt.

**Conditional graph-isomorphism quotient.** CompositeMixedNonisomorphic.mixed_nonisomorphic_count proves at least ceil(M/φ(n)) pairwise nonisomorphic Class-1 members from the R102 family of M literal sets, conditional on HRMultiplierProperty(n,k). This explicit theorem hypothesis says any two isomorphic admissible graphs have connection sets related by a folded unit multiplier and, possibly, complementation. The proof counts at most φ(n) possible candidates using ±u redundancy. No graph classification axiom is introduced; the property itself is not yet proved in Lean. No unconditional nonisomorphic count is claimed.

**Arbitrary allowed-rank inventory.** A finite admissible-rank set U no longer needs to be an uppermost contiguous interval. Each available rank in a good block contributes a free bit; a bad block contributes a common bit precisely when both ranks are available. CompositeWideRankMasks gives exact 2^(#good ranks + #fully available bad blocks) masks and their local two-layer gcd compatibility.

CompositeWideMaskBounds supplies explicit lower bounds when all but a finite exception set of a longer top rank interval are admissible.

Finite standalone regression supplements the Lean proof but is not itself a general proof: 16,608 tested dependent even masks obeyed the exact fixed-slot rule; 30 actual graph examples, 2,478 perfect factors, 717,390 exact edges, 1,224 two-length blocks including 29 both-nonunit. Some further dependent-count endpoints may be reserved for a later verified update.

Scope: literal connection sets unless the explicit isomorphism hypothesis is supplied. The classical BFM theorem and earlier Horák–Rosa classification are credited, not claimed as new. This does not settle arbitrary connection sets or all EPGs. Machine checking is not human peer review.

Replay with pinned adjacent packages and Mathlib; set LEAN_BIN/MATHLIB_PACKAGES then run ./replay.sh.
