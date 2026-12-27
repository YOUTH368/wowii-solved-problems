# Complete dependent-key component count across composite moduli

12 new modules / 99 strict independent replay checkpoints; 234 inherited modules / 1286 inherited checkpoints from pinned packages.

Let k=2h and n=8h+1. This extension counts the complete family of switch masks admitted by the explicit dependent rainbow key and its fixed adjacent-slot pairing, including moduli divisible by three. It does not classify every possible EPG connection set or every possible key.

**Component structure.** For each dependent upper slot j, the unique lower partner is p(j)=2h−3j−3, a free slot. Partners are distinct and never lie in a bad mod-three paired block: when 3|n, h≡1 mod3 and p≡2 mod3, while bad paired slots have residues zero and one modulo six. Collapse each bad pair to one common center and attach each dependency target as a leaf. Every component has nonempty central slot group, independent leaves and disjoint support. The central bit is either off (leaves arbitrary) or on (every center allowed and every leaf on). CompositeDependentSlotLegality gives the exact equivalence with all local legal states.

**Exact actual graph family.** CompositeCompleteDependentFamily.complete_dependent_graph_count constructs a finite family whose cardinality is exactly ∏ over component roots r of (2^(number of leaves at r) + indicator that all centers at r are allowed), for every h≥2. Every member has chromatic index 4h+1. Its membership iff includes every dependent-admissible switch mask satisfying the fixed adjacent-slot gcd condition; the map to literal connection sets is injective, not just a count of encodings. No prime/support condition or external BFM premise remains.

**Closed mod-three count.** Write h=3q+1, q≥1, L=⌊(6q+4)/9⌋. Let c=⌊2q/3⌋+1−⌊(q+4)/6⌋, g=q−L−(⌊(q+5)/6⌋−⌊(L+5)/6⌋)−(⌊(q+4)/6⌋−⌊(L+4)/6⌋), u=1 iff q≡1 mod6 and L<q (else0), v=max(0,⌊(q+4)/6⌋−⌊(L+5)/6⌋). Then the exact complete family cardinality is 2^(h−c−g−u−2v)·3^(g+u)·5^v. The factors 3 and 5 arise from components with one or two dependent central slots, not from an ad hoc arithmetic improvement. R104 no-three exact family remains 2^(h−d)3^d.

Independent finite corroboration: complete mask equality versus exhaustive admissible masks for h=2..17 (330,328 valid masks), component cover and coefficient inventory for h=2..2000; 39 actual graph constructions, 3,579 perfect factors, 843,651 exact edges, 1,770 paired blocks including 97 both-nonunit; explicit activations of 7 double-dependent bad roots and 8 independent leaves of disabled roots.

Prior art and scope: the classical Bermond–Favaron–Mahéo connected abelian Cayley decomposition theorem (DOI 10.1016/0095-8956(89)90040-3) is credited; R101 is its internal odd cyclic specialization. Horák–Rosa §2.2 (DOI 10.1016/j.disc.2005.03.023) and Orel, JCTB 169 (2024), 406–429, DOI 10.1016/j.jctb.2024.07.004 already establish related layer preservation/spoke uniqueness. R104 matching-cut proof is auxiliary independent formalization, not a novelty claim. Literal counts are not nonisomorphic counts; the arbitrary EPG conjecture remains open. No human peer-review or guaranteed priority claim.

Replay with pinned adjacent packages and Mathlib; set LEAN_BIN/MATHLIB_PACKAGES then run ./replay.sh.
