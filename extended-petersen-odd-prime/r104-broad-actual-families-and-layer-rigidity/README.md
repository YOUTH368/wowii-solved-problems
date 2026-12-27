# Broader actual signed families and dependent even slot pairing

15 new modules / 107 strict independently replayed endpoints; 218 inherited modules / 1173 inherited endpoints from pinned adjacent packages.

Let n=4k+1. All reported exact arithmetic and graph endpoints below are listed in modules.txt.

**Actual graph transfer.** CompositeArbitrarySlotPairing and CompositeBroadSignedFamily prove unconditional Class-1 graph conclusions for the exact broader odd admissibility and independent upper-even admissibility, subject to the fixed two-layer local gcd condition. For dependent even swaps, the proof pairs actual adjacent key slots, not nominal ranks, and allows any admitted dependent key whose paired actual directions are jointly coprime with n. No external BFM premise remains.

CompositeWideRankGraph combines R103 arbitrary allowed-rank inventory and actual graph transfer. Odd k≥3: exact family size 2^(#good allowed ranks + #fully allowed bad blocks), with explicit lower exponent 2⌊(k−1)/3⌋−badQuota(k,⌊(k−1)/3⌋)−4; even independent upper family has analogous count and lower exponent 2⌊h/3⌋−badQuota(2h,⌊h/3⌋). No prime/support restriction.

CompositeDependentMaskFamilies shows odd-length membership recovers every swap bit, so any admissible paired-slot mask inventory maps injectively to the same number of literal Class-1 graph connection sets.

**Exact even slot criterion.** CompositeEvenSlotCriterion proves that for k=2h, h≥2, the fixed adjacent-slot pairing is jointly coprime in both layers if and only if every nonclosing bad block j≡0 (mod 3) has equal switch bits whenever 3 divides 8h+1. This does not assert necessity of the condition for graph edge-colorability itself.

**Full dependent family beyond primes.** For every h≥2 and 3∤(8h+1), CompositeDependentCompositeCount constructs 2^(h−d)3^d literal connection sets, each actual graph optimal chromatic index 4h+1, where d=⌊h/3⌋−⌊(2h+2)/9⌋. Previously prime-only dependent choices now work without a prime condition.

CompositeFreeSlotActualFamily gives the independent free-slot family for every h≥2, with exact size 2^(h−c), where c counts bad paired slots meeting the explicit free interval. For 3|8h+1, c=⌊2q/3⌋+1−⌊(q+4)/6⌋, q=⌊h/3⌋. Its uniform lower bound is 2^(⌊5h/6⌋−1).

**Structural isomorphism reduction.** CompositePrismCut.unique_layer_cut proves uniqueness of the nontrivial matching cut in a regular complementary prism with horizontal degree at least four and order at least five. CompositeEPGLayerPreservation.iso_layer_orientation proves every admissible EPG isomorphism preserves the two layers or swaps them (k≥2). The induced layer circulant graphs are isomorphic. hr_from_circulant reduces the R103 HRMultiplierProperty to the explicit CirculantMultiplierProperty; the general circulant multiplier theorem itself is not proved here. Hence layer preservation is unconditional, while the nonisomorphic counting bound still has this narrower stated premise.

Replay provenance: the package contains 15 new modules / 107 new checkpoints plus one historical module ExtendedPetersenDegree / 6 old checkpoints, restored from the previously downloaded R86 base source to make this new structural proof source-replayable. Historical source and its independent R86 copy agree exactly; fresh strict source replay in two isolated relative-path locations has identical object/log. The historical six are not counted as new research.

Prior R103 finite standalone regression supplements the Lean proof but is not itself a general proof: 16,608 tested dependent even masks obeyed the exact fixed-slot rule; 30 actual graph examples, 2,478 perfect factors, 717,390 exact edges, 1,224 two-length blocks including 29 both-nonunit. 

Scope: literal connection sets unless the explicit isomorphism hypothesis is supplied. The classical BFM theorem and earlier Horák–Rosa classification are credited, not claimed as new. This does not settle arbitrary connection sets or all EPGs. Machine checking is not human peer review.

Replay with pinned adjacent packages and Mathlib; set LEAN_BIN/MATHLIB_PACKAGES then run ./replay.sh.
