import Order39Tight

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 14000 in
theorem order40_39_profile_omission (G : SimpleGraph V) (hc : G.Connected)
    (hshape : CanonicalShape G) (hn : Fintype.card V = 40) (ht : (countSet G).card = 39)
    (extra : Bool) (hP : (highVertices G).card = fortyHigh extra) :
    ∃ T : Finset V, CanOmit G T ∧ 20 ≤ T.card := by
  classical
  let P := highVertices G
  let N := cutNbrs G
  let h := fortyHigh extra
  obtain ⟨e,m,c,hCH,hAct,hCenter,hindC⟩ := exists_forty_ranked_cap_family G hn ht extra hP
  obtain ⟨A,B,hAB,hABD,hcard,hind,hA,hB⟩ := exists_forty_low_plan G hc (by omega) hshape
  have hAP : Disjoint P (A∪B) := Finset.disjoint_left.mpr (by
    intro v hv hl
    have h3 := mem_highVertices.mp hv
    rw [mem_lowTwo.mp (hABD hl)] at h3
    omega)
  have hLow : ∀ v ∈ A∪B, 2 ≤ (N v).card := fun _ hv => (mem_lowTwo.mp (hABD hv)).ge
  have hCover := high_low_cover_of_canonical G hshape
  rw [hn,hP,hcard] at hCover
  let k := fortyK extra m
  let C := (caps39Alive m).map c
  let S := C.biUnion N
  have hS := forty_cap_support G c m hCenter hindC
  change S ⊆ P\C ∧ caps39High m ≤ S.card ∧
    (∀ v ∈ S, v ∉ C ∧ ∃ a ∈ N v, capPromise N P C v a) at hS
  obtain ⟨_,hRich | ⟨hB0,hAc⟩⟩ :=
    forty_low_budget extra m A.card B.card (by omega)
  · have hscore := (fortyScores extra m).2
    have he : h.choose k*19 < fortyBase h k m +
        (A.card*(h-2).choose k+B.card*(h-1).choose k)+fortyGain h k S.card :=
      forty_extend_score h k m _ _ _ _ hRich hS.2.1 hscore
    exact forty_sponsor_omission G extra m P A B C S e hP
      (hS.1.trans sdiff_subset) hAB hAP hind hLow hA hB hAct hS.2.2 he
  · have hBe : B = ∅ := card_eq_zero.mp hB0
    rw [hBe,union_empty] at hABD hind hAP hLow
    have hAD : A = lowTwo G := by
      apply eq_of_subset_of_card_le hABD
      rw [hcard,hB0]
      omega
    have hOnly := only_low_singletons G hshape A hAD hind
    exact forty_finish_tight G extra m e c A hP hAc hAP.symm hind
      (fun _ v => mem_lowTwo.mp (hABD v)) hOnly hAct hCH hCenter hindC

theorem canonical_omission_order40 (G : SimpleGraph V) (hc : G.Connected)
    (hshape : CanonicalShape G) (hn : Fintype.card V = 40) (hOdd : Odd (countSet G).card) :
    ∃ T : Finset V, CanOmit G T ∧ ((countSet G).card+1)/2 ≤ T.card := by
  classical
  let t := (countSet G).card
  let p := (highVertices G).card
  have htU : t ≤ 40 := by
    rw [←hn]
    exact card_image_le.trans (le_of_eq card_univ)
  have htOdd : t%2 = 1 := by
    obtain ⟨a,ha⟩ := hOdd
    change t=2*a+1 at ha
    omega
  by_cases hs : t < 39
  · exact canonical_omission_order40_small_diversity G hc hshape hn hs hOdd
  have ht : (countSet G).card = 39 := by change t = 39; omega
  by_cases hp : t ≤ p
  · exact omission_of_high_enough G hp
  have hLow := highVertices_card_ge_countSet_sub_two G
  change t-2 ≤ p at hLow
  have hP : p = 37 ∨ p = 38 := by omega
  rw [ht]
  rcases hP with h | h
  · exact order40_39_profile_omission G hc hshape hn ht false h
  · exact order40_39_profile_omission G hc hshape hn ht true h

#print axioms order40_39_profile_omission
#print axioms canonical_omission_order40
end Wowii384b.Kernel
