
import AlwaysCap38Ord

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def AlwaysRanked.clipped {G : SimpleGraph V} (r : AlwaysRanked G) (v : V) : ℕ :=
  min 9 (r.nominal v)

theorem AlwaysRanked.clippedSum38 {G : SimpleGraph V} (r : AlwaysRanked G)
    (ht : (countSet G).card = 37) (hh : (highVertices G).card = 35) :
    (∑ v ∈ highVertices G, nominalNumerator 35 (r.clipped v) 22) = clipped38Base r.mask := by
  classical
  rw [← Finset.sum_coe_sort]
  let ep : (highVertices G : Set V) ≃ Fin 35 := r.e.symm.trans (finCongr hh)
  unfold clipped38Base
  apply Fintype.sum_equiv ep
  intro v
  have hEp : (ep v).val = (r.e.symm v).val := rfl
  simp only [AlwaysRanked.clipped,r.nominal_eq v.val v.prop,clippedAlwaysDegree,← ht,hEp]

/-- With no forced cap, use the clipped uniform d≤9 nominal profile.
A low pair or just two neighbors of one low singleton suffice. -/
theorem canonical_omission38_exception (G : SimpleGraph V) (hc : G.Connected)
    (hshape : CanonicalShape G) (hn : Fintype.card V = 38)
    (r : AlwaysRanked G)
    (he : alwaysSpecial38 (countSet G).card (highVertices G).card r.mask) :
    ∃ T : Finset V, CanOmit G T ∧ 19 ≤ T.card := by
  classical
  obtain ⟨ht,hh,he⟩ := he
  let P := highVertices G
  let N := cutNbrs G
  have hp : P.card = 35 := hh
  obtain ⟨A,B,hAB,hABD,hcard,hind,h1,h2⟩ := exists_forty_low_plan G hc (by omega) hshape
  let L := A∪B
  have hLow : ∀ v ∈ L, 2 ≤ (N v).card := fun _ hv => (mem_lowTwo.mp (hABD hv)).ge
  have hPL : Disjoint P L := Finset.disjoint_left.mpr (by
    intro v hv hl
    have hP := mem_highVertices.mp hv
    rw [mem_lowTwo.mp (hABD hl)] at hP
    omega)
  have hLCover : 2 ≤ A.card+2*B.card := by
    have h := high_low_cover_of_canonical G hshape
    rw [hn,hh,hcard] at h
    exact h
  have hG (v : V) (hv : v ∈ P) : 3 ≤ r.clipped v ∧ r.clipped v ≤ 9 := by
    have hd : 3 ≤ r.nominal v := by
      rw [r.nominal_eq v hv]
      exact (alwaysDegree_bounds _ _ _ (by omega)).1
    exact ⟨le_min (by decide) hd,min_le_left _ _⟩
  have hD (v : V) (hv : v ∈ P) : r.clipped v ≤ (N v).card := by
    have hnom : r.nominal v ≤ (N v).card := by
      rw [r.nominal_eq v hv]
      simpa only [Equiv.apply_symm_apply] using r.degree (r.e.symm ⟨v,hv⟩)
    exact (min_le_right _ _).trans hnom
  have hE : ∑ v ∈ P, nominalNumerator 35 (r.clipped v) 22 = clipped38Base r.mask :=
    r.clippedSum38 ht hh
  have hMask : (alwaysIndices 37 r.mask).card = 0 := by rwa [← ht]
  have hCert := clipped38Cert r.mask hMask
  let gain := capMinGain 35 22
  have hGain (v : V) (hv : v ∈ P) : gain ≤
      oneFixedNumerator P.card (r.clipped v) 22 - nominalNumerator P.card (r.clipped v) 22 := by
    rw [hp]
    exact capMinGain_le 35 22 _ (hG v hv).1 (hG v hv).2
  have hMark (S : Finset V) (hSP : S ⊆ P) (hS : ∀ v ∈ S, ∃ a ∈ N v, a ∉ P)
      (hScore : (35 : ℕ).choose 22*18 <
        clipped38Base r.mask + (A.card*(33 : ℕ).choose 22+B.card*(34 : ℕ).choose 22) + S.card*gain) :
      ∃ T : Finset V, CanOmit G T ∧ 19 ≤ T.card := by
    have hNum : P.card.choose 22*18 <
      (∑ v ∈ P, nominalNumerator P.card (r.clipped v) 22) +
      (∑ v ∈ (∅ : Finset V), alwaysCenterNumerator P.card (N v).card 22) +
      (A.card*(P.card-2).choose 22+B.card*(P.card-1).choose 22)+S.card*gain := by
      rw [hp,hE,sum_empty,Nat.add_zero]
      exact hScore
    obtain ⟨K,_,hK⟩ := always_exists_of_score P ∅ A B S N r.clipped 22 18 gain
      (Finset.disjoint_empty_right _) hPL (Finset.disjoint_empty_left _) hAB hSP
      (fun _ _ h => G.irrefl (mem_cutNbrs.mp h)) hD
      (fun v hv => (show 1≤3 by decide).trans (hG v hv).1)
      (fun v hv => (hG v hv).2.trans (by rw [hp]; decide)) hGain hS
      (by simp) (by simp) (fun v hv => ⟨Finset.disjoint_empty_right _,hLow v hv⟩)
      h1 h2 hNum
    refine ⟨alwaysOmit N L ∅ K,?_,hK⟩
    intro v hv
    obtain ⟨a,b,ha,hb,hab,haO,hbO⟩ := withCapOmissions_sound N L ∅ (K∪∅)
      (fun _ _ h => mem_cutNbrs.mpr (mem_cutNbrs.mp h).symm) hind v hv
    exact ⟨a,b,haO,hbO,hab,mem_cutNbrs.mp ha,mem_cutNbrs.mp hb⟩
  by_cases hB : B.Nonempty
  · have hBc : 1 ≤ B.card := card_pos.mpr hB
    have hQ : (34 : ℕ).choose 22 ≤ A.card*(33 : ℕ).choose 22+B.card*(34 : ℕ).choose 22 := by
      have hw := Nat.mul_le_mul_right ((34 : ℕ).choose 22) hBc
      rw [Nat.one_mul] at hw
      exact hw.trans (Nat.le_add_left _ _)
    have hPos : (35 : ℕ).choose 22*18 <
        clipped38Base r.mask + (A.card*(33 : ℕ).choose 22+B.card*(34 : ℕ).choose 22) :=
      hCert.1.trans_le (Nat.add_le_add_left hQ _)
    exact hMark ∅ (empty_subset _) (by simp) (hPos.trans_le (Nat.le_add_right _ _))
  · have hb : B = ∅ := not_nonempty_iff_eq_empty.mp hB
    have hA2 : 2 ≤ A.card := by rw [hb,card_empty] at hLCover; omega
    have hAD : A = lowTwo G := by
      rw [hb,union_empty] at hABD
      apply eq_of_subset_of_card_le hABD
      rw [hcard,hb,card_empty,Nat.mul_zero,Nat.add_zero]
    have hI : ∀ a ∈ A, ∀ b ∈ A, a ∉ N b := by simpa only [hb,union_empty] using hind
    obtain ⟨a,ha⟩ := card_pos.mp ((show 0 < 2 by decide).trans_le hA2)
    let S := N a
    have hSP : S ⊆ P := (only_low_singletons G hshape A hAD hI a ha).1
    have haP : a ∉ P := fun h => (Finset.disjoint_left.mp hPL) h (mem_union_left _ ha)
    have hS : ∀ v ∈ S, ∃ x ∈ N v, x ∉ P :=
      fun v hv => ⟨a,mem_cutNbrs.mpr (mem_cutNbrs.mp hv).symm,haP⟩
    have hSc : S.card = 2 := mem_lowTwo.mp (hAD ▸ ha)
    have hQ : 2*(33 : ℕ).choose 22 ≤ A.card*(33 : ℕ).choose 22+B.card*(34 : ℕ).choose 22 :=
      (Nat.mul_le_mul_right _ hA2).trans (Nat.le_add_right _ _)
    have hsc : (35 : ℕ).choose 22*18 <
        clipped38Base r.mask + (A.card*(33 : ℕ).choose 22+B.card*(34 : ℕ).choose 22)+S.card*gain := by
      rw [hSc]
      exact hCert.2.trans_le (Nat.add_le_add_right (Nat.add_le_add_left hQ _) _)
    exact hMark S hSP hS hsc

#print axioms canonical_omission38_exception
end Wowii384b.Kernel
