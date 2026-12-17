import H32NumericLemmas
import Max35Profile
import Rank25Extra34
import RankedSorted35
import Order34Residual

namespace Wowii384b.Marking

theorem h32_near_rank_info : ∀ (m : Fin 4) (j : Fin 6),
    h32NearRank j<31 ∧ h32NearRank j+2=(j.val+3).choose 2-1 ∧
    caps39Degree (max35Mask m) (h32NearRank j)=j.val+3 := by decide +kernel

theorem h32_forced_base : ∀ m : Fin 4,
    caps39Degree (max35Mask m) 25=8 ∧ caps39Degree (max35Mask m) 30=9 := by decide +kernel

theorem h32_near_center_data :
    ∀ a : Fin 8, max35Defect a≠0 →
      ∃ j : Fin 6, j.val+3=max35Deg a ∧ h32NearRank j=max35Rank a ∧ j.val=max35Deg a-3 :=
  by decide +kernel

end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

structure H32Profile (G : SimpleGraph V) where
  e : Fin 32 ≃ (highVertices G : Set V)
  m : Fin 4
  near : H32Near
  positive : ∀ i : Fin 32, 0<triangleCount G (e i).val
  lower : ∀ i : Fin 32, i.val<31 → i.val+2≤triangleCount G (e i).val
  sorted : ∀ i j : Fin 32, i<j → j.val<31 → triangleCount G (e i).val<triangleCount G (e j).val
  degree : ∀ i : Fin 32, h32Nom (max35Mask m) near i.val≤(cutNbrs G (e i).val).card
  trueCenter : ∀ j : Fin 6, (max35Mask m) j=false →
    ∃ i : Fin 32, i.val=caps39Rank j ∧ (cutNbrs G (e i).val).card=j.val+3 ∧
      (capMissingPairs G (e i).val).card=0
  nearCenter : ∀ j : Fin 6, near j=false →
    ∃ i : Fin 32, i.val=h32NearRank j ∧ (cutNbrs G (e i).val).card=j.val+3 ∧
      (capMissingPairs G (e i).val).card≤1

theorem exists_h32_profile (G : SimpleGraph V) (hshape : CanonicalShape G) (r : AlwaysRanked G)
    (ht : (countSet G).card=33) (hh : (highVertices G).card=32)
    (hm : 60≤caps39Code (alwaysMask 33 r.mask))
    (hRank : ∀ i : Fin (highVertices G).card, i.val < (countSet G).card-2 →
      i.val+2≤triangleCount G (r.e i).val)
    (hMono : ∀ i j : Fin (highVertices G).card, i<j → j.val < (countSet G).card-2 →
      triangleCount G (r.e i).val<triangleCount G (r.e j).val) : Nonempty (H32Profile G) := by
  classical
  let N := cutNbrs G
  let e : Fin 32 ≃ (highVertices G : Set V) := (finCongr hh.symm).trans r.e
  have hCode : caps39Code r.mask≤63 := by
    have h : ∀ m : Caps39, caps39Code m≤63 := by decide +kernel
    exact h r.mask
  rw [alwaysMask33_eq] at hm
  let m : Fin 4 := ⟨caps39Code r.mask-60,by omega⟩
  have hMask : r.mask=max35Mask m := by
    apply caps39_code_injective
    rw [max35_mask_code]
    change caps39Code r.mask=60+(caps39Code r.mask-60)
    omega
  have hR (i : Fin 32) (hi : i.val<31) : i.val+2≤triangleCount G (e i).val :=
    hRank ((finCongr hh.symm) i) (by change i.val < (countSet G).card-2; omega)
  have hMo (i j : Fin 32) (h : i<j) (hj : j.val<31) :
      triangleCount G (e i).val<triangleCount G (e j).val := by
    exact hMono ((finCongr hh.symm) i) ((finCongr hh.symm) j) (show i<j from h)
      (by change j.val < (countSet G).card-2; omega)
  have hD (i : Fin 32) (hi : i.val<31) : caps39Degree (max35Mask m) i.val≤(N (e i).val).card := by
    have h := r.degree ((finCongr hh.symm) i)
    change alwaysDegree (countSet G).card r.mask i.val≤(N (e i).val).card at h
    rw [alwaysDegree,ht,hMask,if_pos (show i.val<33-2 from hi)] at h
    exact h
  let slot (j : Fin 6) : Fin 32 := ⟨h32NearRank j,(h32_near_rank_info m j).1.trans (by decide)⟩
  let n : H32Near := fun j => decide (j.val+3<(N (e (slot j)).val).card)
  have hS (j : Fin 6) : j.val+3≤(N (e (slot j)).val).card := by
    have h := hD (slot j) (h32_near_rank_info m j).1
    change caps39Degree (max35Mask m) (h32NearRank j)≤_ at h
    rwa [(h32_near_rank_info m j).2.2] at h
  refine ⟨⟨e,m,n,fun i=>high_pos_of_canonical G hshape (e i).prop,hR,hMo,?_,?_,?_⟩⟩
  · intro i
    unfold h32Nom
    by_cases hLast : i.val=31
    · rw [if_pos hLast]
      by_cases hn : n 5=true
      · rw [if_pos hn]
        exact mem_highVertices.mp (e i).prop
      · rw [if_neg hn]
        let j := slot (5:Fin 6)
        have hj : j.val=25 := by change h32NearRank (5:Fin 6)=25; decide
        have hUp : ¬ 8<(N (e j).val).card := by
          change ¬ decide (8<(N (e j).val).card)=true at hn
          simpa only [decide_eq_true_eq] using hn
        have hEight : (N (e j).val).card=8 := by
          have hLow := hS 5
          change 8≤(N (e j).val).card at hLow
          omega
        exact (near_rank25_h32_degree8_extra G e j i hj hLast (by have := hR j (by omega); omega) hEight hMo).2
    · rw [if_neg hLast]
      have hi : i.val<31 := by have := i.isLt; omega
      split
      · rename_i hAny
        rcases hAny with h30 | hAny
        · rw [h30,(h32_forced_base m).2]
          apply near_rank30_h32_forced_degree10 G e i h30
          · have h := hR i hi
            rwa [h30] at h
          · exact hMo
        · obtain ⟨j,_,hej⟩ := List.any_eq_true.mp hAny
          have hBits : decide (h32NearRank j=i.val)=true ∧ n j=true := by
            simpa only [Bool.and_eq_true] using hej
          have hRJ : h32NearRank j=i.val := of_decide_eq_true hBits.1
          have hUp : j.val+3<(N (e (slot j)).val).card := of_decide_eq_true hBits.2
          have hs : slot j=i := Fin.ext hRJ
          rw [hs] at hUp
          rw [←hRJ,(h32_near_rank_info m j).2.2]
          exact hUp
      · exact (Nat.add_zero _).symm ▸ hD i hi
  · intro j hj
    have hJ : j∈alwaysIndices (countSet G).card r.mask := by
      rw [ht,hMask]
      change j∈caps39Alive (alwaysMask 33 (max35Mask m))
      rw [alwaysMask33_eq]
      exact mem_filter.mpr ⟨mem_univ _,hj⟩
    obtain ⟨u,hu,heu⟩ := r.centerIndex j hJ
    let i : Fin 32 := (finCongr hh) u
    have hE : (e i).val=r.center j := by
      change (r.e ((finCongr hh.symm) ((finCongr hh) u))).val=r.center j
      have hjcast : ((finCongr hh.symm) ((finCongr hh) u))=u := Fin.ext rfl
      rw [hjcast,heu]
    have hc := r.cap j hJ
    refine ⟨i,hu,?_,?_⟩
    · simpa only [hE] using hc.1
    · rw [hE,capMissingPairs_card]
      have hL := clique_triangle_lower G _ (r.center j) (mem_insert_self _ _) hc.2.1
      rw [card_insert_of_notMem (fun h => G.irrefl (mem_cutNbrs.mp h)),Nat.add_sub_cancel] at hL
      exact Nat.sub_eq_zero_of_le hL
  · intro j hn
    have hUp : ¬ j.val+3<(N (e (slot j)).val).card := of_decide_eq_false hn
    have he : (N (e (slot j)).val).card=j.val+3 := by have := hS j; omega
    have h := hR (slot j) (h32_near_rank_info m j).1
    change h32NearRank j+2≤triangleCount G (e (slot j)).val at h
    rw [(h32_near_rank_info m j).2.1] at h
    refine ⟨slot j,rfl,he,?_⟩
    rw [capMissingPairs_card,he]
    omega

#print axioms exists_h32_profile
end Wowii384b.Kernel

