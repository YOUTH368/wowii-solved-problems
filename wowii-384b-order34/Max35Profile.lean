import Max35Numeric
import RankedSorted35
import LowNeighborRank35
import CapBadRank35

namespace Wowii384b.Marking
open Finset

set_option maxRecDepth 20000 in
theorem max35_near_base :
    ∀ (m : Fin 4) (j : Fin 7), caps39Degree (max35Mask m) (near36Rank j)=j.val+3 :=
  by decide +kernel

set_option maxRecDepth 15000 in
theorem max35_center_true_info :
    ∀ a : Fin 8, a≠0 → max35Defect a=0 →
      ∃ j : Fin 6, j.val+3=max35Deg a ∧ caps39Rank j=max35Rank a ∧ j.val=max35Deg a-3 := by
  decide +kernel

set_option maxRecDepth 15000 in
theorem max35_center_near_info :
    ∀ a : Fin 8, max35Defect a≠0 →
      ∃ j : Fin 7, j≠6 ∧ j.val+3=max35Deg a ∧ near36Rank j=max35Rank a ∧ j.val=max35Deg a-3 := by
  decide +kernel

end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

structure Max35Profile (G : SimpleGraph V) where
  e : Fin 33 ≃ (highVertices G : Set V)
  m : Fin 4
  near : NearMask
  lower : ∀ i : Fin 33, i.val+2≤triangleCount G (e i).val
  sorted : StrictMono (fun i => triangleCount G (e i).val)
  degree : ∀ i : Fin 33, max35Nom (max35Mask m) near i.val≤(cutNbrs G (e i).val).card
  trueCenter : ∀ j : Fin 6, (max35Mask m) j=false →
    ∃ i : Fin 33, i.val=caps39Rank j ∧ (cutNbrs G (e i).val).card=j.val+3 ∧
      (capMissingPairs G (e i).val).card=0
  nearCenter : ∀ j : Fin 7, j≠6 → near j=false →
    ∃ i : Fin 33, i.val=near36Rank j ∧ (cutNbrs G (e i).val).card=j.val+3 ∧
      (capMissingPairs G (e i).val).card≤1

theorem exists_max35_profile (G : SimpleGraph V) (r : AlwaysRanked G)
    (ht : (countSet G).card=35) (hh : (highVertices G).card=33)
    (hm : 60≤caps39Code (alwaysMask 35 r.mask))
    (hRank : ∀ i : Fin (highVertices G).card, i.val<(countSet G).card-2 →
      i.val+2≤triangleCount G (r.e i).val)
    (hMono : ∀ i j : Fin (highVertices G).card, i<j → j.val<(countSet G).card-2 →
      triangleCount G (r.e i).val<triangleCount G (r.e j).val) : Nonempty (Max35Profile G) := by
  classical
  let N := cutNbrs G
  let e : Fin 33 ≃ (highVertices G : Set V) := (finCongr hh.symm).trans r.e
  have hCode : caps39Code r.mask≤63 := by
    have h : ∀ m : Caps39, caps39Code m≤63 := by decide +kernel
    exact h r.mask
  rw [alwaysMask35_eq] at hm
  let m : Fin 4 := ⟨caps39Code r.mask-60,by omega⟩
  have hMask : r.mask=max35Mask m := by
    apply caps39_code_injective
    rw [max35_mask_code]
    change caps39Code r.mask=60+(caps39Code r.mask-60)
    omega
  have hR (i : Fin 33) : i.val+2≤triangleCount G (e i).val :=
    hRank ((finCongr hh.symm) i) (by change i.val < (countSet G).card-2; have := i.isLt; omega)
  have hMo : StrictMono (fun i : Fin 33 => triangleCount G (e i).val) := by
    intro i j h
    exact hMono ((finCongr hh.symm) i) ((finCongr hh.symm) j) (show i<j from h)
      (by change j.val<(countSet G).card-2; have := j.isLt; omega)
  have hD (i : Fin 33) : caps39Degree (max35Mask m) i.val≤(N (e i).val).card := by
    have h := r.degree ((finCongr hh.symm) i)
    change alwaysDegree (countSet G).card r.mask i.val≤(N (e i).val).card at h
    rw [alwaysDegree,ht,hMask,if_pos (show i.val<35-2 from i.isLt)] at h
    exact h
  let slot (j : Fin 7) : Fin 33 := ⟨near36Rank j,(near36_rank_info j).1⟩
  let n : NearMask := fun j => decide (j.val+3<(N (e (slot j)).val).card)
  have hS (j : Fin 7) : j.val+3≤(N (e (slot j)).val).card := by
    have h := hD (slot j)
    change caps39Degree (max35Mask m) (near36Rank j)≤_ at h
    rwa [max35_near_base] at h
  refine ⟨⟨e,m,n,hR,hMo,?_,?_,?_⟩⟩
  · intro i
    unfold max35Nom
    split
    · rename_i hAny
      obtain ⟨j,_,hej⟩ := List.any_eq_true.mp hAny
      have hBits : decide (near36Rank j=i.val)=true ∧ n j=true := by
        simpa only [Bool.and_eq_true] using hej
      have hRJ : near36Rank j=i.val := of_decide_eq_true hBits.1
      have hUp : j.val+3<(N (e (slot j)).val).card := of_decide_eq_true hBits.2
      have hs : slot j=i := Fin.ext hRJ
      rw [hs] at hUp
      rw [←hRJ,max35_near_base]
      exact hUp
    · exact (Nat.add_zero _).symm ▸ hD i
  · intro j hj
    have hJ : j∈alwaysIndices (countSet G).card r.mask := by
      rw [ht,hMask]
      change j∈caps39Alive (alwaysMask 35 (max35Mask m))
      rw [alwaysMask35_eq]
      exact mem_filter.mpr ⟨mem_univ _,hj⟩
    obtain ⟨u,hu,heu⟩ := r.centerIndex j hJ
    let i : Fin 33 := (finCongr hh) u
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
  · intro j hj hn
    have hUp : ¬ j.val+3<(N (e (slot j)).val).card := of_decide_eq_false hn
    have he : (N (e (slot j)).val).card=j.val+3 := by have := hS j; omega
    have h := hR (slot j)
    change near36Rank j+2≤triangleCount G (e (slot j)).val at h
    rw [(near36_rank_info j).2.1,if_neg hj] at h
    refine ⟨slot j,rfl,he,?_⟩
    rw [capMissingPairs_card,he]
    omega

#print axioms exists_max35_profile
end Wowii384b.Kernel

