
import Near37SingleNumeric
import Near37DoubleActual
import AlwaysCap37Screen

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_always_ranked_with_lower (G : SimpleGraph V) (hn : Fintype.card V ≤ 40)
    (ht19 : 19 ≤ (countSet G).card) (ht40 : (countSet G).card < 40) :
    ∃ r : AlwaysRanked G, ∀ i : Fin (highVertices G).card, i.val < (countSet G).card-2 →
      i.val+2 ≤ triangleCount G (r.e i).val := by
  classical
  let P := highVertices G
  let N := cutNbrs G
  let t := (countSet G).card
  let h := P.card
  have hh : t-2 ≤ h := highVertices_card_ge_countSet_sub_two G
  have hh0 : 0 < h := by omega
  obtain ⟨e,hRank,hMono⟩ := exists_always_ranked_profile G hh
  let slot (j : Fin 6) : Fin h :=
    if hj : caps39Rank j < t-2 then ⟨caps39Rank j, hj.trans_le hh⟩ else ⟨0,hh0⟩
  let c (j : Fin 6) : V := (e (slot j)).val
  let m : Caps39 := fun j => decide (j.val+3 < (N (c j)).card)
  let I := alwaysIndices t m
  have hI (j : Fin 6) (hj : j ∈ I) : caps39Rank j < t-2 ∧ m j=false := by
    have h := (mem_filter.mp hj).2
    change (if caps39Rank j < t-2 then m j else true) = false at h
    split at h
    · rename_i hj
      exact ⟨hj,h⟩
    · contradiction
  have hD0 (i : Fin h) (hi : i.val<t-2) :
      rankDegree (i.val+2) ≤ (N (e i).val).card := by
    exact rank_degree_lower _ _ (by omega) (mem_highVertices.mp (e i).prop)
      ((hRank i hi).trans (triangleCount_le_choose_cutNbrs G _))
  have hv (j : Fin 6) (hj : caps39Rank j < t-2) : (slot j).val = caps39Rank j := by simp [slot,hj]
  have hCap (j : Fin 6) (hj : j ∈ I) :
      (N (c j)).card = j.val+3 ∧ G.IsClique (↑(insert (c j) (N (c j))) : Set V) ∧
        N (c j) ⊆ P := by
    obtain ⟨hr,hm⟩ := hI j hj
    have hvj := hv j hr
    have hBase := hD0 (slot j) (hvj.symm ▸ hr)
    change rankDegree ((slot j).val+2) ≤ (N (c j)).card at hBase
    rw [hvj,(caps39Rank_info j).2.2] at hBase
    have hUp : ¬ j.val+3 < (N (c j)).card := of_decide_eq_false hm
    have hEqD : (N (c j)).card = j.val+3 := by omega
    have hl := hRank (slot j) (hvj.symm ▸ hr)
    change (slot j).val+2 ≤ triangleCount G (c j) at hl
    rw [hvj,(caps39Rank_info j).2.1] at hl
    have hu := triangleCount_le_choose_cutNbrs G (c j)
    change triangleCount G (c j) ≤ (N (c j)).card.choose 2 at hu
    have hEq : triangleCount G (c j) = (N (c j)).card.choose 2 := by
      rw [hEqD] at hu ⊢
      omega
    have hcl := closed_clique_of_triangle_cap G (c j) hEq
    have hNbr : N (c j) ⊆ P := by
      intro v hvn
      apply two_triangle_count_is_high G
      have hL := clique_triangle_lower G (insert (c j) (N (c j))) v (mem_insert_of_mem hvn) hcl
      rw [card_insert_of_notMem (fun h => G.irrefl (mem_cutNbrs.1 h)),hEqD,
        show j.val+3+1-1 = j.val+3 by omega] at hL
      exact (show 2 ≤ (3 : ℕ).choose 2 by decide).trans
        ((Nat.choose_le_choose 2 (by omega)).trans hL)
    exact ⟨hEqD,hcl,hNbr⟩
  refine ⟨⟨e,m,c,fun j hj => ⟨slot j,hv j (hI j hj).1,rfl⟩,?_,hCap,?_⟩,hRank⟩
  · intro i
    unfold alwaysDegree
    by_cases hi : i.val < t-2
    · rw [if_pos hi]
      unfold caps39Degree
      by_cases h34 : i.val = 34
      · rw [if_pos h34]
        let ee : Fin h ↪ V := ⟨fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h)⟩
        have hR := hRank i hi
        rw [h34] at hR
        exact always_rank36_upgrade G hn h ee i h34 (fun j hj => hMono j i hj hi) hR
      · rw [if_neg h34]
        let d := rankDegree (i.val+2)
        change (if hd : 3 ≤ d ∧ d ≤ 8 ∧ d.choose 2 = i.val+2
          then d + (if m ⟨d-3,by omega⟩ then 1 else 0) else d) ≤ (N (e i).val).card
        split
        · rename_i hd
          let j : Fin 6 := ⟨d-3,by omega⟩
          have hj : j.val+3 = d := by change d-3+3 = d; omega
          have hr : caps39Rank j = i.val := by
            have hh := (caps39Rank_info j).2.1
            rw [hj,hd.2.2] at hh
            omega
          have hai : slot j = i := Fin.ext ((hv j (hr.symm ▸ hi)).trans hr)
          have hci : c j = (e i).val := congrArg (fun k => (e k).val) hai
          change d + (if m j then 1 else 0) ≤ _
          by_cases hm : m j = true
          · have hh : j.val+3 < (N (c j)).card := of_decide_eq_true hm
            rw [hci,hj] at hh
            simp [hm]
            omega
          · have hh : m j = false := Bool.eq_false_iff.mpr hm
            simpa [hh] using hD0 i hi
        · exact hD0 i hi
    · rw [if_neg hi]
      exact mem_highVertices.mp (e i).prop
  · intro i hi j hj hAdj
    by_cases he : i = j
    · exact G.irrefl (he ▸ hAdj)
    · have h1 := hCap i hi
      have h2 := hCap j hj
      exact nonadj_simplicial_centers_of_degree_ne G (c i) (c j) h1.2.1 h2.2.1
        (fun h => he (Fin.ext (by rw [h1.1,h2.1] at h; omega))) hAdj


end Wowii384b.Kernel

namespace Wowii384b.Marking
open Finset

set_option maxRecDepth 10000 in
theorem nearCapMask_of_code :
    ∀ m : Caps39, (caps39Code m=62 → m=nearCapMask false) ∧
      (caps39Code m=63 → m=nearCapMask true) := by decide +kernel

theorem alwaysMask37_eq (m : Caps39) : alwaysMask 37 m = m := by
  funext j
  have h : ∀ j : Fin 6, caps39Rank j < 35 := by decide +kernel
  simp [alwaysMask,h j]

set_option maxRecDepth 14000 in
theorem nearRank_base :
    ∀ (u : Bool) (j : Fin 7), caps39Degree (nearCapMask u) (nearRank j)=j.val+3 := by
  decide +kernel

set_option maxRecDepth 12000 in
theorem near37_exception_degree :
    ∀ (m : NearMask) (i : Fin 35), nearCode m=112 →
      nearFullDegree false m i.val = near37Degree i.val := by decide +kernel

end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

structure Near37Profile (G : SimpleGraph V) where
  e : Fin 35 ≃ (highVertices G : Set V)
  upper : Bool
  near : NearMask
  degree : ∀ i : Fin 35, nearFullDegree upper near i.val ≤ (cutNbrs G (e i).val).card
  cap : upper=false → (cutNbrs G (e 1).val).card=3 ∧
    G.IsClique (↑(insert (e 1).val (cutNbrs G (e 1).val)) : Set V)
  nearCenters : ∀ j : Fin 7, near j=false →
    let v := (e ⟨nearRank j,(nearRank_info j).1⟩).val
    (cutNbrs G v).card=j.val+3 ∧
    (cutNbrs G v).card.choose 2 ≤ triangleCount G v+1

theorem exists_near37_profile (G : SimpleGraph V) (r : AlwaysRanked G)
    (ht : (countSet G).card=37) (hh : (highVertices G).card=35)
    (hm : caps39Code (alwaysMask 37 r.mask)=62 ∨ caps39Code (alwaysMask 37 r.mask)=63)
    (hRank : ∀ i : Fin (highVertices G).card, i.val < (countSet G).card-2 →
      i.val+2 ≤ triangleCount G (r.e i).val) :
    Nonempty (Near37Profile G) := by
  classical
  let e : Fin 35 ≃ (highVertices G : Set V) := (finCongr hh.symm).trans r.e
  have hr (i : Fin 35) : i.val+2 ≤ triangleCount G (e i).val := by
    have hi := i.isLt
    exact hRank ((finCongr hh.symm) i) (by change i.val < (countSet G).card-2; omega)
  let N := cutNbrs G
  have hCode : caps39Code r.mask=62 ∨ caps39Code r.mask=63 := by
    simpa only [alwaysMask37_eq] using hm
  obtain ⟨u,hEq⟩ : ∃ u : Bool, r.mask = nearCapMask u := by
    rcases hCode with h | h
    · exact ⟨false,(nearCapMask_of_code r.mask).1 h⟩
    · exact ⟨true,(nearCapMask_of_code r.mask).2 h⟩
  have hD0 (i : Fin 35) : caps39Degree (nearCapMask u) i.val ≤ (N (e i).val).card := by
    have h := r.degree ((finCongr hh.symm) i)
    change alwaysDegree (countSet G).card r.mask i.val ≤ (N (e i).val).card at h
    rw [ht,hEq,alwaysDegree,if_pos (show i.val<37-2 from i.isLt)] at h
    exact h
  let slot (j : Fin 7) : Fin 35 := ⟨nearRank j,(nearRank_info j).1⟩
  let m : NearMask := fun j => decide (j.val+3 < (N (e (slot j)).val).card)
  have hNearBase (j : Fin 7) : j.val+3 ≤ (N (e (slot j)).val).card := by
    have h := hD0 (slot j)
    change caps39Degree (nearCapMask u) (nearRank j) ≤ _ at h
    rwa [nearRank_base] at h
  refine ⟨⟨e,u,m,?_,?_,?_⟩⟩
  · intro i
    unfold nearFullDegree
    split
    · rename_i hd
      obtain ⟨j,_,hej⟩ := List.any_eq_true.mp hd
      have hBits : decide (nearRank j = i.val) = true ∧ m j = true := by
        simpa only [Bool.and_eq_true] using hej
      have hRankJ : nearRank j = i.val := of_decide_eq_true hBits.1
      have hmJ : m j=true := hBits.2
      have hSlotI : slot j=i := Fin.ext hRankJ
      have hStrict : j.val+3 < (N (e (slot j)).val).card := of_decide_eq_true hmJ
      rw [hSlotI] at hStrict
      rw [← hRankJ,nearRank_base]
      exact hStrict
    · exact (Nat.add_zero _).symm ▸ hD0 i
  · intro hu
    have hJ : (0 : Fin 6) ∈ alwaysIndices (countSet G).card r.mask := by
      rw [ht]
      change (0 : Fin 6) ∈ caps39Alive (alwaysMask 37 r.mask)
      rw [alwaysMask37_eq,hEq,hu]
      decide
    obtain ⟨i,hi,he⟩ := r.centerIndex 0 hJ
    have hI : i = (finCongr hh.symm) (1 : Fin 35) := Fin.ext hi
    have hc := r.cap 0 hJ
    rw [he,hI] at hc
    exact ⟨hc.1,hc.2.1⟩
  · intro j hj
    have hUp : ¬ j.val+3 < (N (e (slot j)).val).card := of_decide_eq_false hj
    have hEq : (N (e (slot j)).val).card=j.val+3 := by have := hNearBase j; omega
    have h0 := hr (slot j)
    change nearRank j+2 ≤ triangleCount G (e (slot j)).val at h0
    rw [(nearRank_info j).2.1] at h0
    change (N (e (slot j)).val).card=j.val+3 ∧
      (N (e (slot j)).val).card.choose 2 ≤ triangleCount G (e (slot j)).val+1
    rw [hEq]
    exact ⟨rfl,by omega⟩

theorem canonical_near37_double_branch (G : SimpleGraph V) (hshape : CanonicalShape G)
    (hn : Fintype.card V=37) (ht : (countSet G).card=37) (hh : (highVertices G).card=35)
    (r : Near37Profile G) (hu : r.upper=false) (hm : nearCode r.near=112) :
    ∃ T : Finset V, CanOmit G T ∧ 19 ≤ T.card := by
  classical
  have htimg : (Finset.univ.image (triangleCount G)).card = (Finset.univ : Finset V).card := by
    rw [card_univ,hn]
    exact ht
  have hinj : Function.Injective (triangleCount G) := fun _ _ h =>
    Finset.injOn_of_card_image_eq htimg (mem_univ _) (mem_univ _) h
  obtain ⟨z,x,l,a,b,hzx,hab,hzP,hxP,hlP,haP,hbP,hpC,hNz,hNx,hMin⟩ :=
    canonical_two_low_structure G hshape (by omega) hinj
  have hx2 : (cutNbrs G x).card=2 := by rw [hNx]; simp [hab]
  have hD (i : Fin 35) : near37Degree i.val ≤ (cutNbrs G (r.e i).val).card := by
    have h := r.degree i
    rw [hu,near37_exception_degree r.near i hm] at h
    exact h
  have hj : r.near (3 : Fin 7)=false := (near37Code112_bits r.near hm).2.2.2.1
  have hN := r.nearCenters 3 hj
  exact near37_double_actual G hh r.e hD (r.cap hu).1 (r.cap hu).2 hN.1 hN.2 x hxP hx2

#print axioms exists_near37_profile
#print axioms canonical_near37_double_branch
end Wowii384b.Kernel
