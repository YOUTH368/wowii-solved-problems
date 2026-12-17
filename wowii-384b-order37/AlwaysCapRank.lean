
import AlwaysCapNumeric
import Order39Structure

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_always_ranked_profile (G : SimpleGraph V) (hh : (countSet G).card-2 ≤ (highVertices G).card) :
    ∃ e : Fin (highVertices G).card ≃ (highVertices G : Set V),
      (∀ i : Fin (highVertices G).card, i.val < (countSet G).card-2 → i.val+2 ≤ triangleCount G (e i).val) ∧
      (∀ i j : Fin (highVertices G).card, i < j → j.val < (countSet G).card-2 →
        triangleCount G (e i).val < triangleCount G (e j).val) := by
  classical
  let P := highVertices G
  let t := (countSet G).card
  let h := P.card
  obtain ⟨r,hr,hrMono⟩ := exists_ranked_high_exact G
  have hth : t-2 ≤ h := hh
  let base : Fin h ≃ (P : Set V) := (Fintype.equivFinOfCardEq (by
    rw [← Set.toFinset_card, Finset.toFinset_coe])).symm
  let f : Fin (t-2) ↪ Fin h := Fin.castLEEmb hth
  let g : Fin (t-2) → Fin h := fun i => base.symm (r i)
  obtain ⟨perm,hperm⟩ := Equiv.Perm.exists_extending_pair f g f.injective
    (base.symm.injective.comp r.injective)
  let e := perm.trans base
  have he (i : Fin (t-2)) : e (f i) = r i := by
    change base (perm (f i)) = _
    rw [hperm]
    exact base.apply_symm_apply (r i)
  refine ⟨e,?_,?_⟩
  · intro i hi
    let j : Fin (t-2) := ⟨i.val,by omega⟩
    have hj : f j = i := Fin.ext rfl
    rw [← hj,he]
    exact hr j
  · intro i j hij hj
    let a : Fin (t-2) := ⟨i.val,by have := Fin.lt_def.mp hij; omega⟩
    let b : Fin (t-2) := ⟨j.val,by omega⟩
    have ha : f a = i := Fin.ext rfl
    have hb : f b = j := Fin.ext rfl
    rw [← ha,← hb,he,he]
    exact hrMono (Fin.lt_def.mpr (Fin.lt_def.mp hij))

/-- A saturated degree-nine rank-36 vertex would force ten clique
vertices in addition to the 34 strictly earlier high representatives. -/
theorem always_rank36_upgrade (G : SimpleGraph V) (hn : Fintype.card V ≤ 40) (h : ℕ)
    (e : Fin h ↪ V) (i : Fin h) (hi : i.val = 34)
    (hL : ∀ j : Fin h, j < i → triangleCount G (e j) < triangleCount G (e i))
    (hr : 36 ≤ triangleCount G (e i)) :
    10 ≤ (cutNbrs G (e i)).card := by
  classical
  let v := e i
  have hc := triangleCount_le_choose_cutNbrs G v
  change 36 ≤ triangleCount G v at hr
  change 10 ≤ (cutNbrs G v).card
  by_contra hh
  have h9 : (cutNbrs G v).card = 9 := by
    by_contra h9
    have hf : (cutNbrs G v).card ≤ 8 := by omega
    have hg := Nat.choose_le_choose 2 hf
    rw [show (8:ℕ).choose 2=28 by decide] at hg
    omega
  have he : triangleCount G v = (cutNbrs G v).card.choose 2 := by
    rw [h9,show (9:ℕ).choose 2=36 by decide] at hc ⊢
    omega
  let K := insert v (cutNbrs G v)
  have hKc : K.card = 10 := by
    rw [card_insert_of_notMem (fun h => G.irrefl (mem_cutNbrs.1 h)),h9]
  let f : Fin 34 ↪ V := ⟨fun j => e ⟨j.val, by have := j.isLt; have := i.isLt; omega⟩,
    fun a b hh => Fin.ext (congrArg (fun k : Fin h => k.val) (e.injective hh))⟩
  let S := (univ : Finset (Fin 34)).map f
  have hSc : S.card = 34 := by simp [S]
  have hd : Disjoint S K := Finset.disjoint_left.mpr (by
    intro w hw hkw
    obtain ⟨j,_,rfl⟩ := mem_map.mp hw
    have hlow : triangleCount G (f j) < triangleCount G v :=
      hL ⟨j.val,by have := j.isLt; have := i.isLt; omega⟩ (Fin.lt_def.mpr (by have := j.isLt; change j.val < i.val; omega))
    have hUp := clique_triangle_lower G K (f j) hkw (closed_clique_of_triangle_cap G v he)
    rw [hKc,show 10-1=9 by decide,← h9,← he] at hUp
    omega)
  have hN : (S∪K).card ≤ Fintype.card V := card_le_univ _
  rw [card_union_of_disjoint hd,hSc,hKc] at hN
  omega



structure AlwaysRanked (G : SimpleGraph V) where
  e : Fin (highVertices G).card ≃ (highVertices G : Set V)
  mask : Caps39
  center : Fin 6 → V
  centerIndex : ∀ j ∈ alwaysIndices (countSet G).card mask,
    ∃ i : Fin (highVertices G).card, i.val = caps39Rank j ∧ center j = (e i).val
  degree : ∀ i : Fin (highVertices G).card,
    alwaysDegree (countSet G).card mask i.val ≤ (cutNbrs G (e i).val).card
  cap : ∀ j ∈ alwaysIndices (countSet G).card mask,
    (cutNbrs G (center j)).card = j.val+3 ∧
    G.IsClique (↑(insert (center j) (cutNbrs G (center j))) : Set V) ∧
    cutNbrs G (center j) ⊆ highVertices G
  independent : ∀ i ∈ alwaysIndices (countSet G).card mask,
    ∀ j ∈ alwaysIndices (countSet G).card mask, ¬ G.Adj (center i) (center j)

theorem exists_always_ranked (G : SimpleGraph V) (hn : Fintype.card V ≤ 40)
    (ht21 : 21 ≤ (countSet G).card) (ht40 : (countSet G).card < 40) :
    Nonempty (AlwaysRanked G) := by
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
  refine ⟨⟨e,m,c,fun j hj => ⟨slot j,hv j (hI j hj).1,rfl⟩,?_,hCap,?_⟩⟩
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

#print axioms always_rank36_upgrade
#print axioms exists_always_ranked
end Wowii384b.Kernel
