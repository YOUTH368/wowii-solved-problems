
import Order39Numeric

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_ranked_high_exact (G : SimpleGraph V) :
    ∃ r : Fin ((countSet G).card-2) ↪ (highVertices G : Set V),
      (∀ i, i.val+2 ≤ triangleCount G (r i).val) ∧
      StrictMono (fun i => triangleCount G (r i).val) := by
  classical
  let T := countSet G
  let get (i : Fin (T.card-2)) : Fin T.card := ⟨i.val+2,by have := i.isLt; omega⟩
  let s (i : Fin (T.card-2)) : ℕ := T.orderEmbOfFin rfl (get i)
  have hs (i : Fin (T.card-2)) : i.val+2 ≤ s i := finset_sorted_rank_ge T _ _
  have hm (i : Fin (T.card-2)) : ∃ v : V, triangleCount G v = s i := by
    have q : s i ∈ T := T.orderEmbOfFin_mem rfl (get i)
    obtain ⟨v,_,e⟩ := mem_image.mp q
    exact ⟨v,e⟩
  choose f hf using hm
  let r (i : Fin (T.card-2)) : (highVertices G : Set V) :=
    ⟨f i,two_triangle_count_is_high G (f i) (by rw [hf]; exact (by omega : 2 ≤ i.val+2).trans (hs i))⟩
  have hfRank (i : Fin (T.card-2)) : triangleCount G (r i).val = s i := hf i
  have hmono : StrictMono (fun i => triangleCount G (r i).val) := by
    intro i j h
    change triangleCount G (r i).val < triangleCount G (r j).val
    rw [hfRank,hfRank]
    exact (T.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr (by
      change i.val+2 < j.val+2
      exact Nat.add_lt_add_right (Fin.lt_def.mp h) _))
  have hInject : Function.Injective r := fun _ _ h => hmono.injective (congrArg (triangleCount G ∘ Subtype.val) h)
  exact ⟨⟨r,hInject⟩,fun i => (hfRank i).symm ▸ hs i,hmono⟩

theorem exists_ranked_forty_profile (G : SimpleGraph V) (ht : (countSet G).card = 39)
    (extra : Bool) (hh : (highVertices G).card = fortyHigh extra) :
    ∃ e : Fin (fortyHigh extra) ≃ (highVertices G : Set V),
      (∀ i : Fin (fortyHigh extra), i.val < 37 → i.val+2 ≤ triangleCount G (e i).val) ∧
      (∀ i j : Fin (fortyHigh extra), i < j → j.val < 37 →
        triangleCount G (e i).val < triangleCount G (e j).val) := by
  classical
  let P := highVertices G
  let t := (countSet G).card
  let h := fortyHigh extra
  obtain ⟨r,hr,hrMono⟩ := exists_ranked_high_exact G
  have h37 : 37 ≤ h := by cases extra <;> decide
  have hth : t-2 ≤ h := by change t = 39 at ht; omega
  let base : Fin h ≃ (P : Set V) := (Fintype.equivFinOfCardEq (by
    rw [← Set.toFinset_card, Finset.toFinset_coe]; exact hh)).symm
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
theorem forty_rank36_upgrade (G : SimpleGraph V) (hn : Fintype.card V = 40) (h : ℕ)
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
  rw [card_union_of_disjoint hd,hSc,hKc,hn] at hN
  omega

theorem exists_forty_ranked_cap_family (G : SimpleGraph V)
    (hn : Fintype.card V = 40) (ht : (countSet G).card = 39)
    (extra : Bool) (hP : (highVertices G).card = fortyHigh extra) :
    ∃ (e : Fin (fortyHigh extra) ≃ (highVertices G : Set V)) (m : Mask40) (c : Fin 6 ↪ V),
      (∀ j, c j ∈ highVertices G) ∧
      (∀ i : Fin (fortyHigh extra), fortyDegree m i.val ≤ (cutNbrs G (e i).val).card) ∧
      (∀ j, m j = false → (cutNbrs G (c j)).card = j.val+3 ∧
        G.IsClique (↑(insert (c j) (cutNbrs G (c j))) : Set V) ∧
        cutNbrs G (c j) ⊆ highVertices G) ∧
      (∀ i j, m i = false → m j = false → ¬ G.Adj (c i) (c j)) := by
  classical
  let P := highVertices G
  let N := cutNbrs G
  obtain ⟨e,hRank,hMono⟩ := exists_ranked_forty_profile G ht extra hP
  let h := fortyHigh extra
  have h37 : 37 ≤ h := by cases extra <;> decide
  have hslot (j : Fin 6) : caps39Rank j < 37 := by
    have q : ∀ j : Fin 6, caps39Rank j < 37 := by decide +kernel
    exact q j
  let slot (j : Fin 6) : Fin h := ⟨caps39Rank j,(hslot j).trans_le h37⟩
  let c : Fin 6 ↪ V := ⟨fun j => (e (slot j)).val,fun i j h =>
    caps39Rank_inj (congrArg Fin.val (e.injective (Subtype.ext h)))⟩
  let m : Mask40 := fun j => decide (j.val+3 < (N (c j)).card)
  have hD0 (i : Fin h) (hi : i.val < 37) :
      rankDegree (i.val+2) ≤ (N (e i).val).card := by
    exact rank_degree_lower _ _ (by omega) (mem_highVertices.1 (e i).prop)
      ((hRank i hi).trans (triangleCount_le_choose_cutNbrs G _))
  have hBase (j : Fin 6) : j.val+3 ≤ (N (c j)).card := by
    have hh := hD0 (slot j) (hslot j)
    change rankDegree (caps39Rank j+2) ≤ (N (c j)).card at hh
    rw [(caps39Rank_info j).2.2] at hh
    exact hh
  have hCenters (j : Fin 6) (hm : m j = false) :
      (N (c j)).card = j.val+3 ∧ G.IsClique (↑(insert (c j) (N (c j))) : Set V) ∧
        N (c j) ⊆ P := by
    have hUp : ¬ j.val+3 < (N (c j)).card := of_decide_eq_false hm
    have hEqD : (N (c j)).card = j.val+3 := by have := hBase j; omega
    have hl := hRank (slot j) (hslot j)
    change caps39Rank j+2 ≤ triangleCount G (c j) at hl
    rw [(caps39Rank_info j).2.1] at hl
    have hu := triangleCount_le_choose_cutNbrs G (c j)
    change triangleCount G (c j) ≤ (N (c j)).card.choose 2 at hu
    have hEq : triangleCount G (c j) = (N (c j)).card.choose 2 := by
      rw [hEqD] at hu ⊢
      omega
    have hcl := closed_clique_of_triangle_cap G (c j) hEq
    have hNbr : N (c j) ⊆ P := by
      intro v hv
      apply two_triangle_count_is_high G
      have hL := clique_triangle_lower G (insert (c j) (N (c j))) v (mem_insert_of_mem hv) hcl
      rw [card_insert_of_notMem (fun h => G.irrefl (mem_cutNbrs.1 h)),hEqD,
        show j.val+3+1-1 = j.val+3 by omega] at hL
      exact (show 2 ≤ (3 : ℕ).choose 2 by decide).trans
        ((Nat.choose_le_choose 2 (by omega)).trans hL)
    exact ⟨hEqD,hcl,hNbr⟩
  refine ⟨e,m,c,fun j => (e (slot j)).prop,?_,hCenters,?_⟩
  · intro i
    unfold fortyDegree
    by_cases hi : i.val < 37
    · rw [if_pos hi]
      unfold caps39Degree
      by_cases h34 : i.val = 34
      · rw [if_pos h34]
        let ee : Fin h ↪ V := ⟨fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h)⟩
        have hR := hRank i hi
        rw [h34] at hR
        exact forty_rank36_upgrade G hn h ee i h34 (fun j hj => hMono j i hj hi) hR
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
          have hai : slot j = i := Fin.ext hr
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
  · intro i j hi hj hAdj
    by_cases he : i = j
    · exact G.irrefl (he ▸ hAdj)
    · have h1 := hCenters i hi
      have h2 := hCenters j hj
      exact nonadj_simplicial_centers_of_degree_ne G (c i) (c j) h1.2.1 h2.2.1
        (fun h => he (Fin.ext (by rw [h1.1,h2.1] at h; omega))) hAdj

#print axioms forty_rank36_upgrade
#print axioms exists_forty_ranked_cap_family
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_forty_low_plan (G : SimpleGraph V) (hc : G.Connected)
    (hN : 3 < Fintype.card V) (hshape : CanonicalShape G) :
    ∃ A B : Finset V,
      Disjoint A B ∧ (A ∪ B) ⊆ lowTwo G ∧
      (lowTwo G).card = A.card + 2*B.card ∧
      (∀ a ∈ A∪B, ∀ b ∈ A∪B, a ∉ cutNbrs G b) ∧
      (∀ v ∈ A, ((highVertices G) ∩ cutNbrs G v).card ≤ 2) ∧
      (∀ v ∈ B, ((highVertices G) ∩ cutNbrs G v).card ≤ 1) := by
  classical
  let e := Fintype.equivFin V
  obtain ⟨A,B,hd,hsub,hcard,hind,hpartner⟩ :=
    select_low_singletons_and_pairs (cutNbrs G) (lowTwo G) (fun v => (e v).val)
      (Fin.val_injective.comp e.injective)
      (fun _ _ h => mem_cutNbrs.2 (mem_cutNbrs.1 h).symm)
      (fun v h => G.irrefl (mem_cutNbrs.1 h))
      (lowTwo_at_most_one_low_neighbor G hc hN hshape)
  refine ⟨A,B,hd,hsub,hcard,hind,?_,?_⟩
  · intro v hv
    exact (card_le_card inter_subset_right).trans ((mem_lowTwo.1 (hsub (mem_union_left _ hv))).le)
  · intro v hv
    obtain ⟨w,hwD,hwN⟩ := hpartner v hv
    have hn : w ∉ highVertices G := by
      intro h
      have := mem_highVertices.1 h
      rw [mem_lowTwo.1 hwD] at this
      omega
    have hs : (highVertices G) ∩ cutNbrs G v ⊆ (cutNbrs G v).erase w := by
      intro y hy
      obtain ⟨hyP,hyN⟩ := mem_inter.mp hy
      exact mem_erase.mpr ⟨fun e => hn (e ▸ hyP),hyN⟩
    have hh := card_le_card hs
    rw [card_erase_of_mem hwN,mem_lowTwo.1 (hsub (mem_union_right _ hv))] at hh
    exact hh

theorem only_low_singletons (G : SimpleGraph V) (hshape : CanonicalShape G) (A : Finset V)
    (he : A = lowTwo G)
    (hind : ∀ a ∈ A, ∀ b ∈ A, a ∉ cutNbrs G b) :
    ∀ a ∈ A, cutNbrs G a ⊆ highVertices G ∧
      G.IsClique (↑(insert a (cutNbrs G a)) : Set V) := by
  classical
  intro a ha
  have hLow : a ∈ lowTwo G := he ▸ ha
  have hDeg := mem_lowTwo.1 hLow
  have hPos := lowTwo_pos_of_canonical G hshape hLow
  have haP : a ∉ highVertices G := by
    intro hh
    have hd := mem_highVertices.1 hh
    omega
  have hcnt := positive_nonhigh_count_one G a hPos haP
  have hCap : triangleCount G a = (cutNbrs G a).card.choose 2 := by
    rw [hDeg,hcnt]; decide
  have hcl := closed_clique_of_triangle_cap G a hCap
  refine ⟨?_,hcl⟩
  intro x hx
  have hcPos : 0 < triangleCount G x := by
    have hl := clique_triangle_lower G (insert a (cutNbrs G a)) x (mem_insert_of_mem hx) hcl
    rw [card_insert_of_notMem (fun h => G.irrefl (mem_cutNbrs.1 h)),hDeg] at hl
    have h1 : 1 ≤ triangleCount G x := by simpa only [show ((2+1-1 : ℕ).choose 2) = 1 by decide] using hl
    omega
  have hMin := pos_triangle_degree_ge_two G x hcPos
  by_contra hh
  have h3 : ¬ 3 ≤ (cutNbrs G x).card := fun h => hh (mem_highVertices.2 h)
  have hl : x ∈ lowTwo G := mem_lowTwo.2 (by omega)
  exact hind x (he.symm ▸ hl) a ha hx

#print axioms only_low_singletons
end Wowii384b.Kernel
