/- SPDX-License-Identifier: MIT -/
import Mathlib.Tactic
import Mathlib.Data.Finset.Card

namespace CompositePrismCut
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

def prismAdj (A : Bool→α→α→Prop) (v w : Bool×α) : Prop :=
  (v.1=w.1 ∧ A v.1 v.2 w.2) ∨ (v.1≠w.1 ∧ v.2=w.2)

def OneCross (A : Bool→α→α→Prop) (f : Bool×α→Bool) : Prop :=
  ∀ v w z, prismAdj A v w → prismAdj A v z → f v≠f w → f v≠f z → w=z

noncomputable def same (f : Bool×α→Bool) (q : Bool) : Finset α :=
  univ.filter fun x=>f (false,x)=q ∧ f (true,x)=q

def Split (f : Bool×α→Bool) (x : α) : Prop := f (false,x)≠f (true,x)

omit [DecidableEq α] in
theorem same_mem (f : Bool×α→Bool) (q : Bool) (x : α) :
    x∈same f q ↔ ∀ b, f (b,x)=q := by
  simp only [same,mem_filter,mem_univ,true_and]
  exact ⟨fun h b=>by cases b <;> simp [h],fun h=>⟨h false,h true⟩⟩

omit [Fintype α] [DecidableEq α] in
theorem split_same_layer {A : Bool→α→α→Prop} {f : Bool×α→Bool}
    (hcross:OneCross A f) (x y : α) (b : Bool) (hx:Split f x) (ha:A b x y) :
    f (b,x)=f (b,y) := by
  by_contra hne
  have hsplit : f (b,x)≠f (!b,x) := by cases b <;> simp_all [Split,ne_comm]
  have he := hcross (b,x) (b,y) (!b,x)
    (Or.inl ⟨rfl,ha⟩) (Or.inr ⟨by change b≠ !b;cases b <;> decide,rfl⟩) hne hsplit
  exact (by cases b <;> decide : b≠ !b) (congrArg Prod.fst he)

omit [Fintype α] [DecidableEq α] in
theorem split_orientation {A : Bool→α→α→Prop} {f : Bool×α→Bool}
    (hcross:OneCross A f) (hcover:∀ x y, x≠y→∀ b,A b x y ∨ A (!b) x y)
    (x y : α) (hx:Split f x) (hy:Split f y) : ∀ b, f (b,x)=f (b,y) := by
  have h0 : f (false,x)=f (false,y) := by
    by_contra hne
    have hxy : x≠y := fun h=>hne (congrArg (fun z=>f (false,z)) h)
    have h1 : f (true,x)≠f (true,y) := by
      unfold Split at hx hy
      cases hfx : f (false,x) <;> cases hfy : f (false,y) <;>
        cases htx : f (true,x) <;> cases hty : f (true,y) <;> simp_all
    rcases hcover x y hxy false with h|h
    · exact hne (split_same_layer hcross x y false hx h)
    · exact h1 (split_same_layer hcross x y true hx h)
  intro b
  cases b
  · exact h0
  · unfold Split at hx hy
    cases hfx : f (false,x) <;> cases hfy : f (false,y) <;>
      cases htx : f (true,x) <;> cases hty : f (true,y) <;> simp_all

omit [DecidableEq α] in
theorem same_disjoint (f : Bool×α→Bool) (q : Bool) : Disjoint (same f q) (same f (!q)) := by
  apply disjoint_left.mpr
  intro x hx hy
  have h1 := (same_mem f q x).mp hx false
  have h2 := (same_mem f (!q) x).mp hy false
  exact (by cases q <;> decide : q≠ !q) (h1.symm.trans h2)

omit [DecidableEq α] in
theorem opposite_card_le_two {A : Bool→α→α→Prop} {f : Bool×α→Bool}
    (hcross:OneCross A f) (hcover:∀ x y,x≠y→∀ b,A b x y ∨ A (!b) x y)
    (q : Bool) (x : α) (hx:x∈same f q) : (same f (!q)).card≤2 := by
  classical
  let S:=same f (!q)
  let slot : α→Bool := fun y=>if A false x y then false else true
  have hxy (y) (hy:y∈S) : x≠y := by
    intro he; subst y
    exact disjoint_left.mp (same_disjoint f q) hx hy
  have hadj (y) (hy:y∈S) : A (slot y) x y := by
    unfold slot
    split
    · assumption
    · exact (hcover x y (hxy y hy) false).resolve_left (by assumption)
  have hcard : (S.image slot).card=S.card := by
    apply card_image_of_injOn
    intro y hy z hz he
    have h1 := hadj y hy
    have h2 := hadj z hz
    rw [←he] at h2
    have hfy := (same_mem f (!q) y).mp hy (slot y)
    have hfz := (same_mem f (!q) z).mp hz (slot y)
    have hfx := (same_mem f q x).mp hx (slot y)
    have hn1 : f (slot y,x)≠f (slot y,y) := by rw [hfx,hfy];cases q <;> decide
    have hn2 : f (slot y,x)≠f (slot y,z) := by rw [hfx,hfz];cases q <;> decide
    exact congrArg Prod.snd (hcross (slot y,x) (slot y,y) (slot y,z)
      (Or.inl ⟨rfl,h1⟩) (Or.inl ⟨rfl,h2⟩) hn1 hn2)
  rw [←hcard]
  simpa using card_le_card (subset_univ (S.image slot))

noncomputable def nbrs (A : Bool→α→α→Prop) (b : Bool) (x : α) : Finset α := by
  classical exact univ.filter (A b x)

omit [DecidableEq α] in
theorem nbrs_mem (A : Bool→α→α→Prop) (b : Bool) (x y : α) : y∈nbrs A b x ↔ A b x y := by
  classical simp [nbrs]

theorem bool_eq_not_of_ne (a b : Bool) (h : a≠b) : a= !b := by
  cases a <;> cases b <;> simp_all

theorem no_same_with_split {A : Bool→α→α→Prop} {f : Bool×α→Bool} (d:ℕ)
    (hcross:OneCross A f) (hcover:∀ x y,x≠y→∀ b,A b x y ∨ A (!b) x y)
    (hsym:∀ b x y,A b x y→A b y x) (hloop:∀ b x,¬A b x x)
    (hdeg:∀ b x,(nbrs A b x).card=d) (hd:4≤d)
    (z : α) (hz:Split f z) (q : Bool) : same f q=∅ := by
  classical
  by_contra hne
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hne
  let b:=if f (false,z)=q then true else false
  have hzb : f (b,z)≠q := by
    unfold b
    split
    · rename_i h
      unfold Split at hz
      exact fun he=>hz (h.trans he.symm)
    · assumption
  have hno (y:α) (hy:Split f y) : ¬A b x y := by
    intro ha
    have he := split_same_layer hcross y x b hy (hsym b x y ha)
    have hor := split_orientation hcross hcover y z hy hz b
    exact hzb (hor.symm.trans (he.trans ((same_mem f q x).mp hx b)))
  have hsub : nbrs A b x ⊆ (same f q ∪ same f (!q)).erase x := by
    intro y hy
    have ha := (nbrs_mem A b x y).mp hy
    have hxy : y≠x := fun he=>hloop b x (he ▸ ha)
    have hn : ¬Split f y := fun h=>hno y h ha
    unfold Split at hn
    push Not at hn
    apply mem_erase.mpr
    refine ⟨hxy,?_⟩
    apply mem_union.mpr
    by_cases h : f (false,y)=q
    · exact Or.inl ((same_mem f q y).mpr (fun c=>by cases c <;> simp_all))
    · right
      apply (same_mem f (!q) y).mpr
      have h0 := bool_eq_not_of_ne _ _ h
      intro c;cases c
      · exact h0
      · exact hn.symm.trans h0
  have hxc : x∈same f q ∪ same f (!q) := mem_union_left _ hx
  have hdle := card_le_card hsub
  rw [hdeg,card_erase_of_mem hxc,card_union_of_disjoint (same_disjoint f q)] at hdle
  by_cases hother : (same f (!q)).Nonempty
  · obtain ⟨y,hy⟩ := hother
    have h1 := opposite_card_le_two hcross hcover q x hx
    have h2 := opposite_card_le_two hcross hcover (!q) y hy
    simp only [Bool.not_not] at h2
    omega
  · have hzcard : (same f (!q)).card=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hother)
    have hsub' : same f q ⊆ nbrs A (!b) z := by
      intro y hy
      have hyq := (same_mem f q y).mp hy
      have hzy : z≠y := by intro he; subst y; exact hz ((hyq false).trans (hyq true).symm)
      have hbad : ¬A b z y := by
        intro ha; exact hzb ((split_same_layer hcross z y b hz ha).trans (hyq b))
      exact (nbrs_mem A (!b) z y).mpr ((hcover z y hzy b).resolve_left hbad)
    have hl := card_le_card hsub'
    rw [hdeg] at hl
    omega

/-- A genuine nontrivial matching cut in a regular complementary prism
must be the split into its two layers. -/
theorem unique_layer_cut {A : Bool→α→α→Prop} {f : Bool×α→Bool} (d:ℕ)
    (hcross:OneCross A f) (hcover:∀ x y,x≠y→∀ b,A b x y ∨ A (!b) x y)
    (hsym:∀ b x y,A b x y→A b y x) (hloop:∀ b x,¬A b x x)
    (hdeg:∀ b x,(nbrs A b x).card=d) (hd:4≤d) (hn:5≤Fintype.card α)
    (hnontrivial:∃ v w,f v≠f w) :
    ∃ q:Bool,∀ x, f (false,x)=q ∧ f (true,x)= !q := by
  classical
  by_cases hsplit : ∃ z,Split f z
  · obtain ⟨z,hz⟩ := hsplit
    have hall (x:α) : Split f x := by
      by_contra h
      have he : f (false,x)=f (true,x) := by simpa [Split] using h
      let q:=f (false,x)
      have hx : x∈same f q := (same_mem f q x).mpr (fun b=>by cases b <;> simp [q,he])
      rw [no_same_with_split d hcross hcover hsym hloop hdeg hd z hz q] at hx
      simp at hx
    refine ⟨f (false,z),fun x=>⟨split_orientation hcross hcover x z (hall x) hz false,?_⟩⟩
    have he := split_orientation hcross hcover x z (hall x) hz true
    rw [he]
    unfold Split at hz
    cases hf:f (false,z) <;> cases ht:f (true,z) <;> simp_all
  · push Not at hsplit
    obtain ⟨⟨b,x⟩,⟨c,y⟩,hne⟩ := hnontrivial
    let q:=f (b,x)
    have hx : x∈same f q := by
      apply (same_mem f q x).mpr
      have he : f (false,x)=f (true,x) := by simpa [Split] using hsplit x
      intro t; cases b <;> cases t <;> simp [q,he]
    have hy : y∈same f (!q) := by
      apply (same_mem f (!q) y).mpr
      have he : f (false,y)=f (true,y) := by simpa [Split] using hsplit y
      have hp:f (c,y)= !q := by
        dsimp [q];cases hf:f (b,x) <;> cases ht:f (c,y) <;> simp_all
      intro t;cases c <;> cases t <;> simp_all
    have h1 := opposite_card_le_two hcross hcover q x hx
    have h2 := opposite_card_le_two hcross hcover (!q) y hy
    simp only [Bool.not_not] at h2
    have hcov : same f q ∪ same f (!q)=univ := by
      ext z
      simp only [mem_univ,iff_true]
      have he : f (false,z)=f (true,z) := by simpa [Split] using hsplit z
      apply mem_union.mpr
      by_cases h : f (false,z)=q
      · exact Or.inl ((same_mem f q z).mpr (fun b=>by cases b <;> simp_all))
      · right
        apply (same_mem f (!q) z).mpr
        have h0 := bool_eq_not_of_ne _ _ h
        intro b;cases b
        · exact h0
        · exact he.symm.trans h0
    have hcard := card_union_of_disjoint (same_disjoint f q)
    rw [hcov,card_univ] at hcard
    omega

#print axioms same_mem
#print axioms split_same_layer
#print axioms split_orientation
#print axioms same_disjoint
#print axioms opposite_card_le_two
#print axioms nbrs_mem
#print axioms no_same_with_split
#print axioms unique_layer_cut
end CompositePrismCut
