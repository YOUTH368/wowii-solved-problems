/- SPDX-License-Identifier: MIT -/
import FiniteSparsity
import Mathlib.Data.Fintype.Perm

namespace PermutationExposure
open Finset FiniteSparsity
variable {α : Type*} [Fintype α] [DecidableEq α]

def swapInput (i j : α) (σ : Equiv.Perm α) : Equiv.Perm α :=
    (Equiv.swap i j).trans σ

omit [Fintype α] in
theorem swapInput_at_j (i j : α) (σ : Equiv.Perm α) :
    swapInput i j σ j=σ i := by simp [swapInput,Equiv.swap_apply_right]

omit [Fintype α] in
theorem swapInput_twice (i j : α) (σ : Equiv.Perm α) :
    swapInput i j (swapInput i j σ)=σ := by
  apply Equiv.ext
  intro x
  simp [swapInput,Equiv.swap_apply_self]

omit [Fintype α] in
theorem swapInput_other {i j x : α} (σ : Equiv.Perm α) (hi : x≠i) (hj : x≠j) :
    swapInput i j σ x=σ x := by simp [swapInput,Equiv.swap_apply_of_ne_of_ne hi hj]

omit [Fintype α] in
/-- A swap encoding loses no information when its output records the
original image of the distinguished input. -/
theorem swap_encoding_injective (i : α) :
    Function.Injective (fun p : Equiv.Perm α×α => (swapInput i p.2 p.1,p.1 i)) := by
  rintro ⟨σ,j⟩ ⟨ρ,l⟩ he
  have h₁ : swapInput i j σ=swapInput i l ρ := congrArg Prod.fst he
  have h₂ : σ i=ρ i := congrArg Prod.snd he
  have hj : j=l := by
    apply (swapInput i j σ).injective
    rw [swapInput_at_j,h₁,swapInput_at_j,h₂]
  subst l
  have hσ := congrArg (swapInput i j) h₁
  rw [swapInput_twice,swapInput_twice] at hσ
  exact Prod.ext hσ rfl

/-- Exact finite conditional-exposure count. The allowed recorded image
list may depend on the swapped permutation. This covers conditions
where all other exposed slots retain their values. -/
theorem swap_count (G P : Finset (Equiv.Perm α)) (W : Finset α)
    (i : α) (A : Equiv.Perm α→Finset α) (C : ℕ)
    (hA : ∀ ρ∈P,(A ρ).card≤C)
    (hpres : ∀ σ∈G,∀ j∈W, swapInput i j σ∈P ∧ σ i∈A (swapInput i j σ)) :
    G.card*W.card≤P.card*C := by
  let target := P.biUnion (fun ρ=>(A ρ).image (fun v=>(ρ,v)))
  have htarget : target.card≤P.card*C := by
    apply card_biUnion_le_card_mul _ _ _
    intro ρ hρ
    exact card_image_le.trans (hA ρ hρ)
  have hc : (G ×ˢ W).card≤target.card := by
    apply card_le_card_of_injOn (fun p : Equiv.Perm α×α=>(swapInput i p.2 p.1,p.1 i))
    · rintro ⟨σ,j⟩ hsj
      have hmem := mem_product.mp hsj
      obtain ⟨hp,ha⟩:=hpres σ hmem.1 j hmem.2
      exact mem_biUnion.mpr ⟨_,hp,mem_image.mpr ⟨_,ha,rfl⟩⟩
    · exact (swap_encoding_injective i).injOn
  rw [card_product] at hc
  exact hc.trans htarget

variable {τ : Type*}

def oneSlotEvents (A : τ→α→Finset α) (t : τ) (i : α) : Finset (Equiv.Perm α) :=
    univ.filter (fun σ=>σ i∈A t i)

/-- For a uniformly sampled permutation, conditional on any previous
hit events of the one-slot kind, at most C allowed images remain for
the fresh slot i, and at least N-|J| positions are unexposed. -/
theorem oneSlot_step (A : τ→α→Finset α) (C : ℕ) (hA : ∀ t i,(A t i).card≤C)
    (t : τ) (J : Finset α) (i : α) (hi : i∉J) :
    (allHit (oneSlotEvents A) t (insert i J)).card*(Fintype.card α-J.card)≤
      (allHit (oneSlotEvents A) t J).card*C := by
  let W : Finset α := univ\J
  have hW : W.card=Fintype.card α-J.card := by simp [W,card_sdiff]
  rw [← hW]
  apply swap_count _ _ W i (fun _=>A t i) C
  · intro _ _
    exact hA t i
  · intro σ hσ j hj
    have hG := (mem_filter.mp hσ).2
    have hji : j∉J := (mem_sdiff.mp hj).2
    refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · intro x hx
      have hE := hG x (mem_insert_of_mem hx)
      have hVal : x≠i := fun he=>hi (he ▸ hx)
      have hVal' : x≠j := fun he=>hji (he ▸ hx)
      exact mem_filter.mpr ⟨mem_univ _,by rw [swapInput_other σ hVal hVal']; exact (mem_filter.mp hE).2⟩
    · exact (mem_filter.mp (hG i (mem_insert_self _ _))).2

theorem oneSlot_conditional (A : τ→α→Finset α) (C r : ℕ)
    (hA : ∀ t i,(A t i).card≤C) (hr : 2*r≤Fintype.card α) :
    Conditional (oneSlotEvents A) (2*C) (Fintype.card α) r := by
  intro t J i hJ hi
  have h := oneSlot_step A C hA t J i hi
  have hN : Fintype.card α≤2*(Fintype.card α-J.card):=by omega
  calc
    _ ≤ (allHit (oneSlotEvents A) t (insert i J)).card*(2*(Fintype.card α-J.card)) :=
      Nat.mul_le_mul_left _ hN
    _ = ((allHit (oneSlotEvents A) t (insert i J)).card*(Fintype.card α-J.card))*2 := by ac_rfl
    _ ≤ ((allHit (oneSlotEvents A) t J).card*C)*2 := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

variable [Fintype τ]
theorem oneSlot_sparse (A : τ→α→Finset α) (C r : ℕ) (hN : 0<Fintype.card α)
    (hA : ∀ t i,(A t i).card≤C) (hr : 2*r≤Fintype.card α)
    (hbudget : Fintype.card τ*(2*C)^r<r.factorial) :
    ∃ σ : Equiv.Perm α, ∀ t, (univ.filter (fun i=>σ i∈A t i)).card<r := by
  have hΩ : 0<Fintype.card (Equiv.Perm α) := Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩
  obtain ⟨σ,hσ⟩:=exists_sparse (oneSlotEvents A) (2*C) (Fintype.card α) r
    (oneSlot_conditional A C r hA hr) hN le_rfl hΩ hbudget
  exact ⟨σ,fun t=>by simpa [hitSet,oneSlotEvents] using hσ t⟩

#print axioms swapInput_at_j
#print axioms swapInput_twice
#print axioms swapInput_other
#print axioms swap_encoding_injective
#print axioms swap_count
#print axioms oneSlot_step
#print axioms oneSlot_conditional
#print axioms oneSlot_sparse
end PermutationExposure
