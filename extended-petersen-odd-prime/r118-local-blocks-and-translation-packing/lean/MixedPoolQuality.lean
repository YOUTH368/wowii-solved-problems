/- SPDX-License-Identifier: MIT -/
import MixedPoolGrouping
import MixedEightActualBlock

namespace MixedPoolQuality
open Finset MixedPoolGrouping MixedBlockExposure FiniteSparsity
open MixedEightAntiConcentration MixedEightPartialSums MixedEightActualBlock

variable {k : ℕ}

noncomputable def groupChoice (M : Finset (Fin k)) (σ : Equiv.Perm M) (χ : Fin k→Bool)
    (b : Fin (M.card/4)) : Fin 4→Bool := fun i=>χ (assignedGroup M σ (b,i))

noncomputable def groupLabel (M : Finset (Fin k)) (σ : Equiv.Perm M) (b : Fin (M.card/4)) :
    Fin 4→Fin k := fun i=>assignedGroup M σ (b,i)

theorem groupLabel_inj (M : Finset (Fin k)) (σ : Equiv.Perm M) (b : Fin (M.card/4)) :
    Function.Injective (groupLabel M σ b) := by
  intro i j he
  exact congrArg Prod.snd (group_inj M σ he)

def validGroup (M : Finset (Fin k)) (σ : Equiv.Perm M) (χ : Fin k→Bool)
    (b : Fin (M.card/4)) : Prop :=
  ∀ s l : Fin 8,l≠0→intervalSum (groupChoice M σ χ b) (base k (groupLabel M σ b)) s l≠0

noncomputable def badGroups (M : Finset (Fin k)) (σ : Equiv.Perm M) (χ : Fin k→Bool) :
    Finset (Fin (M.card/4)) := by
  classical
  exact univ.filter (fun b=>¬validGroup M σ χ b)

noncomputable def diffGroups (M : Finset (Fin k)) (σ : Equiv.Perm M) (χ : Fin k→Bool)
    (t : V k) : Finset (Fin (M.card/4)) := by
  classical
  exact univ.filter (fun b=>validGroup M σ χ b ∧
    ∃ i j : Fin 8,vertex (groupChoice M σ χ b) (base k (groupLabel M σ b)) j-
      vertex (groupChoice M σ χ b) (base k (groupLabel M σ b)) i=t)

theorem window_eq (M : Finset (Fin k)) (σ : Equiv.Perm M) (χ : Fin k→Bool)
    (b : Fin (M.card/4)) (s l : Fin 8) :
    explicitWindow k (poolPos M) (fun a : M=>a.val) (fun a : M=>χ a.val) σ b (s,l)=
      intervalSum (groupChoice M σ χ b) (base k (groupLabel M σ b)) s l := rfl

theorem badGroups_eq (M : Finset (Fin k)) (σ : Equiv.Perm M) (χ : Fin k→Bool) :
    badGroups M σ χ=hitSet (events k (poolPos M) (fun a : M=>a.val) (fun a : M=>χ a.val)) 0 σ := by
  classical
  ext b
  unfold badGroups hitSet events validGroup
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro h
    push Not at h
    obtain ⟨s,l,hl,he⟩:=h
    exact ⟨(s,l),hl,(window_eq M σ χ b s l).trans he⟩
  · rintro ⟨⟨s,l⟩,hl,he⟩ h
    exact h s l hl ((window_eq M σ χ b s l).symm.trans he)

theorem diffGroups_subset (M : Finset (Fin k)) (σ : Equiv.Perm M) (χ : Fin k→Bool)
    (t : V k) (ht : t≠0) :
    diffGroups M σ χ t⊆hitSet (events k (poolPos M) (fun a : M=>a.val) (fun a : M=>χ a.val)) t σ := by
  classical
  intro b hb
  obtain ⟨_,⟨_,i,j,h⟩⟩:=mem_filter.mp hb
  have hne : i≠j := by
    intro he
    subst j
    exact ht (by simpa using h.symm)
  let l := j-i
  have hl : l≠0 := by intro he; exact hne (sub_eq_zero.mp he).symm
  apply mem_filter.mpr
  refine ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,⟨(i,l),hl,?_⟩⟩⟩
  rw [window_eq,interval_vertex,show i+l=j by dsimp [l]; abel,h]

/-- A sparse pool simultaneously bounds the number of invalid C8 blocks
and the number of retained blocks contributing any nonzero signed difference. -/
theorem sparse_valid_pool (M : Finset (Fin k)) (χ : Fin k→Bool) (r : ℕ)
    (hN : 0<M.card) (hr : 8*r≤M.card)
    (hBudget : (4*k+1)*256^r<r.factorial) :
    ∃ σ : Equiv.Perm M,
      (badGroups M σ χ).card<r ∧
      (∀ t : V k,t≠0→(diffGroups M σ χ t).card<r) ∧
      Function.Injective (assignedGroup M σ) ∧ Function.Injective (assignedTail M σ)
      ∧ (∀ p i,assignedGroup M σ p≠assignedTail M σ i)
      ∧ (∀ x,x∈M ↔ (∃ p,assignedGroup M σ p=x) ∨ (∃ i,assignedTail M σ i=x)) := by
  obtain ⟨σ,hs,hi,ht,hd,hc⟩:=sparse_pool M χ r hN hr hBudget
  refine ⟨σ,?_,?_,hi,ht,hd,hc⟩
  · rw [badGroups_eq]
    exact hs 0
  · intro t ht
    exact (card_le_card (diffGroups_subset M σ χ t ht)).trans_lt (hs t)

#print axioms groupLabel_inj
#print axioms badGroups_eq
#print axioms diffGroups_subset
#print axioms sparse_valid_pool
end MixedPoolQuality
