/- SPDX-License-Identifier: MIT -/
import MixedBlockExposure
import Mathlib.Data.Finset.Card

namespace MixedPoolGrouping
open Finset MixedBlockExposure FiniteSparsity

variable {k : ℕ}

/-- Positions for consecutive four-element groups in the pool's own index
space; at most two positions remain when the pool cardinality is even. -/
def groupPos (N : ℕ) (p : Fin (N/4)×Fin 4) : Fin N :=
  ⟨4*p.1.val+p.2.val,by have :=p.1.isLt;have :=p.2.isLt;omega⟩

def tailPos (N : ℕ) (i : Fin (N%4)) : Fin N :=
  ⟨4*(N/4)+i.val,by have :=i.isLt;omega⟩

theorem groupPos_inj (N : ℕ) : Function.Injective (groupPos N) := by
  intro p q he
  have h := congrArg Fin.val he
  change 4*p.1.val+p.2.val=4*q.1.val+q.2.val at h
  have hp := p.2.isLt
  have hq := q.2.isLt
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem tailPos_inj (N : ℕ) : Function.Injective (tailPos N) := by
  intro i j he
  have h:=congrArg Fin.val he
  change 4*(N/4)+i.val=4*(N/4)+j.val at h
  exact Fin.ext (by omega)

theorem group_tail_disjoint (N : ℕ) (p : Fin (N/4)×Fin 4) (j : Fin (N%4)) :
    groupPos N p≠tailPos N j := by
  intro he
  have h:=congrArg Fin.val he
  change 4*p.1.val+p.2.val=4*(N/4)+j.val at h
  have :=p.1.isLt
  have :=p.2.isLt
  omega

theorem position_partition (N : ℕ) (j : Fin N) :
    (∃ p,groupPos N p=j) ∨ (∃ i,tailPos N i=j) := by
  by_cases h : j.val<4*(N/4)
  · let p : Fin (N/4)×Fin 4 := (⟨j.val/4,by omega⟩,⟨j.val%4,by omega⟩)
    exact Or.inl ⟨p,Fin.ext (by dsimp [p,groupPos];omega)⟩
  · let i : Fin (N%4) := ⟨j.val-4*(N/4),by have :=j.isLt;omega⟩
    exact Or.inr ⟨i,Fin.ext (by dsimp [i,tailPos];omega)⟩

theorem even_tail (N : ℕ) (h : Even N) : N%4=0 ∨ N%4=2 := by
  obtain ⟨t,ht⟩:=h
  omega

noncomputable def poolEquiv (M : Finset (Fin k)) : Fin M.card ≃ M :=
  (M.equivFin).symm

noncomputable def poolPos (M : Finset (Fin k)) (p : Fin (M.card/4)×Fin 4) : M :=
  poolEquiv M (groupPos M.card p)

theorem poolPos_inj (M : Finset (Fin k)) : Function.Injective (poolPos M) :=
  (poolEquiv M).injective.comp (groupPos_inj M.card)

noncomputable def assignedGroup (M : Finset (Fin k)) (σ : Equiv.Perm M)
    (p : Fin (M.card/4)×Fin 4) : Fin k := (σ (poolPos M p)).val

noncomputable def assignedTail (M : Finset (Fin k)) (σ : Equiv.Perm M)
    (i : Fin (M.card%4)) : Fin k := (σ (poolEquiv M (tailPos M.card i))).val

theorem group_inj (M : Finset (Fin k)) (σ : Equiv.Perm M) :
    Function.Injective (assignedGroup M σ) :=
  Subtype.val_injective.comp (σ.injective.comp (poolPos_inj M))

theorem tail_inj (M : Finset (Fin k)) (σ : Equiv.Perm M) :
    Function.Injective (assignedTail M σ) :=
  Subtype.val_injective.comp (σ.injective.comp ((poolEquiv M).injective.comp (tailPos_inj M.card)))

theorem assigned_disjoint (M : Finset (Fin k)) (σ : Equiv.Perm M)
    (p : Fin (M.card/4)×Fin 4) (i : Fin (M.card%4)) :
    assignedGroup M σ p≠assignedTail M σ i := by
  intro he
  exact group_tail_disjoint M.card p i ((poolEquiv M).injective (σ.injective (Subtype.ext he)))

theorem assigned_partition (M : Finset (Fin k)) (σ : Equiv.Perm M) (x : Fin k) :
    x∈M ↔ (∃ p,assignedGroup M σ p=x) ∨ (∃ i,assignedTail M σ i=x) := by
  constructor
  · intro hx
    let j := (poolEquiv M).symm (σ.symm ⟨x,hx⟩)
    obtain ⟨p,hp⟩|⟨i,hi⟩:=position_partition M.card j
    · left
      refine ⟨p,?_⟩
      unfold assignedGroup poolPos
      rw [hp]
      simp [j]
    · right
      refine ⟨i,?_⟩
      unfold assignedTail
      rw [hi]
      simp [j]
  · rintro (⟨p,rfl⟩|⟨i,rfl⟩)
    · exact (σ (poolPos M p)).property
    · exact (σ (poolEquiv M (tailPos M.card i))).property

/-- Use the actual permutation sparsity theorem on a finite pool of mixed
adjacent-pair indices, without assuming the labels were consecutive. The
result groups the pool into four-element blocks and a tail of size zero/two.
Every signed residue, including zero for bad walks, hits fewer than r groups. -/
theorem sparse_pool (M : Finset (Fin k)) (χ : Fin k→Bool) (r : ℕ)
    (hN : 0<M.card) (hr : 8*r≤M.card)
    (hBudget : (4*k+1)*256^r<r.factorial) :
    ∃ σ : Equiv.Perm M,
      (∀ t : ZMod (4*k+1),
        (hitSet (events k (poolPos M) (fun a : M=>a.val) (fun a : M=>χ a.val)) t σ).card<r)
      ∧ Function.Injective (assignedGroup M σ)
      ∧ Function.Injective (assignedTail M σ)
      ∧ (∀ p i,assignedGroup M σ p≠assignedTail M σ i)
      ∧ (∀ x,x∈M ↔ (∃ p,assignedGroup M σ p=x) ∨ (∃ i,assignedTail M σ i=x)) := by
  classical
  have hN' : 0<Fintype.card M := by simpa using hN
  have hr' : 8*r≤Fintype.card M := by simpa using hr
  obtain ⟨σ,hσ⟩:=sparse_blocks k (poolPos M) (poolPos_inj M) Subtype.val Subtype.val_injective (fun a : M=>χ a.val) r hN' hr' hBudget
  exact ⟨σ,hσ,group_inj M σ,tail_inj M σ,assigned_disjoint M σ,assigned_partition M σ⟩

#print axioms groupPos_inj
#print axioms tailPos_inj
#print axioms group_tail_disjoint
#print axioms position_partition
#print axioms even_tail
#print axioms group_inj
#print axioms tail_inj
#print axioms assigned_disjoint
#print axioms assigned_partition
#print axioms sparse_pool
end MixedPoolGrouping
