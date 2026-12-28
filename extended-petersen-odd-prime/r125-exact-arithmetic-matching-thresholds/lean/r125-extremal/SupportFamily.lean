/- SPDX-License-Identifier: MIT -/
import GapFormula
namespace SupportFamily
open Finset BooleanMeasure
variable {n : ℕ}

def isolated (T : Family n) : Family n :=
  T.filter fun A => ∀ B ∈ T, ¬ Disjoint A B

def transversals (I : Family n) : Family n :=
  univ.filter fun A => ∀ B ∈ I, ¬ Disjoint A B

def upward (I : Family n) : Family n :=
  univ.filter fun A => ∃ B ∈ I, B ⊆ A

def Intersecting (I : Family n) : Prop := ∀ A ∈ I, ∀ B ∈ I, ¬ Disjoint A B

theorem isolated_mem {T : Family n} {A : Cube n} :
    A ∈ isolated T ↔ A ∈ T ∧ ∀ B ∈ T, ¬ Disjoint A B := by simp [isolated]

theorem transversals_mem {I : Family n} {A : Cube n} :
    A ∈ transversals I ↔ ∀ B ∈ I, ¬ Disjoint A B := by simp [transversals]

theorem upward_mem {I : Family n} {A : Cube n} :
    A ∈ upward I ↔ ∃ B ∈ I, B ⊆ A := by simp [upward]

theorem iso_intersecting (T : Family n) : Intersecting (isolated T) := by
  intro A hA B hB
  exact (isolated_mem.mp hA).2 B (isolated_mem.mp hB).1

theorem trans_cover (T : Family n) : T ⊆ transversals (isolated T) := by
  intro A hA
  apply transversals_mem.mpr
  intro B hB hd
  exact (isolated_mem.mp hB).2 A hA hd.symm

theorem inter_iso {I : Family n} (hI : Intersecting I) :
    I ⊆ isolated (transversals I) := by
  intro A ha
  apply isolated_mem.mpr
  refine ⟨transversals_mem.mpr (hI A ha),?_⟩
  intro B hb hd
  exact transversals_mem.mp hb A ha hd.symm

theorem upward_inc (I : Family n) : Increasing (upward I) := by
  intro A ha B hAB
  obtain ⟨C,hC,hCA⟩:=upward_mem.mp ha
  exact upward_mem.mpr ⟨C,hC,hCA.trans hAB⟩

theorem subset_upward (I : Family n) : I ⊆ upward I := by
  intro A ha
  exact upward_mem.mpr ⟨A,ha,by rfl⟩

theorem upward_intersecting {I : Family n} (hI : Intersecting I) :
    Intersecting (upward I) := by
  intro A ha B hb hd
  obtain ⟨C,hc,hca⟩:=upward_mem.mp ha
  obtain ⟨D,hd',hdb⟩:=upward_mem.mp hb
  exact hI C hc D hd' (hd.mono hca hdb)

theorem trans_upward (I : Family n) : transversals (upward I) = transversals I := by
  ext A
  simp only [transversals_mem]
  constructor
  · intro h B hb
    exact h B (subset_upward I hb)
  · intro h B hb hd
    obtain ⟨C,hc,hcb⟩:=upward_mem.mp hb
    exact h C hc (hd.mono_right hcb)

theorem inter_proper {I : Family n} (hI : Intersecting I) : I ≠ univ := by
  intro he
  have h : (∅:Cube n) ∈ I := he ▸ mem_univ _
  exact hI _ h _ h (by simp)

theorem trans_dual {I : Family n} (hI : Increasing I) :
    transversals I = dual I := by
  ext A
  simp only [transversals_mem,dual_mem]
  constructor
  · intro h ha
    exact h _ ha (disjoint_left.mpr (fun i hi hj => (mem_compl.mp hj) hi))
  · intro h B hb hd
    apply h
    apply hI B hb
    intro i hi
    exact mem_compl.mpr (fun ha => disjoint_left.mp hd ha hi)

theorem inter_disj_single {S : Cube n} (h : Intersecting (disj S)) :
    S.card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  by_contra hn
  have ha' : {a} ∈ disj S := disj_mem _ _ |>.mpr ⟨a,ha,mem_singleton_self _⟩
  have hb' : {b} ∈ disj S := disj_mem _ _ |>.mpr ⟨b,hb,mem_singleton_self _⟩
  exact h _ ha' _ hb' (by simpa using hn)

theorem disj_single_eq_conj {S : Cube n} (h : S.Nonempty) (hc:S.card≤1) :
    disj S=conj S := by
  ext A
  simp only [disj_mem,conj_mem]
  constructor
  · rintro ⟨a,ha,haA⟩ b hb
    have hba := card_le_one.mp hc b hb a ha
    exact hba.symm ▸ haA
  · intro hS
    obtain ⟨a,ha⟩:=h
    exact ⟨a,ha,hS ha⟩

#print axioms isolated_mem
#print axioms iso_intersecting
#print axioms trans_cover
#print axioms inter_iso
#print axioms upward_inc
#print axioms subset_upward
#print axioms upward_intersecting
#print axioms trans_upward
#print axioms inter_proper
#print axioms trans_dual
#print axioms inter_disj_single
#print axioms disj_single_eq_conj
end SupportFamily
