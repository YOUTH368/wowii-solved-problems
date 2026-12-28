/- SPDX-License-Identifier: MIT -/
import ThreeMAllocation
namespace PrimaryBlocks
open Finset

def ShortBlock (n:ℕ) (B:Finset ℕ) : Prop :=
  ∃ u a b d e, u≠a ∧ u≠b ∧ a≠b ∧ B={u,a,b} ∧ n.Coprime u ∧
    3≤d ∧ 3≤e ∧ Odd d ∧ Odd e ∧ d≠e ∧ d∣n ∧ e∣n ∧
    a=ThreeMBlocks.fold n (u*d) ∧ b=ThreeMBlocks.fold n (u*e) ∧
    7≤n/d ∧ 7≤n/e

def PrimaryBlock (n:ℕ) (B:Finset ℕ) : Prop := ThreeMBlocks.GoodBlock n B ∨ ShortBlock n B

def Partition (n:ℕ) (X:Finset ℕ) : Prop :=
  ∃ T:Finset (Finset ℕ), T.biUnion id=X ∧ (∀B∈T,PrimaryBlock n B) ∧
    ∀ A∈T,∀ B∈T,A≠B→Disjoint A B

theorem lift_old {n:ℕ} {X:Finset ℕ} (h:ThreeMBlocks.Partition n X):Partition n X := by
  obtain ⟨T,hT,hB,hdis⟩:=h
  exact ⟨T,hT,fun B h=>Or.inl (hB B h),hdis⟩

theorem singleton_block {n:ℕ} {B:Finset ℕ} (h:PrimaryBlock n B):Partition n B := by
  refine ⟨{B},by simp,?_,?_⟩
  · intro X hX
    exact (mem_singleton.mp hX).symm ▸ h
  · intro A hA C hC hn
    exact False.elim (hn ((mem_singleton.mp hA).trans (mem_singleton.mp hC).symm))

theorem union_partition {n:ℕ} {X Y:Finset ℕ} (hX:Partition n X) (hY:Partition n Y)
    (hdis:Disjoint X Y) : Partition n (X∪Y) := by
  obtain ⟨T,hT,hTB,hTD⟩:=hX
  obtain ⟨S,hS,hSB,hSD⟩:=hY
  refine ⟨T∪S,by
    rw [←hT,←hS]
    ext x
    simp only [mem_biUnion,mem_union]
    constructor
    · rintro ⟨a,h|h,hx⟩
      · exact Or.inl ⟨a,h,hx⟩
      · exact Or.inr ⟨a,h,hx⟩
    · rintro (⟨a,h,hx⟩|⟨a,h,hx⟩)
      · exact ⟨a,Or.inl h,hx⟩
      · exact ⟨a,Or.inr h,hx⟩,?_,?_⟩
  · intro B hB
    exact (mem_union.mp hB).elim (hTB B) (hSB B)
  · intro A hA B hB hne
    rcases mem_union.mp hA with hA|hA <;> rcases mem_union.mp hB with hB|hB
    · exact hTD A hA B hB hne
    · apply hdis.mono
      · intro x hx;rw [←hT];exact mem_biUnion.mpr ⟨A,hA,hx⟩
      · intro x hx;rw [←hS];exact mem_biUnion.mpr ⟨B,hB,hx⟩
    · apply hdis.symm.mono
      · intro x hx;rw [←hS];exact mem_biUnion.mpr ⟨A,hA,hx⟩
      · intro x hx;rw [←hT];exact mem_biUnion.mpr ⟨B,hB,hx⟩
    · exact hSD A hA B hB hne

#print axioms lift_old
#print axioms singleton_block
#print axioms union_partition
end PrimaryBlocks
