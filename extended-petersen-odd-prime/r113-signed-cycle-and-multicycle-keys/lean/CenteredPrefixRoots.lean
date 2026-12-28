/- SPDX-License-Identifier: MIT -/
import CenteredPrefixObstruction

namespace CenteredPrefixRoots
open Finset SymmetricSupportCapacity CenteredPrefixObstruction

def doubleFold (h x : ℕ) : ℕ :=
  let r := (2*x)%(8*h+5)
  min r (8*h+5-r)

theorem twice_mod (h x : ℕ) (hx : x<8*h+5) :
    (2*x)%(8*h+5)=if 2*x<8*h+5 then 2*x else 2*x-(8*h+5) := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

theorem halfPoints_iff (h s x : ℕ) (hs : 0<s) (hsk : s≤2*h+1) :
    x∈halfPoints h s ↔ x<8*h+5 ∧ doubleFold h x=s := by
  constructor
  · intro hm
    by_cases he : s%2=0
    · simp only [halfPoints,he,if_true,mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl
      · have hx : s/2<8*h+5 := by omega
        refine ⟨hx,?_⟩
        simp only [doubleFold,twice_mod _ _ hx]
        split <;> simp only [Nat.min_def] <;> split <;> omega
      · have hx : 8*h+5-s/2<8*h+5 := by omega
        refine ⟨hx,?_⟩
        simp only [doubleFold,twice_mod _ _ hx]
        split <;> simp only [Nat.min_def] <;> split <;> omega
    · simp only [halfPoints,he,if_false,mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl
      · have hx : (8*h+5+s)/2<8*h+5 := by omega
        refine ⟨hx,?_⟩
        simp only [doubleFold,twice_mod _ _ hx]
        split <;> simp only [Nat.min_def] <;> split <;> omega
      · have hx : (8*h+5-s)/2<8*h+5 := by omega
        refine ⟨hx,?_⟩
        simp only [doubleFold,twice_mod _ _ hx]
        split <;> simp only [Nat.min_def] <;> split <;> omega
  · intro ⟨hx,heq⟩
    simp only [doubleFold,twice_mod _ _ hx] at heq
    by_cases he : s%2=0
    · simp only [halfPoints,he,if_true,mem_insert,mem_singleton]
      split at heq <;> simp only [Nat.min_def] at heq <;> split at heq <;> omega
    · simp only [halfPoints,he,if_false,mem_insert,mem_singleton]
      split at heq <;> simp only [Nat.min_def] at heq <;> split at heq <;> omega

/-- A centered point belongs precisely when its doubled residue has folded
length in the prefix. This is the exact modular ±s/2 criterion. -/
theorem centeredSupport_iff (h x : ℕ) : x∈centeredSupport h ↔ x<8*h+5 ∧ doubleFold h x∈Icc 1 (2*h+1) := by
  constructor
  · intro hx
    obtain ⟨s,hs,hm⟩:=mem_biUnion.mp hx
    have hs' := mem_Icc.mp hs
    obtain ⟨hbound,heq⟩:=(halfPoints_iff h s x (by omega) hs'.2).mp hm
    exact ⟨hbound,heq.symm ▸ hs⟩
  · intro ⟨hx,hm⟩
    have hb := mem_Icc.mp hm
    exact mem_biUnion.mpr ⟨doubleFold h x,hm,(halfPoints_iff h _ x (by omega) hb.2).mpr ⟨hx,rfl⟩⟩

theorem no_prefix_centered_modular (h : ℕ) (f : Fin (2*h+1)→ℕ×ℕ)
    (hf : Function.Injective (endpoint f))
    (hH : ∀ i, (f i).1<8*h+5 ∧ doubleFold h (f i).1∈Icc 1 (2*h+1) ∧
      (f i).2<8*h+5 ∧ doubleFold h (f i).2∈Icc 1 (2*h+1))
    (hT : ∀ i,foldDist h (f i).1 (f i).2∈highLengths h) : False := by
  apply no_prefix_centered_matching h f hf _ hT
  intro i
  obtain ⟨h1,h2,h3,h4⟩:=hH i
  exact ⟨(centeredSupport_iff h _).mpr ⟨h1,h2⟩,(centeredSupport_iff h _).mpr ⟨h3,h4⟩⟩

#print axioms twice_mod
#print axioms halfPoints_iff
#print axioms centeredSupport_iff
#print axioms no_prefix_centered_modular
end CenteredPrefixRoots
