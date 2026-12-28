/- SPDX-License-Identifier: MIT -/
import DifferenceBudget
import Mathlib.Data.ZMod.Basic

namespace MonoDifferenceInventory
open Finset DifferenceBudget TranslationDegrees MonoPairExposure

abbrev V (k : ℕ) := ZMod (4*k+1)
def pairLengths (a b : ℕ) : Finset ℕ := {a,a+1,b,b+1}

theorem signed_length_unique (k l m : ℕ) (hl : 1≤l ∧ l≤2*k) (hm : 1≤m ∧ m≤2*k)
    (δ : V k) (hL : δ=(l:V k) ∨ δ= -(l:V k)) (hM : δ=(m:V k) ∨ δ= -(m:V k)) :
    l=m := by
  have hp : ∀ a b : ℕ, a≤2*k → b≤2*k → (a:V k)=(b:V k)→a=b := by
    intro a b ha hb he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hv
    exact hv
  have hn : ∀ a b : ℕ, 1≤a → a≤2*k → 1≤b → b≤2*k → (a:V k)≠ -(b:V k) := by
    intro a b ha ha' hb hb' he
    have hsum : ((a+b:ℕ):V k)=0 := by push_cast; rw [he]; simp
    have hv:=congrArg ZMod.val hsum
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hv
    omega
  rcases hL with hL|hL <;> rcases hM with hM|hM
  · exact hp l m hl.2 hm.2 (hL.symm.trans hM)
  · exact False.elim (hn l m hl.1 hl.2 hm.1 hm.2 (hL.symm.trans hM))
  · exact False.elim (hn m l hm.1 hm.2 hl.1 hl.2 (hM.symm.trans hL))
  · exact hp l m hl.2 hm.2 (neg_injective (hL.symm.trans hM))

theorem mono_edge_inventory (k a b : ℕ) (δ : V k)
    (hδ : δ∈monoEdges (a:V k) (b:V k) 1) :
    ∃ l∈pairLengths a b,δ=(l:V k) ∨ δ= -(l:V k) := by
  simp only [monoEdges,mem_insert,mem_singleton] at hδ
  rcases hδ with h|h|h|h|h|h|h|h
  · exact ⟨a,by simp [pairLengths],Or.inl h⟩
  · exact ⟨a,by simp [pairLengths],Or.inr h⟩
  · exact ⟨a+1,by simp [pairLengths],Or.inl (by simpa using h)⟩
  · exact ⟨a+1,by simp [pairLengths],Or.inr (by simpa using h)⟩
  · exact ⟨b,by simp [pairLengths],Or.inl h⟩
  · exact ⟨b,by simp [pairLengths],Or.inr h⟩
  · exact ⟨b+1,by simp [pairLengths],Or.inl (by simpa using h)⟩
  · exact ⟨b+1,by simp [pairLengths],Or.inr (by simpa using h)⟩

variable {T : Type*} [Fintype T] [DecidableEq T]

def edgeTags (k : ℕ) (A B : T→ℕ) (δ : V k) : Finset T :=
    univ.filter (fun t=>δ∈monoEdges (A t:V k) (B t:V k) 1)

def diagTags (k : ℕ) (A B : T→ℕ) (δ : V k) : Finset T :=
    univ.filter (fun t=>diagonalHit (A t:V k) (B t:V k) 1 δ)

/-- Distinct mono-pair blocks have disjoint direction inventories; a
fixed nonzero signed target can therefore hit at most one original edge
block (even when some diagonals collide). -/
theorem edgeTags_card (k : ℕ) (A B : T→ℕ) (δ : V k)
    (hA : ∀ t,1≤A t ∧ A t+1≤2*k) (hB : ∀ t,1≤B t ∧ B t+1≤2*k)
    (hd : ∀ t u,t≠u→Disjoint (pairLengths (A t) (B t)) (pairLengths (A u) (B u))) :
    (edgeTags k A B δ).card≤1 := by
  apply card_le_one.mpr
  intro t ht u hu
  by_contra hne
  obtain ⟨a,ha,hδa⟩:=mono_edge_inventory k (A t) (B t) δ (mem_filter.mp ht).2
  obtain ⟨b,hb,hδb⟩:=mono_edge_inventory k (A u) (B u) δ (mem_filter.mp hu).2
  have habounds : 1≤a ∧ a≤2*k := by
    have ha' := hA t
    have hb' := hB t
    simp only [pairLengths,mem_insert,mem_singleton] at ha
    rcases ha with h|h|h|h <;> omega
  have hbbounds : 1≤b ∧ b≤2*k := by
    have ha' := hA u
    have hb' := hB u
    simp only [pairLengths,mem_insert,mem_singleton] at hb
    rcases hb with h|h|h|h <;> omega
  have he := signed_length_unique k a b habounds hbbounds δ hδa hδb
  exact (disjoint_left.mp (hd t u hne)) ha (he.symm ▸ hb)

theorem mono_active_bound (k r : ℕ) (A B : T→ℕ) (δ : V k) (hδ : δ≠0)
    (hA : ∀ t,1≤A t ∧ A t+1≤2*k) (hB : ∀ t,1≤B t ∧ B t+1≤2*k)
    (hd : ∀ t u,t≠u→Disjoint (pairLengths (A t) (B t)) (pairLengths (A u) (B u)))
    (hs : (diagTags k A B δ).card<r) :
    (active (fun t=>monoSupport (A t:V k) (B t:V k) 1) δ).card≤r := by
  have hcover : active (fun t=>monoSupport (A t:V k) (B t:V k) 1) δ
      ⊆ edgeTags k A B δ ∪ diagTags k A B δ := by
    intro t ht
    have hh := mono_support_difference (A t:V k) (B t:V k) 1 δ hδ (mem_filter.mp ht).2
    rcases hh with he|he
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩)
  calc
    _ ≤ (edgeTags k A B δ ∪ diagTags k A B δ).card := card_le_card hcover
    _ ≤ (edgeTags k A B δ).card+(diagTags k A B δ).card := card_union_le _ _
    _ ≤ r := large_mono_bound r _ _ (edgeTags_card k A B δ hA hB hd) hs

#print axioms signed_length_unique
#print axioms mono_edge_inventory
#print axioms edgeTags_card
#print axioms mono_active_bound
end MonoDifferenceInventory
