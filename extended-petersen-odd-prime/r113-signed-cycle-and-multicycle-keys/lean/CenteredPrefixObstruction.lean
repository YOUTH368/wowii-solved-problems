/- SPDX-License-Identifier: MIT -/
import SymmetricSupportCapacity

namespace CenteredPrefixObstruction
open Finset SymmetricSupportCapacity


/-- The two representatives of ±s/2 for odd modulus n. -/
def halfPoints (h s : ℕ) : Finset ℕ :=
    if s%2=0 then {s/2,(8*h+5)-s/2} else {((8*h+5)+s)/2,((8*h+5)-s)/2}
def centeredSupport (h : ℕ) : Finset ℕ := (Icc 1 ((2*h+1))).biUnion (halfPoints h)
def outside (h : ℕ) : Finset ℕ := Icc 1 h ∪ Icc ((8*h+5)-h) ((8*h+5)-1)
def middle (h : ℕ) : Finset ℕ := Icc (3*h+2) (5*h+3)
def highLengths (h : ℕ) : Finset ℕ := Icc ((2*h+1)+1) (2*(2*h+1))

theorem support_partition (h : ℕ) : centeredSupport h=outside h∪middle h := by
  ext v
  constructor
  · intro hv
    obtain ⟨s,hs,hv⟩:=mem_biUnion.mp hv
    have hs' := mem_Icc.mp hs
    by_cases he : s%2=0
    · simp only [halfPoints,he,if_true,mem_insert,mem_singleton] at hv
      rw [mem_union]
      left
      rw [outside,mem_union]
      rcases hv with rfl|rfl
      · exact Or.inl (mem_Icc.mpr ⟨by omega,by omega⟩)
      · exact Or.inr (mem_Icc.mpr ⟨by omega,by omega⟩)
    · simp only [halfPoints,he,if_false,mem_insert,mem_singleton] at hv
      rw [mem_union]
      right
      rcases hv with rfl|rfl <;> exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro hv
    rcases mem_union.mp hv with hA|hB
    · rcases mem_union.mp hA with hL|hR
      · have hh:=mem_Icc.mp hL
        refine mem_biUnion.mpr ⟨2*v,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
        rw [halfPoints,if_pos (by omega)]
        exact mem_insert.mpr (Or.inl (by omega))
      · have hh:=mem_Icc.mp hR
        refine mem_biUnion.mpr ⟨2*((8*h+5)-v),mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
        rw [halfPoints,if_pos (by omega)]
        exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by omega)))
    · have hh:=mem_Icc.mp hB
      by_cases hl : v≤4*h+2
      · refine mem_biUnion.mpr ⟨(8*h+5)-2*v,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
        rw [halfPoints,if_neg (by omega)]
        exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by omega)))
      · refine mem_biUnion.mpr ⟨2*v-(8*h+5),mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
        rw [halfPoints,if_neg (by omega)]
        exact mem_insert.mpr (Or.inl (by omega))

theorem outside_card (h : ℕ) : (outside h).card=2*h := by
  have hd : Disjoint (Icc 1 h) (Icc ((8*h+5)-h) ((8*h+5)-1)) := by
    apply disjoint_left.mpr
    intro x hx hy
    have hx' := mem_Icc.mp hx
    have hy' := mem_Icc.mp hy
    omega
  rw [outside,card_union_of_disjoint hd,Nat.card_Icc,Nat.card_Icc]
  omega

theorem middle_card (h : ℕ) : (middle h).card=2*h+2 := by rw [middle,Nat.card_Icc];omega

/-- Folded circular distance on representatives 0,...,n-1. -/
def foldDist (h a b : ℕ) : ℕ := min (max a b-min a b) ((8*h+5)-(max a b-min a b))

theorem middle_small (h a b : ℕ) (ha : a∈middle h) (hb : b∈middle h) : foldDist h a b≤(2*h+1) := by
  have ha' := mem_Icc.mp ha
  have hb' := mem_Icc.mp hb
  unfold foldDist
  apply (Nat.min_le_left _ _).trans
  omega

theorem outside_small (h a b : ℕ) (ha : a∈outside h) (hb : b∈outside h) : foldDist h a b≤(2*h+1) := by
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
  · have ha' := mem_Icc.mp ha
    have hb' := mem_Icc.mp hb
    unfold foldDist
    apply (Nat.min_le_left _ _).trans
    omega
  · have ha' := mem_Icc.mp ha
    have hb' := mem_Icc.mp hb
    unfold foldDist
    apply (Nat.min_le_right _ _).trans
    omega
  · have ha' := mem_Icc.mp ha
    have hb' := mem_Icc.mp hb
    unfold foldDist
    apply (Nat.min_le_right _ _).trans
    omega
  · have ha' := mem_Icc.mp ha
    have hb' := mem_Icc.mp hb
    unfold foldDist
    apply (Nat.min_le_left _ _).trans
    omega

theorem centered_cross (h a b : ℕ) (ha : a∈centeredSupport h) (hb : b∈centeredSupport h)
    (hd : foldDist h a b∈highLengths h) : a∈outside h ∨ b∈outside h := by
  rw [support_partition] at ha hb
  have hh := mem_Icc.mp hd
  by_cases hA : a∈outside h
  · exact Or.inl hA
  · by_cases hB : b∈outside h
    · exact Or.inr hB
    · have hsmall := middle_small h a b ((mem_union.mp ha).resolve_left hA) ((mem_union.mp hb).resolve_left hB)
      omega

/-- All odd k=2h+1. The centered support of the prefix 1,...,k cannot
have a perfect matching made of complementary high lengths, even WITHOUT
requiring those high labels to be distinct. This is not an EPG class-2 claim. -/
theorem no_prefix_centered_matching (h : ℕ) (f : Fin ((2*h+1))→ℕ×ℕ)
    (hf : Function.Injective (endpoint f))
    (hH : ∀ i,(f i).1∈centeredSupport h ∧ (f i).2∈centeredSupport h)
    (hT : ∀ i,foldDist h (f i).1 (f i).2∈highLengths h) : False := by
  have hc := matching_capacity f id (outside h) (∅ : Finset (Fin ((2*h+1)))) hf Function.injective_id
    (fun i h1 h2=>((centered_cross h _ _ (hH i).1 (hH i).2 (hT i)).elim h1 h2).elim)
  rw [outside_card,card_empty] at hc
  omega

#print axioms support_partition
#print axioms outside_card
#print axioms middle_card
#print axioms middle_small
#print axioms outside_small
#print axioms centered_cross
#print axioms no_prefix_centered_matching
end CenteredPrefixObstruction
