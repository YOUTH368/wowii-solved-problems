/- SPDX-License-Identifier: MIT -/
import OrbitExactCover
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
set_option warningAsError true

namespace EPGOrbit
open Finset

/-- Standard positive cyclic distance representatives. For odd n they contain
exactly one from every nonzero pair of opposite differences. -/
def positiveLengths (n : ℕ) : Finset (ZMod n) :=
  (Icc 1 ((n-1)/2)).image fun a : ℕ => (a : ZMod n)

theorem mem_positiveLengths_iff {n : ℕ} [NeZero n] (d : ZMod n) :
    d ∈ positiveLengths n ↔ 0<d.val ∧ 2*d.val<n := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have ha' := mem_Icc.mp ha
    have hn : 0<n := NeZero.pos n
    rw [ZMod.val_natCast_of_lt (show a<n by omega)]
    omega
  · rintro ⟨h0,h1⟩
    exact mem_image.mpr ⟨d.val,mem_Icc.mpr ⟨by omega,by omega⟩,ZMod.natCast_zmod_val d⟩

theorem positiveLengths_noOpposite {n : ℕ} [NeZero n] :
    NoOpposite (positiveLengths n) := by
  intro d hd hneg
  have hd' := (mem_positiveLengths_iff d).mp hd
  have hneg' := (mem_positiveLengths_iff (-d)).mp hneg
  have hne : d ≠ 0 := ZMod.val_pos.mp hd'.1
  have : NeZero d := ⟨hne⟩
  rw [ZMod.val_neg_of_ne_zero d] at hneg'
  have hv := d.val_lt
  omega

theorem card_positiveLengths {n : ℕ} [NeZero n] :
    (positiveLengths n).card = (n-1)/2 := by
  unfold positiveLengths
  rw [card_image_of_injOn]
  · rw [Nat.card_Icc]
    omega
  · intro a ha b hb he
    have ha' := mem_Icc.mp ha
    have hb' := mem_Icc.mp hb
    have hn : 0<n := NeZero.pos n
    have hva := ZMod.val_natCast_of_lt (n:=n) (show a<n by omega)
    have hvb := ZMod.val_natCast_of_lt (n:=n) (show b<n by omega)
    exact hva.symm.trans ((congrArg ZMod.val he).trans hvb)

/-- In odd modulus every nonzero cyclic difference has a standard positive
representative, in its own or reverse orientation. -/
theorem positiveLengths_one_orientation {n : ℕ} [NeZero n] (hn : n%2=1)
    {d : ZMod n} (hd : d ≠ 0) : d ∈ positiveLengths n ∨ -d ∈ positiveLengths n := by
  have h0 := ZMod.val_pos.mpr hd
  have hlt := d.val_lt
  by_cases h : 2*d.val<n
  · exact Or.inl ((mem_positiveLengths_iff d).mpr ⟨h0,h⟩)
  · right
    apply (mem_positiveLengths_iff (-d)).mpr
    have : NeZero d := ⟨hd⟩
    rw [ZMod.val_neg_of_ne_zero d]
    omega

/-- The complete graph's unordered nonloop edges are exactly the disjoint
union of all cyclic positive-length orbits in odd order. -/
theorem positiveLengths_complete_iff {n : ℕ} [NeZero n] (hn : n%2=1)
    (x y : ZMod n) :
    s(x,y) ∈ edgeCover (positiveLengths n) ↔ x ≠ y := by
  constructor
  · intro h hxy
    subst y
    exact edgeCover_no_loop (positiveLengths n) positiveLengths_noOpposite x h
  · intro hxy
    rw [edgeCover_mem_iff]
    have hd : y-x ≠ 0 := by
      intro h
      exact hxy (sub_eq_zero.mp h).symm
    rcases positiveLengths_one_orientation hn hd with h|h
    · exact Or.inl h
    · exact Or.inr (by simpa [neg_sub] using h)

/-- Every edge of the complete graph belongs to exactly one orbit/translate
pair; orienting each edge at its chosen positive difference is canonical. -/
theorem positiveLengths_complete_unique {n : ℕ} [NeZero n] (hn : n%2=1)
    {x y : ZMod n} (hxy : x ≠ y) :
    ∃! p : ZMod n × ZMod n, p.1 ∈ positiveLengths n ∧ orbitEdge p.1 p.2=s(x,y) :=
  edgeCover_unique_rep _ positiveLengths_noOpposite ((positiveLengths_complete_iff hn x y).mpr hxy)

/-- Exact separate orbit partition for any selected positive lengths and their
complement within the complete cyclic graph. -/
theorem cyclic_split_cover {n : ℕ} [NeZero n] (R : Finset (ZMod n))
    (hR : R ⊆ positiveLengths n) :
    Disjoint (edgeCover R) (edgeCover ((positiveLengths n)\R)) ∧
    edgeCover R ∪ edgeCover ((positiveLengths n)\R) = edgeCover (positiveLengths n) := by
  have he : R ∪ (positiveLengths n \ R) = positiveLengths n := by
    ext x
    simp only [mem_union,mem_sdiff]
    constructor
    · rintro (h|h)
      · exact hR h
      · exact h.1
    · intro h
      by_cases hr : x∈R
      · exact Or.inl hr
      · exact Or.inr ⟨h,hr⟩
  constructor
  · apply split_edgeCover_disjoint
    · rw [he]
      exact positiveLengths_noOpposite
    · rw [Finset.disjoint_left]
      intro x hx hxd
      exact (mem_sdiff.mp hxd).2 hx
  · rw [←split_edgeCover_union,he]

theorem card_complete_cyclic_edges {n : ℕ} [NeZero n] :
    (edgeCover (positiveLengths n)).card = (n-1)/2*n := by
  rw [card_edgeCover _ positiveLengths_noOpposite,card_positiveLengths,ZMod.card]

#print axioms mem_positiveLengths_iff
#print axioms positiveLengths_noOpposite
#print axioms card_positiveLengths
#print axioms positiveLengths_one_orientation
#print axioms positiveLengths_complete_iff
#print axioms positiveLengths_complete_unique
#print axioms cyclic_split_cover
#print axioms card_complete_cyclic_edges
end EPGOrbit
