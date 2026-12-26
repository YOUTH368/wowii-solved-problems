/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

set_option warningAsError true

namespace EPGOrbit
open Finset
open scoped BigOperators
variable {G : Type*} [AddCommGroup G]

/-- Each nonzero oriented difference represents an unordered edge orbit. -/
def orbitEdge (d x : G) : Sym2 G := s(x,x+d)

/-- The only ambiguity of an unordered translated edge is reversing its endpoints. -/
theorem orbitEdge_eq_iff (d e x y : G) :
    orbitEdge d x = orbitEdge e y ↔
      (x=y ∧ d=e) ∨ (x=y+e ∧ d= -e) := by
  rw [orbitEdge,orbitEdge,Sym2.eq_iff]
  constructor
  · rintro (⟨rfl,h⟩ | ⟨h1,h2⟩)
    · exact Or.inl ⟨rfl,add_left_cancel h⟩
    · refine Or.inr ⟨h1,?_⟩
      calc
        d = (x+d)-x := by abel
        _ = y-(y+e) := by rw [h2,h1]
        _ = -e := by abel
  · rintro (⟨rfl,rfl⟩ | ⟨h1,h2⟩)
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨h1,by rw [h1,h2]; abel⟩

/-- Translation of a representative (a,a+d) by g traverses orbitEdge d. -/
theorem translated_rep_eq (a d g : G) :
    s(a+g,(a+d)+g) = orbitEdge d (a+g) := by
  unfold orbitEdge
  congr 1
  abel

variable [DecidableEq G] [Fintype G]

/-- Representative differences do not contain zero, opposite, or self-opposite
differences. This is satisfied by the usual positive circular lengths in odd order. -/
def NoOpposite (R : Finset G) : Prop := ∀ d ∈ R, -d ∉ R

/-- All edges in the translate orbit of the representative difference d. -/
def edgeOrbit (d : G) : Finset (Sym2 G) := univ.image (orbitEdge d)

/-- Edge union for all chosen difference representatives. -/
def edgeCover (R : Finset G) : Finset (Sym2 G) := R.biUnion edgeOrbit

theorem edgeOrbit_mem_iff (d x y : G) :
    s(x,y) ∈ edgeOrbit d ↔ y-x=d ∨ x-y=d := by
  unfold edgeOrbit
  simp only [mem_image,mem_univ,true_and,orbitEdge,Sym2.eq_iff]
  constructor
  · rintro ⟨z,⟨h1,h2⟩ | ⟨h1,h2⟩⟩
    · left
      rw [←h2,←h1]
      abel
    · right
      rw [←h2,←h1]
      abel
  · rintro (h | h)
    · exact ⟨x,Or.inl ⟨rfl,by rw [←h]; abel⟩⟩
    · exact ⟨y,Or.inr ⟨rfl,by rw [←h]; abel⟩⟩

/-- Actual exact cover of all unordered edges whose difference is one of the
representatives in either orientation. -/
theorem edgeCover_mem_iff (R : Finset G) (x y : G) :
    s(x,y) ∈ edgeCover R ↔ y-x ∈ R ∨ x-y ∈ R := by
  simp only [edgeCover,mem_biUnion,edgeOrbit_mem_iff]
  constructor
  · rintro ⟨d,hd,h|h⟩
    · exact Or.inl (h.symm ▸ hd)
    · exact Or.inr (h.symm ▸ hd)
  · rintro (h|h)
    · exact ⟨y-x,h,Or.inl rfl⟩
    · exact ⟨x-y,h,Or.inr rfl⟩

/-- Distinct representatives have disjoint edge orbits. -/
theorem edgeOrbit_disjoint {R : Finset G} (hR : NoOpposite R)
    {d e : G} (hd : d ∈ R) (he : e ∈ R) (hne : d ≠ e) :
    Disjoint (edgeOrbit d) (edgeOrbit e) := by
  rw [Finset.disjoint_left]
  intro z hz hze
  obtain ⟨x,_,hx⟩ := mem_image.mp hz
  obtain ⟨y,_,hy⟩ := mem_image.mp hze
  rcases (orbitEdge_eq_iff d e x y).mp (hx.trans hy.symm) with h|h
  · exact hne h.2
  · exact (hR e he) (h.2 ▸ hd)

/-- Each representative gives exactly |G| distinct unordered translates. -/
theorem card_edgeOrbit {R : Finset G} (hR : NoOpposite R)
    {d : G} (hd : d ∈ R) : (edgeOrbit d).card = Fintype.card G := by
  classical
  have hi : Function.Injective (orbitEdge d) := by
    intro x y h
    rcases (orbitEdge_eq_iff d d x y).mp h with h|h
    · exact h.1
    · exact False.elim ((hR d hd) (h.2 ▸ hd))
  rw [edgeOrbit,card_image_of_injective _ hi,card_univ]

/-- Exact cardinality of the disjoint covering by translate orbits. -/
theorem card_edgeCover (R : Finset G) (hR : NoOpposite R) :
    (edgeCover R).card = R.card * Fintype.card G := by
  classical
  unfold edgeCover
  rw [Finset.card_biUnion (fun _ hd _ he hne => edgeOrbit_disjoint hR hd he hne)]
  simp only [Finset.sum_congr rfl (fun _ hd => card_edgeOrbit hR hd)]
  simp

/-- Every unordered edge in the cover has exactly one representative/translate
pair, not just membership in a union. -/
theorem edgeCover_unique_rep (R : Finset G) (hR : NoOpposite R)
    {z : Sym2 G} (hz : z ∈ edgeCover R) :
    ∃! p : G × G, p.1 ∈ R ∧ orbitEdge p.1 p.2=z := by
  obtain ⟨d,hd,hdz⟩ := mem_biUnion.mp hz
  obtain ⟨x,_,hx⟩ := mem_image.mp hdz
  refine ⟨(d,x),⟨hd,hx⟩,?_⟩
  intro p hp
  rcases (orbitEdge_eq_iff p.1 d p.2 x).mp (hp.2.trans hx.symm) with h|h
  · exact Prod.ext h.2 h.1
  · exact False.elim ((hR d hd) (h.2 ▸ hp.1))

/-- Zero-length loops are excluded by the representative hypothesis. -/
theorem edgeCover_no_loop (R : Finset G) (hR : NoOpposite R) (x : G) :
    s(x,x) ∉ edgeCover R := by
  rw [edgeCover_mem_iff]
  simp only [sub_self,or_self]
  intro h
  exact (hR 0 h) (by simpa using h)

/-- If a common anti-opposite length set is split into two disjoint parts,
their edge covers are a genuine edge-disjoint partition of its cover. -/
theorem split_edgeCover_disjoint {R Q : Finset G} (hR : NoOpposite (R ∪ Q))
    (hRQ : Disjoint R Q) : Disjoint (edgeCover R) (edgeCover Q) := by
  rw [Finset.disjoint_left]
  intro z hz hq
  obtain ⟨d,hd,he⟩ := mem_biUnion.mp hz
  obtain ⟨e,heQ,hZe⟩ := mem_biUnion.mp hq
  obtain ⟨x,_,hx⟩ := mem_image.mp he
  obtain ⟨y,_,hy⟩ := mem_image.mp hZe
  rcases (orbitEdge_eq_iff d e x y).mp (hx.trans hy.symm) with h|h
  · exact (Finset.disjoint_left.mp hRQ hd) (h.2.symm ▸ heQ)
  · exact (hR e (mem_union.mpr (Or.inr heQ))) (mem_union.mpr (Or.inl (h.2 ▸ hd)))

theorem split_edgeCover_union (R Q : Finset G) :
    edgeCover (R ∪ Q) = edgeCover R ∪ edgeCover Q := by
  ext z
  simp only [edgeCover,mem_biUnion,mem_union]
  constructor
  · rintro ⟨d,hd|hd,h⟩
    · exact Or.inl ⟨d,hd,h⟩
    · exact Or.inr ⟨d,hd,h⟩
  · rintro (⟨d,hd,h⟩|⟨d,hd,h⟩)
    · exact ⟨d,Or.inl hd,h⟩
    · exact ⟨d,Or.inr hd,h⟩

#print axioms orbitEdge_eq_iff
#print axioms translated_rep_eq
#print axioms edgeOrbit_mem_iff
#print axioms edgeCover_mem_iff
#print axioms edgeOrbit_disjoint
#print axioms card_edgeOrbit
#print axioms card_edgeCover
#print axioms edgeCover_unique_rep
#print axioms edgeCover_no_loop
#print axioms split_edgeCover_disjoint
#print axioms split_edgeCover_union
end EPGOrbit
