/- SPDX-License-Identifier: MIT -/
import OrbitExactCover
set_option warningAsError true
namespace EPGOrbit
open Finset
variable {G : Type*} [AddCommGroup G]

/-- Translation of any representative of a non-self-opposite orbit is injective. -/
theorem translated_orbit_injective (d a : G) (hd : d ≠ -d) :
    Function.Injective (fun t : G => orbitEdge d (a+t)) := by
  intro x y he
  rcases (orbitEdge_eq_iff d d (a+x) (a+y)).mp he with h|h
  · exact add_left_cancel h.1
  · exact (hd h.2).elim

variable [DecidableEq G] [Fintype G]

/-- The set of shifts placing a chosen orbit edge inside H has exactly the
number of edges of H in that orbit. -/
theorem card_shifts_hit (H : Finset (Sym2 G)) (d a : G) (hd : d ≠ -d) :
    ((univ : Finset G).filter (fun t => orbitEdge d (a+t) ∈ H)).card =
      (H ∩ edgeOrbit d).card := by
  classical
  let T : Finset G := univ.filter (fun t => orbitEdge d (a+t) ∈ H)
  have he : T.image (fun t => orbitEdge d (a+t)) = H ∩ edgeOrbit d := by
    ext z
    simp only [T,mem_image,mem_filter,mem_univ,true_and,mem_inter,edgeOrbit]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,⟨a+x,rfl⟩⟩
    · rintro ⟨hz,⟨y,rfl⟩⟩
      refine ⟨y-a,?_,?_⟩
      · have heq : a + (y-a) = y := by abel
        simpa only [heq] using hz
      · congr 1
        abel
  rw [← he,card_image_of_injective _ (translated_orbit_injective d a hd)]

/-- A set of odd cardinality covered by just two disjoint edge orbits
has a translate separating any two specified representative edges. -/
theorem odd_two_orbit_separating_shift
    (H : Finset (Sym2 G)) (d e a b : G)
    (hd : d ≠ -d) (he : e ≠ -e)
    (hde : Disjoint (edgeOrbit d) (edgeOrbit e))
    (hH : H ⊆ edgeOrbit d ∪ edgeOrbit e)
    (hodd : Odd H.card) :
    ∃ t : G, ¬ (orbitEdge d (a+t) ∈ H ↔ orbitEdge e (b+t) ∈ H) := by
  classical
  let A : Finset G := univ.filter (fun t => orbitEdge d (a+t) ∈ H)
  let B : Finset G := univ.filter (fun t => orbitEdge e (b+t) ∈ H)
  by_contra! hn
  have hAB : A=B := by
    ext t
    simpa [A,B] using hn t
  have hc : (H ∩ edgeOrbit d).card = (H ∩ edgeOrbit e).card := by
    rw [← card_shifts_hit H d a hd, ← card_shifts_hit H e b he]
    exact congrArg Finset.card hAB
  have hu : (H ∩ edgeOrbit d) ∪ (H ∩ edgeOrbit e) = H := by
    ext z
    constructor
    · simp only [mem_union,mem_inter]
      tauto
    · intro hz
      rcases mem_union.mp (hH hz) with hd'|he'
      · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hz,hd'⟩))
      · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨hz,he'⟩))
  have hdis : Disjoint (H ∩ edgeOrbit d) (H ∩ edgeOrbit e) := by
    rw [Finset.disjoint_left]
    intro z hz hw
    exact (Finset.disjoint_left.mp hde) (mem_inter.mp hz).2 (mem_inter.mp hw).2
  have hc' := card_union_of_disjoint hdis
  rw [hu,hc] at hc'
  obtain ⟨k,hk⟩ := hodd
  omega

#print axioms translated_orbit_injective
#print axioms card_shifts_hit
#print axioms odd_two_orbit_separating_shift
end EPGOrbit
