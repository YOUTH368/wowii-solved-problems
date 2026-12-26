/- SPDX-License-Identifier: MIT -/
import OrbitExactCover
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Dedup
import Mathlib.Tactic
set_option warningAsError true

namespace EPGOrbit
variable {G : Type*} [AddCommGroup G]

/-- A directed canonical edge list, taken to actual unordered edges. -/
def unorderedList (es : List (G×G)) : List (Sym2 G) :=
  es.map (fun e => s(e.1,e.2))

def directedOrbitList (d : G) (xs : List G) : List (G×G) :=
  xs.map (fun x => (x,x+d))

theorem unordered_directedOrbitList (d : G) (xs : List G) :
    unorderedList (directedOrbitList d xs) = xs.map (orbitEdge d) := by
  simp [unorderedList,directedOrbitList,List.map_map,Function.comp_def,orbitEdge]

theorem orbitEdge_injective_of_ne_neg {d : G} (hd : d ≠ -d) :
    Function.Injective (orbitEdge d) := by
  intro x y h
  rcases (orbitEdge_eq_iff d d x y).mp h with h|h
  · exact h.1
  · exact False.elim (hd h.2)

variable [DecidableEq G] [Fintype G]

/-- A canonical directed edge list, or any permutation of it, gives each actual
unordered edge in its length orbit exactly once when starting vertices are
enumerated without duplicates. -/
theorem directedOrbitList_exact {d : G} (hd : d ≠ -d)
    {xs : List G} (hn : xs.Nodup) (hall : ∀ x : G, x ∈ xs)
    {es : List (G×G)} (he : es.Perm (directedOrbitList d xs)) :
    (unorderedList es).Nodup ∧ (unorderedList es).toFinset = edgeOrbit d := by
  have hp := he.map (fun e => s(e.1,e.2))
  change (unorderedList es).Perm (unorderedList (directedOrbitList d xs)) at hp
  rw [unordered_directedOrbitList] at hp
  refine ⟨hp.nodup_iff.mpr (hn.map (orbitEdge_injective_of_ne_neg hd)),?_⟩
  ext z
  rw [List.mem_toFinset,hp.mem_iff]
  simp only [List.mem_map,edgeOrbit,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,hall x,rfl⟩

/-- Version for a finite cyclic enumeration written as ofFn, matching the
actual canonical directed prime cycle list. -/
theorem ofFn_directedOrbit_exact {n : ℕ} (f : Fin n → G)
    (hf : Function.Bijective f) {d : G} (hd : d ≠ -d)
    {es : List (G×G)} (he : es = List.ofFn (fun i : Fin n => (f i,f i+d))) :
    (unorderedList es).Nodup ∧ (unorderedList es).toFinset = edgeOrbit d := by
  apply directedOrbitList_exact hd (List.nodup_ofFn.mpr hf.1)
    (fun x => List.mem_ofFn.mpr (hf.2 x))
  apply List.Perm.of_eq
  rw [he,directedOrbitList,List.map_ofFn]
  rfl

/-- A complete list of canonical directed length cycles, possibly permuted
inside each length bucket, maps to a duplicate-free unordered edge list
covering exactly the union of the chosen length orbits. -/
theorem orbitLists_exact (R : List G) (hR : R.Nodup) (hNo : NoOpposite R.toFinset)
    (es : G → List (G×G)) (xs : G → List G)
    (hxs : ∀ d ∈ R, (xs d).Nodup ∧ ∀ x : G, x ∈ xs d)
    (hes : ∀ d ∈ R, (es d).Perm (directedOrbitList d (xs d))) :
    (R.flatMap (fun d => unorderedList (es d))).Nodup ∧
      (R.flatMap (fun d => unorderedList (es d))).toFinset = edgeCover R.toFinset := by
  have heach (d : G) (h : d ∈ R) :
      (unorderedList (es d)).Nodup ∧ (unorderedList (es d)).toFinset = edgeOrbit d := by
    have hd : d ≠ -d := by
      intro he
      exact hNo d (List.mem_toFinset.mpr h) (he ▸ List.mem_toFinset.mpr h)
    exact directedOrbitList_exact hd (hxs d h).1 (hxs d h).2 (hes d h)
  constructor
  · apply List.nodup_flatMap.mpr
    refine ⟨fun d hd => (heach d hd).1, ?_⟩
    apply hR.imp_of_mem
    intro a b ha hb hne
    change (unorderedList (es a)).Disjoint (unorderedList (es b))
    rw [List.disjoint_left]
    intro z hz hzb
    have hza : z ∈ edgeOrbit a := by rw [←(heach a ha).2]; exact List.mem_toFinset.mpr hz
    have hzb' : z ∈ edgeOrbit b := by rw [←(heach b hb).2]; exact List.mem_toFinset.mpr hzb
    exact (Finset.disjoint_left.mp
      (edgeOrbit_disjoint hNo (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb) hne)) hza hzb'
  · ext z
    simp only [List.mem_toFinset,List.mem_flatMap,edgeCover,Finset.mem_biUnion]
    constructor
    · rintro ⟨d,hd,hz⟩
      exact ⟨d,hd,by rw [←(heach d hd).2]; exact List.mem_toFinset.mpr hz⟩
    · rintro ⟨d,hd,hz⟩
      have hd' := hd
      exact ⟨d,hd',List.mem_toFinset.mp (by rw [(heach d hd').2]; exact hz)⟩

#print axioms unordered_directedOrbitList
#print axioms orbitEdge_injective_of_ne_neg
#print axioms directedOrbitList_exact
#print axioms ofFn_directedOrbit_exact
#print axioms orbitLists_exact
end EPGOrbit
