/- SPDX-License-Identifier: MIT -/
import FamilyMerge
import CoverNeighbourCounts

namespace ComponentOrderCost
open ProjectionMerge

def componentRow (loc : Nat → List Vertex) (j : Nat) : Row Vertex :=
  (localView j, loc j)

theorem localView_intersection (i j : Nat) (hne : i ≠ j) (v : Vertex)
    (hi : localView i v = true) (hj : localView j v = true) :
    isCover v = true := by
  cases v with
  | cover => rfl
  | outside c w =>
    have hi' : c = i := beq_iff_eq.mp hi
    have hj' : c = j := beq_iff_eq.mp hj
    exact (hne (hi'.symm.trans hj')).elim

theorem componentRows_pairwise (ids : List Nat) (hn : ids.Nodup)
    (loc : Nat → List Vertex) :
    (ids.map (componentRow loc)).Pairwise
      (fun r s => ∀ a, r.1 a = true → s.1 a = true → isCover a = true) := by
  induction ids with
  | nil => simp
  | cons i ids ih =>
    have h := List.nodup_cons.mp hn
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih h.2⟩
    intro s hs a hi hj
    obtain ⟨j,hjmem,rfl⟩ := List.mem_map.mp hs
    have hn' : i ≠ j := fun he => h.1 (he ▸ hjmem)
    exact localView_intersection i j hn' a hi hj

/-- Local physical component orders with a fixed common cover order can
always be merged into a physical global order, with exactly their
vertex union and each local order as its literal projection. -/
theorem component_order_amalgamation (ids : List Nat) (hn : ids.Nodup)
    (cover : List Vertex) (loc : Nat → List Vertex)
    (hc : cover.Nodup) (hcc : ∀ v ∈ cover, isCover v = true)
    (hlocal : ∀ j ∈ ids, (loc j).Nodup ∧ (loc j).filter isCover = cover ∧
       ∀ v ∈ loc j, localView j v = true) :
    ∃ zs : List Vertex, zs.Nodup ∧ zs.filter isCover = cover ∧
      (∀ j ∈ ids, zs.filter (localView j) = loc j) ∧
      (∀ v, v ∈ zs ↔ v ∈ cover ∨ ∃ j ∈ ids, v ∈ loc j) := by
  have hr : ∀ r ∈ ids.map (componentRow loc), r.2.Nodup ∧ r.2.filter isCover = cover ∧
      (∀ a ∈ r.2, r.1 a = true) ∧ (∀ a, isCover a = true → r.1 a = true) := by
    intro r h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have h' := hlocal j hj
    refine ⟨h'.1,h'.2.1,h'.2.2,?_⟩
    intro a ha
    cases a with
    | cover => rfl
    | outside => contradiction
  obtain ⟨zs,hz,hzc,hzr,hzm⟩ := family_merge isCover cover _ hc hcc hr
    (componentRows_pairwise ids hn loc)
  refine ⟨zs,hz,hzc,?_,?_⟩
  · intro j hj
    exact hzr (componentRow loc j) (List.mem_map.mpr ⟨j,hj,rfl⟩)
  · intro v
    rw [hzm v]
    constructor
    · intro h
      rcases h with h | ⟨r,hr,h⟩
      · exact Or.inl h
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
        exact Or.inr ⟨j,hj,h⟩
    · intro h
      rcases h with h | ⟨j,hj,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨componentRow loc j,List.mem_map.mpr ⟨j,hj,rfl⟩,h⟩

/-- Actual merged-order objective: the outside penalties are exactly the
sum of prescribed local penalties; only the cover penalties remain. -/
theorem component_amalgamation_cost
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool) (typeB : Bool)
    (ids : List Nat) (hn : ids.Nodup)
    (cover : List Vertex) (loc : Nat → List Vertex)
    (hc : cover.Nodup) (hcc : ∀ v ∈ cover, isCover v = true)
    (hlocal : ∀ j ∈ ids, (loc j).Nodup ∧ (loc j).filter isCover = cover ∧
       ∀ v ∈ loc j, localView j v = true) :
    ∃ zs : List Vertex, zs.Nodup ∧ zs.filter isCover = cover ∧
      (∀ j ∈ ids, zs.filter (localView j) = loc j) ∧
      (∀ v, v ∈ zs ↔ v ∈ cover ∨ ∃ j ∈ ids, v ∈ loc j) ∧
      maskCost B A C typeB (fun _ => true) [] zs =
        maskCost B A C typeB isCover [] zs +
        (ids.map (fun j => selectedCost B A C typeB j [] (loc j))).sum := by
  obtain ⟨zs,hz,hzc,hzr,hzm⟩ := component_order_amalgamation ids hn cover loc hc hcc hlocal
  refine ⟨zs,hz,hzc,hzr,hzm,?_⟩
  have hm : ∀ j u, Vertex.outside j u ∈ zs → j ∈ ids := by
    intro j u h
    rcases (hzm (.outside j u)).mp h with h | ⟨i,hi,h⟩
    · have hc' := hcc _ h
      contradiction
    · have hv := (hlocal i hi).2.2 _ h
      have he : j = i := beq_iff_eq.mp hv
      exact he.symm ▸ hi
  rw [exact_component_decomposition B A C typeB ids hn zs hm]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  rw [hzr j hj]

#print axioms localView_intersection
#print axioms componentRows_pairwise
#print axioms component_order_amalgamation
#print axioms component_amalgamation_cost
end ComponentOrderCost
