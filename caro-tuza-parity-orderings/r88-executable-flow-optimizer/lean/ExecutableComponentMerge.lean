/- SPDX-License-Identifier: MIT -/
import ExecutableFamilyMerge
import FullGraphOptimizer

namespace ComponentOrderCost
open ProjectionMerge ExactMinPlus SixSignatureDP

def zipperComponent (ids : List Nat) (cover : List Vertex)
    (loc : Nat → List Vertex) : List Vertex :=
  zipperFamily isCover cover (ids.map (componentRow loc))

theorem zipperComponent_exact (ids : List Nat) (hn : ids.Nodup)
    (cover : List Vertex) (loc : Nat → List Vertex)
    (hc : cover.Nodup) (hcc : ∀ v ∈ cover, isCover v = true)
    (hlocal : ∀ j ∈ ids, (loc j).Nodup ∧ (loc j).filter isCover = cover ∧
       ∀ v ∈ loc j, localView j v = true) :
    let zs := zipperComponent ids cover loc
    zs.Nodup ∧ zs.filter isCover = cover ∧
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
  obtain ⟨hz,hzc,hzr,hzm⟩ := zipperFamily_exact isCover cover _ hc hcc hr
    (componentRows_pairwise ids hn loc)
  refine ⟨hz,hzc,?_,?_⟩
  · intro j hj
    exact hzr (componentRow loc j) (List.mem_map.mpr ⟨j,hj,rfl⟩)
  · intro v
    change v∈zipperFamily isCover cover (ids.map (componentRow loc)) ↔ _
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

theorem zipperComponent_cost
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool) (typeB : Bool)
    (ids : List Nat) (hn : ids.Nodup) (cv : List Vertex) (loc : Nat → List Vertex)
    (hc : cv.Nodup) (hcc : ∀ v ∈ cv, isCover v = true)
    (hl : ∀ j ∈ ids, (loc j).Nodup ∧ (loc j).filter isCover = cv ∧
       ∀ v ∈ loc j, localView j v = true) :
    maskCost B A C typeB (fun _ => true) [] (zipperComponent ids cv loc) =
      localFlagObjective B A C typeB ids cv loc := by
  obtain ⟨hz,hzc,hzr,hzm⟩ := zipperComponent_exact ids hn cv loc hc hcc hl
  apply actual_objective_from_flags B A C typeB ids hn _ cv loc hz ?_ hzc hzr
  intro j u h
  rcases (hzm (.outside j u)).mp h with h | ⟨i,hi,h⟩
  · have hc' := hcc _ h
    contradiction
  · have hv := (hl i hi).2.2 _ h
    have he : j = i := beq_iff_eq.mp hv
    exact he.symm ▸ hi

/-- Decode the returned local witness list without relying on arbitrary
existential choice. The IDs and local words have the same order. -/
def mergeWitnessWords (ids : List Nat) (cv : List Vertex)
    (words : List (List Vertex)) : List Vertex :=
  zipperFamily isCover cv ((ids.zip words).map (fun p => (localView p.1,p.2)))

theorem zip_map_function {α β : Type} (xs : List α) (f : α→β) :
    xs.zip (xs.map f) = xs.map (fun x => (x,f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem mergeWitnessWords_eq (ids : List Nat) (cv : List Vertex)
    (loc : Nat→List Vertex) :
    mergeWitnessWords ids cv (ids.map loc) = zipperComponent ids cv loc := by
  simp [mergeWitnessWords,zipperComponent,zip_map_function,List.map_map,Function.comp_def]
  rfl

theorem flatten_singletons {α β : Type} (xs : List α) (f : α → β) :
    (xs.map (fun a => [f a])).flatten = xs.map f := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem optimizer_stored_local_words
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (cv : List Vertex) (ids : List Nat)
    (options : Nat → List (List Vertex)) (hn : ids.Nodup)
    (z : LocalEntry) (hz : optimalEntry B A C typeB cv ids options = some z) :
    ∃ loc : Nat → List Vertex, (∀ j ∈ ids, loc j ∈ options j) ∧
      z.witness=ids.map loc ∧
      z.cost + vectorPenalty typeB z.signature =
        ((ids.map (fun j => selectedCost B A C typeB j [] (loc j))).sum +
          vectorPenalty typeB
            ((ids.map (fun j => componentVector B A C cv j (loc j))).foldl
              combineVector (coverVector B A C cv))) := by
  unfold optimalEntry at hz
  obtain ⟨as,hchoices,hw,hcost,hsig,_⟩ := optimizer_choice_witness combineVector
    (vectorPenalty typeB) (startEntry B A C cv) (localRows B A C typeB cv ids options) z hz
  obtain ⟨loc,hloc,he⟩ := choices_to_local B A C typeB cv ids options as hn hchoices
  refine ⟨loc,hloc,?_,?_⟩
  · rw [hw,he]
    simp [startEntry,makeLocalEntry,List.map_map,Function.comp_def,flatten_singletons]
  · rw [hcost,hsig,he]
    simp [startEntry,makeLocalEntry,List.map_map,Function.comp_def]

#print axioms zipperComponent_exact
#print axioms zipperComponent_cost
#print axioms zip_map_function
#print axioms mergeWitnessWords_eq
#print axioms optimizer_stored_local_words
end ComponentOrderCost
