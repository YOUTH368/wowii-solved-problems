/- SPDX-License-Identifier: MIT -/
import CoverCuts
import SixSignatureDP

namespace ComponentOrderCost
open SixSignatureDP

def coverBaseCounts (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (u : Nat) (cv : List Vertex) : Nat × Nat :=
  (maskCount (adj B A C (.cover u)) isCover (beforeAt (.cover u) cv),
   maskCount (adj B A C (.cover u)) isCover (afterAt (.cover u) cv))

def componentCounts (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (u j : Nat) (loc : List Vertex) : Nat × Nat :=
  (maskCount (adj B A C (.cover u)) (inComponent j) (beforeAt (.cover u) loc),
   maskCount (adj B A C (.cover u)) (inComponent j) (afterAt (.cover u) loc))

def foldCounts : List (Nat × Nat) → Nat × Nat
  | [] => (0,0)
  | x::xs => (x.1+(foldCounts xs).1,x.2+(foldCounts xs).2)

def foldFlags : List Flag → Flag
  | [] => summary 0 0
  | f::fs => combineFlag f (foldFlags fs)

theorem folded_summary (xs : List (Nat × Nat)) :
    foldFlags (xs.map (fun x => summary x.1 x.2)) =
      summary (foldCounts xs).1 (foldCounts xs).2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,foldFlags,foldCounts,ih]
    exact (summary_add x.1 x.2 (foldCounts xs).1 (foldCounts xs).2).symm

theorem folded_counts (xs : List (Nat × Nat)) :
    foldCounts xs = ((xs.map Prod.fst).sum,(xs.map Prod.snd).sum) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [foldCounts,ih]

def coverPenaltyFromProjections
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (ids : List Nat) (cv : List Vertex) (loc : Nat → List Vertex)
    (u : Nat) : Nat :=
  penaltyFlag typeB (foldFlags
    ((coverBaseCounts B A C u cv :: ids.map (fun j => componentCounts B A C u j (loc j))).map
      (fun x => summary x.1 x.2)))

theorem numericPenalty_eq_defect (typeB : Bool) (a b : Nat) :
    numericPenalty typeB a b = defect typeB a b := by
  cases typeB <;> by_cases ha : a=0 <;> by_cases hp : a%2=0 <;> by_cases hb : b=0 <;>
    simp [numericPenalty,defect,ha,hp,hb]

/-- Cover penalty is computed from only six-valued flags of the
actual independent local projections, not from a chosen interleaving. -/
theorem actual_cover_penalty_from_flags
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (ids : List Nat) (hn : ids.Nodup) (zs cv : List Vertex)
    (loc : Nat → List Vertex) (u : Nat)
    (hm : ∀ j w, Vertex.outside j w ∈ zs → j ∈ ids)
    (hcv : zs.filter isCover = cv)
    (hloc : ∀ j ∈ ids, zs.filter (localView j) = loc j) :
    cost B A C typeB (.cover u) (beforeAt (.cover u) zs) (afterAt (.cover u) zs) =
      coverPenaltyFromProjections B A C typeB ids cv loc u := by
  rw [cover_cost_local_formula B A C typeB u ids hn _ _
    (fun j a h => hm j a (beforeAt_subset _ _ h))
    (fun j a h => hm j a (afterAt_subset _ _ h))]
  rw [← beforeAt_filter isCover _ _ rfl,← afterAt_filter isCover _ _ rfl,hcv]
  have hB : ids.map (fun j => maskCount (adj B A C (.cover u)) (inComponent j)
      ((beforeAt (.cover u) zs).filter (localView j))) =
      (ids.map (fun j => componentCounts B A C u j (loc j))).map Prod.fst := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    rw [← beforeAt_filter (localView j) _ _ rfl,hloc j hj]
    rfl
  have hA : ids.map (fun j => maskCount (adj B A C (.cover u)) (inComponent j)
      ((afterAt (.cover u) zs).filter (localView j))) =
      (ids.map (fun j => componentCounts B A C u j (loc j))).map Prod.snd := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    rw [← afterAt_filter (localView j) _ _ rfl,hloc j hj]
    rfl
  rw [hB,hA]
  unfold coverPenaltyFromProjections
  rw [folded_summary,penalty_exact,numericPenalty_eq_defect,folded_counts]
  rfl

def localFlagObjective (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (ids : List Nat) (cv : List Vertex) (loc : Nat → List Vertex) : Nat :=
  (cv.map (fun v => match v with
    | .cover u => coverPenaltyFromProjections B A C typeB ids cv loc u
    | .outside _ _ => 0)).sum +
  (ids.map (fun j => selectedCost B A C typeB j [] (loc j))).sum

/-- Exact objective of every physical global permutation is the local
row sum and folded per-cover flags, evaluated on its literal projections. -/
theorem actual_objective_from_flags
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (ids : List Nat) (hn : ids.Nodup) (zs cv : List Vertex)
    (loc : Nat → List Vertex)
    (hz : zs.Nodup)
    (hm : ∀ j w, Vertex.outside j w ∈ zs → j ∈ ids)
    (hcv : zs.filter isCover = cv)
    (hloc : ∀ j ∈ ids, zs.filter (localView j) = loc j) :
    maskCost B A C typeB (fun _ => true) [] zs =
      localFlagObjective B A C typeB ids cv loc := by
  rw [exact_component_decomposition B A C typeB ids hn zs hm,
    localFlagObjective,maskCost_cuts B A C typeB isCover [] zs hz]
  simp only [List.nil_append]
  have hcv' : ∀ v ∈ cv, isCover v = true := by
    intro v hv
    exact (List.mem_filter.mp (hcv.symm ▸ hv)).2
  rw [hcv]
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    intro v hv
    cases v with
    | outside =>
      have h := hcv' _ hv
      contradiction
    | cover u =>
      exact actual_cover_penalty_from_flags B A C typeB ids hn zs cv loc u hm hcv hloc
  · apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    rw [hloc j hj]

/-- Completeness direction: any combination of compatible actual local
orders yields a global physical order attaining the computed objective. -/
theorem local_flag_objective_realized
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool) (typeB : Bool)
    (ids : List Nat) (hn : ids.Nodup)
    (cv : List Vertex) (loc : Nat → List Vertex)
    (hc : cv.Nodup) (hcc : ∀ v ∈ cv, isCover v = true)
    (hl : ∀ j ∈ ids, (loc j).Nodup ∧ (loc j).filter isCover = cv ∧
       ∀ v ∈ loc j, localView j v = true) :
    ∃ zs : List Vertex, zs.Nodup ∧ zs.filter isCover = cv ∧
      (∀ j ∈ ids, zs.filter (localView j) = loc j) ∧
      (∀ v, v ∈ zs ↔ v ∈ cv ∨ ∃ j ∈ ids, v ∈ loc j) ∧
      maskCost B A C typeB (fun _ => true) [] zs =
        localFlagObjective B A C typeB ids cv loc := by
  obtain ⟨zs,hz,hzc,hzr,hzm⟩ := component_order_amalgamation ids hn cv loc hc hcc hl
  refine ⟨zs,hz,hzc,hzr,hzm,?_⟩
  apply actual_objective_from_flags B A C typeB ids hn zs cv loc hz ?_ hzc hzr
  intro j u h
  rcases (hzm (.outside j u)).mp h with h | ⟨i,hi,h⟩
  · have hc' := hcc _ h
    contradiction
  · have hv := (hl i hi).2.2 _ h
    have he : j = i := beq_iff_eq.mp hv
    exact he.symm ▸ hi

#print axioms folded_summary
#print axioms folded_counts
#print axioms numericPenalty_eq_defect
#print axioms actual_cover_penalty_from_flags
#print axioms actual_objective_from_flags
#print axioms local_flag_objective_realized
end ComponentOrderCost
