/- SPDX-License-Identifier: MIT -/
import ComponentVectorDP

namespace ComponentOrderCost
open ExactMinPlus SixSignatureDP

abbrev LocalEntry := Entry (List Flag) (List Vertex)

def makeLocalEntry (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (cv : List Vertex) (j : Nat) (word : List Vertex) : LocalEntry :=
  { signature := componentVector B A C cv j word,
    cost := selectedCost B A C typeB j [] word,
    witness := [word] }

def localRows (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (cv : List Vertex) (ids : List Nat)
    (options : Nat → List (List Vertex)) : List (List LocalEntry) :=
  ids.map (fun j => (options j).map (makeLocalEntry B A C typeB cv j))

def startEntry (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (cv : List Vertex) : LocalEntry :=
  {signature := coverVector B A C cv, cost := 0,witness := []}

def optimalEntry (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (cv : List Vertex) (ids : List Nat)
    (options : Nat → List (List Vertex)) : Option LocalEntry :=
  chooseMinimum (vectorPenalty typeB)
    (dp combineVector [startEntry B A C cv] (localRows B A C typeB cv ids options))

theorem choices_from_local (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (cv : List Vertex) (ids : List Nat)
    (options : Nat → List (List Vertex)) (loc : Nat → List Vertex)
    (hm : ∀ j ∈ ids, loc j ∈ options j) :
    RowChoices (localRows B A C typeB cv ids options)
      (ids.map (fun j => makeLocalEntry B A C typeB cv j (loc j))) := by
  induction ids with
  | nil => exact .nil
  | cons j ids ih =>
    apply RowChoices.cons
    · exact List.mem_map.mpr ⟨loc j,hm j List.mem_cons_self,rfl⟩
    · exact ih (fun i hi => hm i (List.mem_cons_of_mem _ hi))

theorem choices_to_local (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (cv : List Vertex) (ids : List Nat)
    (options : Nat → List (List Vertex)) (entries : List LocalEntry)
    (hn : ids.Nodup)
    (h : RowChoices (localRows B A C typeB cv ids options) entries) :
    ∃ loc : Nat → List Vertex, (∀ j ∈ ids, loc j ∈ options j) ∧
      entries = ids.map (fun j => makeLocalEntry B A C typeB cv j (loc j)) := by
  induction ids generalizing entries with
  | nil =>
    cases h
    exact ⟨fun _ => [],by simp,rfl⟩
  | cons j ids ih =>
    have hn' := List.nodup_cons.mp hn
    cases h with
    | cons ha htail =>
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
      obtain ⟨loc,hm,he⟩ := ih _ hn'.2 htail
      let loc' := fun i => if i=j then w else loc i
      have hloc : ∀ i ∈ ids, loc' i = loc i := by
        intro i hi
        have hne : i ≠ j := fun he => hn'.1 (he ▸ hi)
        simp [loc',hne]
      refine ⟨loc',?_,?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl|hi
        · simpa [loc'] using hw
        · rw [hloc i hi]
          exact hm i hi
      · simp only [List.map_cons,loc',if_true]
        rw [he]
        congr 1
        apply List.map_congr_left
        intro i hi
        exact congrArg (makeLocalEntry B A C typeB cv i) (hloc i hi).symm

theorem entry_list_value
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (ids : List Nat) (cv : List Vertex) (loc : Nat → List Vertex)
    (hcv : ∀ v ∈ cv, isCover v = true) :
    let as := ids.map (fun j => makeLocalEntry B A C typeB cv j (loc j))
    (as.map Entry.cost).sum +
        vectorPenalty typeB ((as.map Entry.signature).foldl combineVector
          (startEntry B A C cv).signature) =
      localFlagObjective B A C typeB ids cv loc := by
  dsimp
  rw [localFlagObjective_vector B A C typeB ids cv loc hcv]
  simp only [List.map_map,Function.comp_def,makeLocalEntry,startEntry]
  omega

def globalFeasible (ids : List Nat) (cv : List Vertex)
    (options : Nat → List (List Vertex)) (zs : List Vertex) : Prop :=
  zs.Nodup ∧ zs.filter isCover = cv ∧
    (∀ j ∈ ids, zs.filter (localView j) ∈ options j) ∧
    (∀ j u, Vertex.outside j u ∈ zs → j ∈ ids)

/-- The reference DP computes the exact global objective over compatible
physical orders for this fixed cover order and locally allowed lists.
In particular it yields a physical vertex order of no larger cost than
every feasible global order. No assumption about a merging algorithm
or an optimal candidate is needed. -/
theorem actual_global_optimizer
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (ids : List Nat) (cv : List Vertex)
    (options : Nat → List (List Vertex)) (hn : ids.Nodup)
    (hc : cv.Nodup) (hcv : ∀ v ∈ cv, isCover v = true)
    (hlocal : ∀ j ∈ ids, ∀ w ∈ options j, w.Nodup ∧ w.filter isCover = cv ∧
      ∀ v ∈ w, localView j v = true)
    (z : LocalEntry) (hz : optimalEntry B A C typeB cv ids options = some z) :
    ∃ zs : List Vertex, globalFeasible ids cv options zs ∧
      z.cost+vectorPenalty typeB z.signature =
        maskCost B A C typeB (fun _ => true) [] zs ∧
      ∀ ys : List Vertex, globalFeasible ids cv options ys →
        maskCost B A C typeB (fun _ => true) [] zs ≤
          maskCost B A C typeB (fun _ => true) [] ys := by
  unfold optimalEntry at hz
  obtain ⟨as,hchoices,_,hcost,hsig,hopt⟩ := optimizer_choice_witness combineVector
    (vectorPenalty typeB) (startEntry B A C cv) (localRows B A C typeB cv ids options) z hz
  obtain ⟨loc,hloc,he⟩ := choices_to_local B A C typeB cv ids options as hn hchoices
  obtain ⟨zs,hzn,hzc,hzr,hzm,hvalue⟩ := local_flag_objective_realized
    B A C typeB ids hn cv loc hc hcv (fun j hj => hlocal j hj _ (hloc j hj))
  have hzfeas : globalFeasible ids cv options zs := by
    refine ⟨hzn,hzc,?_,?_⟩
    · intro j hj
      rw [hzr j hj]
      exact hloc j hj
    · intro j u h
      rcases (hzm (.outside j u)).mp h with h | ⟨i,hi,h⟩
      · have hc' := hcv _ h
        contradiction
      · have hv := (hlocal i hi _ (hloc i hi)).2.2 _ h
        have hji : j=i := beq_iff_eq.mp hv
        exact hji.symm ▸ hi
  have hscore : z.cost+vectorPenalty typeB z.signature =
      maskCost B A C typeB (fun _ => true) [] zs := by
    rw [hcost,hsig,he,hvalue]
    simpa only [startEntry,Nat.zero_add] using entry_list_value B A C typeB ids cv loc hcv
  refine ⟨zs,hzfeas,hscore,?_⟩
  intro ys hy
  let loc' := fun j => ys.filter (localView j)
  have hm' : ∀ j ∈ ids, loc' j ∈ options j := hy.2.2.1
  have hchoices' := choices_from_local B A C typeB cv ids options loc' hm'
  have hopt' := hopt _ hchoices'
  rw [← hscore]
  have hyvalue := actual_objective_from_flags B A C typeB ids hn ys cv loc' hy.1 hy.2.2.2 hy.2.1
    (fun _ _ => rfl)
  rw [hyvalue,← entry_list_value B A C typeB ids cv loc' hcv]
  simpa only [startEntry,Nat.zero_add] using hopt'

theorem actual_global_optimizer_no_solution
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (ids : List Nat) (cv : List Vertex)
    (options : Nat → List (List Vertex)) (hn : ids.Nodup)
    (hc : cv.Nodup) (hcv : ∀ v ∈ cv, isCover v = true)
    (hlocal : ∀ j ∈ ids, ∀ w ∈ options j, w.Nodup ∧ w.filter isCover = cv ∧
      ∀ v ∈ w, localView j v = true) :
    optimalEntry B A C typeB cv ids options = none ↔
      ¬ ∃ zs, globalFeasible ids cv options zs := by
  constructor
  · intro h ⟨zs,hz⟩
    unfold optimalEntry at h
    have hr := (optimizer_exact combineVector (vectorPenalty typeB) _ _).1.mp h
    let loc := fun j => zs.filter (localView j)
    let as := ids.map (fun j => makeLocalEntry B A C typeB cv j (loc j))
    have hc' := choices_from_local B A C typeB cv ids options loc hz.2.2.1
    have hm : as.foldl (advance combineVector) (startEntry B A C cv) ∈
        raw combineVector [startEntry B A C cv] (localRows B A C typeB cv ids options) :=
      (raw_iff_choices combineVector _ _ _).mpr ⟨_,List.mem_cons_self,as,hc',rfl⟩
    rw [hr] at hm
    contradiction
  · intro h
    cases he : optimalEntry B A C typeB cv ids options with
    | none => rfl
    | some z =>
      obtain ⟨zs,hzs,_,_⟩ := actual_global_optimizer B A C typeB ids cv options hn hc hcv hlocal z he
      exact (h ⟨zs,hzs⟩).elim

#print axioms choices_from_local
#print axioms choices_to_local
#print axioms entry_list_value
#print axioms actual_global_optimizer
#print axioms actual_global_optimizer_no_solution
end ComponentOrderCost
