/- SPDX-License-Identifier: MIT -/
import ExecutableComponentMerge

namespace ComponentOrderCost
open ExactMinPlus SixSignatureDP

/-- Decode the attached cover order and component orders stored by the
reference optimizer. This is actual executable reconstruction, not Prop choice. -/
def reconstructOrder (ids : List Nat) (r : LocalEntry) : List Vertex :=
  match r.witness with
  | [] => []
  | cv::words => mergeWitnessWords ids cv words

theorem reconstructOrder_exact
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (ids : List Nat) (vertices : List Vertex)
    (hn : vertices.Nodup) (hi : ids.Nodup)
    (hids : ∀ j u, Vertex.outside j u ∈ vertices → j ∈ ids)
    (r : LocalEntry) (hr : fullOptimizer B A C typeB ids vertices = some r) :
    let order := reconstructOrder ids r
    vertices.Perm order ∧
      maskCost B A C typeB (fun _ => true) [] order =
        r.cost+vectorPenalty typeB r.signature ∧
      ∀ ys : List Vertex, vertices.Perm ys →
        maskCost B A C typeB (fun _ => true) [] order ≤
          maskCost B A C typeB (fun _ => true) [] ys := by
  obtain ⟨hrmem,_⟩ := (chooseMinimum_spec (vectorPenalty typeB)
    (coverResults B A C typeB ids vertices)).2 r hr
  obtain ⟨cv,z,hcv,hz,he⟩ := (coverResults_exact B A C typeB ids vertices r).mp hrmem
  obtain ⟨loc,hloc,hw,hvalue⟩ := optimizer_stored_local_words
    B A C typeB cv ids (actualOptions vertices cv) hi z hz
  have hcn := hcv.nodup (List.Pairwise.filter _ hn)
  have hc : ∀ v ∈ cv, isCover v = true := fun v hv =>
    (List.mem_filter.mp (hcv.mem_iff.mpr hv)).2
  have hl := fun j hj => actualOptions_valid vertices cv hn j _ (hloc j hj)
  have heq : reconstructOrder ids r = zipperComponent ids cv loc := by
    rw [← he]
    change mergeWitnessWords ids cv z.witness = _
    rw [hw,mergeWitnessWords_eq]
  obtain ⟨hzn,hzc,hzr,hzm⟩ := zipperComponent_exact ids hi cv loc hcn hc hl
  have hg : globalFeasible ids cv (actualOptions vertices cv) (zipperComponent ids cv loc) := by
    refine ⟨hzn,hzc,?_,?_⟩
    · intro j hj
      rw [hzr j hj]
      exact hloc j hj
    · intro j u hu
      rcases (hzm (.outside j u)).mp hu with h | ⟨i,hi',h⟩
      · have H := hc _ h
        contradiction
      · have H := (hl i hi').2.2 _ h
        have H' : j=i := beq_iff_eq.mp H
        exact H'.symm ▸ hi'
  have hperm := (exhaustive_feasible_iff vertices cv _ ids hn hids hcv).mp hg
  have hscore : maskCost B A C typeB (fun _ => true) [] (zipperComponent ids cv loc) =
      r.cost+vectorPenalty typeB r.signature := by
    rw [zipperComponent_cost B A C typeB ids hi cv loc hcn hc hl,
      localFlagObjective_vector B A C typeB ids cv loc hc,← he]
    change _ = z.cost+vectorPenalty typeB z.signature
    rw [hvalue,Nat.add_comm]
  have hreal : maskCost B A C typeB (fun _ => true) [] (reconstructOrder ids r) =
      r.cost+vectorPenalty typeB r.signature := by rw [heq,hscore]
  obtain ⟨best,_,hbest,hop⟩ :=
    full_graph_optimizer_exact B A C typeB ids vertices hn hi hids r hr
  dsimp
  refine ⟨heq ▸ hperm.1,hreal,?_⟩
  intro ys hy
  rw [hreal,← hbest]
  exact hop ys hy

/-- Executable score and actual optimal graph-order witness. -/
def fullOptimalOrder
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (ids : List Nat) (vertices : List Vertex) : Option (List Vertex) :=
  (fullOptimizer B A C typeB ids vertices).map (reconstructOrder ids)

/-- No feasibility assumption: the executable reference reconstructs an
actual optimal physical vertex order on the entire supplied graph. -/
theorem fullOptimalOrder_exists
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (ids : List Nat) (vertices : List Vertex)
    (hn : vertices.Nodup) (hi : ids.Nodup)
    (hids : ∀ j u, Vertex.outside j u ∈ vertices → j ∈ ids) :
    ∃ order : List Vertex,
      fullOptimalOrder B A C typeB ids vertices = some order ∧
      vertices.Perm order ∧ ∀ ys : List Vertex, vertices.Perm ys →
        maskCost B A C typeB (fun _ => true) [] order ≤
          maskCost B A C typeB (fun _ => true) [] ys := by
  obtain ⟨r,hr⟩ := full_graph_optimizer_exists B A C typeB ids vertices hn hi hids
  obtain ⟨hp,_,ho⟩ := reconstructOrder_exact B A C typeB ids vertices hn hi hids r hr
  exact ⟨reconstructOrder ids r,by simp [fullOptimalOrder,hr],hp,ho⟩

theorem fullOptimalOrder_correct
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (ids : List Nat) (vertices : List Vertex)
    (hn : vertices.Nodup) (hi : ids.Nodup)
    (hids : ∀ j u, Vertex.outside j u ∈ vertices → j ∈ ids)
    (order : List Vertex) (h : fullOptimalOrder B A C typeB ids vertices = some order) :
    vertices.Perm order ∧ ∀ ys : List Vertex, vertices.Perm ys →
        maskCost B A C typeB (fun _ => true) [] order ≤
          maskCost B A C typeB (fun _ => true) [] ys := by
  obtain ⟨o,ho,hp,hopt⟩ := fullOptimalOrder_exists B A C typeB ids vertices hn hi hids
  rw [h] at ho
  have he : order=o := Option.some.inj ho
  subst o
  exact ⟨hp,hopt⟩

#print axioms reconstructOrder_exact
#print axioms fullOptimalOrder_exists
#print axioms fullOptimalOrder_correct
end ComponentOrderCost
