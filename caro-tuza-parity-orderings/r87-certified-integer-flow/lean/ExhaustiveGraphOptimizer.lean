/- SPDX-License-Identifier: MIT -/
import ActualGlobalOptimizer
import ActualRowMin

namespace ComponentOrderCost
open ExactMinPlus SixSignatureDP

def actualOptions (vertices cv : List Vertex) (j : Nat) : List (List Vertex) :=
  (ParityAutomaton.allPermutations (vertices.filter (localView j))).filter
    (fun w => decide (w.filter isCover = cv))

theorem actualOptions_exact (vertices cv : List Vertex) (j : Nat) (w : List Vertex) :
    w ∈ actualOptions vertices cv j ↔
      (vertices.filter (localView j)).Perm w ∧ w.filter isCover = cv := by
  simp [actualOptions,ParityAutomaton.allPermutations_exact]

theorem actualOptions_valid (vertices cv : List Vertex)
    (hn : vertices.Nodup) (j : Nat) (w : List Vertex)
    (hw : w ∈ actualOptions vertices cv j) :
    w.Nodup ∧ w.filter isCover = cv ∧ ∀ v ∈ w, localView j v = true := by
  obtain ⟨hp,hcv⟩ := (actualOptions_exact vertices cv j w).mp hw
  refine ⟨hp.nodup (List.Pairwise.filter _ hn),hcv,?_⟩
  intro v hv
  exact (List.mem_filter.mp (hp.mem_iff.mpr hv)).2

/-- The algorithm's local-option feasibility condition is precisely an
actual permutation of the entire vertex list with this cover order. -/
theorem exhaustive_feasible_iff (vertices cv zs : List Vertex)
    (ids : List Nat) (hn : vertices.Nodup)
    (hids : ∀ j u, Vertex.outside j u ∈ vertices → j ∈ ids)
    (hcp : (vertices.filter isCover).Perm cv) :
    globalFeasible ids cv (actualOptions vertices cv) zs ↔
      vertices.Perm zs ∧ zs.filter isCover = cv := by
  constructor
  · rintro ⟨hzn,hzc,hzr,hzm⟩
    refine ⟨(List.perm_ext_iff_of_nodup hn hzn).mpr ?_,hzc⟩
    intro v
    cases v with
    | cover u =>
      have he := hcp.mem_iff (a := Vertex.cover u)
      rw [← hzc] at he
      simpa [isCover] using he
    | outside j u =>
      constructor
      · intro h
        have hj := hids j u h
        have hp := ((actualOptions_exact vertices cv j _).mp (hzr j hj)).1
        have hvp : Vertex.outside j u ∈ vertices.filter (localView j) :=
          List.mem_filter.mpr ⟨h,by simp [localView]⟩
        exact (List.mem_filter.mp (hp.mem_iff.mp hvp)).1
      · intro h
        have hj := hzm j u h
        have hp := ((actualOptions_exact vertices cv j _).mp (hzr j hj)).1
        have hvp : Vertex.outside j u ∈ zs.filter (localView j) :=
          List.mem_filter.mpr ⟨h,by simp [localView]⟩
        exact (List.mem_filter.mp (hp.mem_iff.mpr hvp)).1
  · rintro ⟨hp,hcv⟩
    refine ⟨hp.nodup hn,hcv,?_,?_⟩
    · intro j hj
      apply (actualOptions_exact vertices cv j _).mpr
      refine ⟨hp.filter _,?_⟩
      rw [ProjectionMerge.filter_nested isCover (localView j) zs ?_,hcv]
      intro a ha
      cases a with
      | cover => rfl
      | outside => contradiction
    · intro j u h
      exact hids j u (hp.mem_iff.mpr h)

/-- Fixed cover order: genuine global optimum among *all* physical graph
vertex permutations (not merely among assumed compatible row choices). -/
theorem fixed_cover_graph_optimizer
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (ids : List Nat) (vertices cv : List Vertex)
    (hn : vertices.Nodup) (hi : ids.Nodup)
    (hids : ∀ j u, Vertex.outside j u ∈ vertices → j ∈ ids)
    (hcp : (vertices.filter isCover).Perm cv)
    (z : LocalEntry)
    (hz : optimalEntry B A C typeB cv ids (actualOptions vertices cv) = some z) :
    ∃ zs : List Vertex, vertices.Perm zs ∧ zs.filter isCover = cv ∧
      maskCost B A C typeB (fun _ => true) [] zs = z.cost + vectorPenalty typeB z.signature ∧
      ∀ ys : List Vertex, vertices.Perm ys → ys.filter isCover = cv →
        maskCost B A C typeB (fun _ => true) [] zs ≤
          maskCost B A C typeB (fun _ => true) [] ys := by
  have hcn := hcp.nodup (List.Pairwise.filter _ hn)
  have hcv : ∀ v ∈ cv, isCover v = true := fun v hv =>
    (List.mem_filter.mp (hcp.mem_iff.mpr hv)).2
  obtain ⟨zs,hzf,hscore,hopt⟩ := actual_global_optimizer B A C typeB ids cv
    (actualOptions vertices cv) hi hcn hcv
    (fun j _ w hw => actualOptions_valid vertices cv hn j w hw) z hz
  obtain ⟨hzp,hzc⟩ := (exhaustive_feasible_iff vertices cv zs ids hn hids hcp).mp hzf
  refine ⟨zs,hzp,hzc,hscore.symm,?_⟩
  intro ys hyp hyc
  exact hopt ys ((exhaustive_feasible_iff vertices cv ys ids hn hids hcp).mpr ⟨hyp,hyc⟩)

/-- Every permutation of the cover list extends to a permutation of
the actual graph, simply by adjoining the remaining vertices. -/
theorem cover_order_extend (vertices cv : List Vertex) (hn : vertices.Nodup)
    (hcp : (vertices.filter isCover).Perm cv) :
    ∃ zs, vertices.Perm zs ∧ zs.filter isCover = cv := by
  let zs := cv ++ vertices.filter (fun v => !(isCover v))
  have hcn := hcp.nodup (List.Pairwise.filter _ hn)
  have hcv : ∀ v ∈ cv, isCover v = true := fun v hv =>
    (List.mem_filter.mp (hcp.mem_iff.mpr hv)).2
  have hzn : zs.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hcn,List.Pairwise.filter _ hn,?_⟩
    intro a ha b hb he
    subst b
    have h := hcv a ha
    have hh := (List.mem_filter.mp hb).2
    simp [h] at hh
  refine ⟨zs,(List.perm_ext_iff_of_nodup hn hzn).mpr ?_,?_⟩
  · intro v
    have h1 := hcp.mem_iff (a := v)
    rw [List.mem_append,← h1,List.mem_filter,List.mem_filter]
    cases hv : isCover v <;> simp
  · rw [List.filter_append,List.filter_eq_self.mpr hcv]
    have hempty : (vertices.filter (fun v => !(isCover v))).filter isCover = [] := by
      induction vertices with
      | nil => rfl
      | cons a as ih =>
        cases h : isCover a <;> simp_all
    rw [hempty,List.append_nil]

/-- Existence is not a hypothesis: the fixed-cover finite reference
optimizer always returns a result for an actual cover permutation. -/
theorem fixed_cover_optimizer_exists
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (ids : List Nat) (vertices cv : List Vertex)
    (hn : vertices.Nodup) (hi : ids.Nodup)
    (hids : ∀ j u, Vertex.outside j u ∈ vertices → j ∈ ids)
    (hcp : (vertices.filter isCover).Perm cv) :
    ∃ z, optimalEntry B A C typeB cv ids (actualOptions vertices cv) = some z := by
  have hcn := hcp.nodup (List.Pairwise.filter _ hn)
  have hcv : ∀ v ∈ cv, isCover v = true := fun v hv =>
    (List.mem_filter.mp (hcp.mem_iff.mpr hv)).2
  obtain ⟨zs,hzp,hzc⟩ := cover_order_extend vertices cv hn hcp
  have hz := (exhaustive_feasible_iff vertices cv zs ids hn hids hcp).mpr ⟨hzp,hzc⟩
  cases he : optimalEntry B A C typeB cv ids (actualOptions vertices cv) with
  | none =>
    have hf := (actual_global_optimizer_no_solution B A C typeB ids cv
      (actualOptions vertices cv) hi hcn hcv
      (fun j _ w hw => actualOptions_valid vertices cv hn j w hw)).mp he
    exact (hf ⟨zs,hz⟩).elim
  | some z => exact ⟨z,rfl⟩

#print axioms actualOptions_exact
#print axioms actualOptions_valid
#print axioms exhaustive_feasible_iff
#print axioms fixed_cover_graph_optimizer
#print axioms cover_order_extend
#print axioms fixed_cover_optimizer_exists
end ComponentOrderCost
