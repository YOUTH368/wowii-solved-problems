/- SPDX-License-Identifier: MIT -/
import ExhaustiveGraphOptimizer

namespace ComponentOrderCost
open ExactMinPlus SixSignatureDP

def attachCover (cv : List Vertex) (z : LocalEntry) : LocalEntry :=
  {z with witness := cv :: z.witness}

def coverResults (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (ids : List Nat) (vertices : List Vertex) : List LocalEntry :=
  (ParityAutomaton.allPermutations (vertices.filter isCover)).filterMap (fun cv =>
    (optimalEntry B A C typeB cv ids (actualOptions vertices cv)).map (attachCover cv))

def fullOptimizer (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (ids : List Nat) (vertices : List Vertex) : Option LocalEntry :=
  chooseMinimum (vectorPenalty typeB) (coverResults B A C typeB ids vertices)

theorem coverResults_exact (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (ids : List Nat) (vertices : List Vertex) (r : LocalEntry) :
    r ∈ coverResults B A C typeB ids vertices ↔
      ∃ cv z, (vertices.filter isCover).Perm cv ∧
        optimalEntry B A C typeB cv ids (actualOptions vertices cv) = some z ∧
        attachCover cv z = r := by
  unfold coverResults
  constructor
  · intro h
    obtain ⟨cv,hcv,he⟩ := List.mem_filterMap.mp h
    cases hz : optimalEntry B A C typeB cv ids (actualOptions vertices cv) with
    | none => simp [hz] at he
    | some z =>
      exact ⟨cv,z,(ParityAutomaton.allPermutations_exact _ _).mp hcv,hz,by simpa [hz] using he⟩
  · rintro ⟨cv,z,hcv,hz,rfl⟩
    apply List.mem_filterMap.mpr
    exact ⟨cv,(ParityAutomaton.allPermutations_exact _ _).mpr hcv,by simp [hz]⟩

/-- Complete reference optimizer over all cover orders and all local
physical vertex permutations. Its result is an exact optimum among
ALL physical permutations of the graph's vertex list. -/
theorem full_graph_optimizer_exact
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (ids : List Nat) (vertices : List Vertex)
    (hn : vertices.Nodup) (hi : ids.Nodup)
    (hids : ∀ j u, Vertex.outside j u ∈ vertices → j ∈ ids)
    (r : LocalEntry) (hr : fullOptimizer B A C typeB ids vertices = some r) :
    ∃ zs : List Vertex, vertices.Perm zs ∧
      maskCost B A C typeB (fun _ => true) [] zs = r.cost + vectorPenalty typeB r.signature ∧
      ∀ ys : List Vertex, vertices.Perm ys →
        maskCost B A C typeB (fun _ => true) [] zs ≤
          maskCost B A C typeB (fun _ => true) [] ys := by
  obtain ⟨hm,hopt⟩ := (chooseMinimum_spec (vectorPenalty typeB)
    (coverResults B A C typeB ids vertices)).2 r hr
  obtain ⟨cv,z,hcv,hz,he⟩ := (coverResults_exact B A C typeB ids vertices r).mp hm
  obtain ⟨zs,hzp,_,hzc,_⟩ := fixed_cover_graph_optimizer B A C typeB ids vertices cv
    hn hi hids hcv z hz
  have hscore : maskCost B A C typeB (fun _ => true) [] zs =
      r.cost + vectorPenalty typeB r.signature := by
    rw [← he,hzc]
    rfl
  refine ⟨zs,hzp,hscore,?_⟩
  intro ys hy
  let cv' := ys.filter isCover
  have hcv' : (vertices.filter isCover).Perm cv' := hy.filter _
  obtain ⟨z',hz'⟩ := fixed_cover_optimizer_exists B A C typeB ids vertices cv' hn hi hids hcv'
  obtain ⟨ys',_,_,hys'cost,hys'opt⟩ := fixed_cover_graph_optimizer
    B A C typeB ids vertices cv' hn hi hids hcv' z' hz'
  have hm' := (coverResults_exact B A C typeB ids vertices (attachCover cv' z')).mpr
    ⟨cv',z',hcv',hz',rfl⟩
  have hs := hopt _ hm'
  have hs' : maskCost B A C typeB (fun _ => true) [] zs ≤
      maskCost B A C typeB (fun _ => true) [] ys' := by
    rw [hscore,hys'cost]
    exact hs
  exact Nat.le_trans hs' (hys'opt ys hy rfl)

theorem full_graph_optimizer_exists
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (ids : List Nat) (vertices : List Vertex)
    (hn : vertices.Nodup) (hi : ids.Nodup)
    (hids : ∀ j u, Vertex.outside j u ∈ vertices → j ∈ ids) :
    ∃ r, fullOptimizer B A C typeB ids vertices = some r := by
  let cv := vertices.filter isCover
  obtain ⟨z,hz⟩ := fixed_cover_optimizer_exists B A C typeB ids vertices cv
    hn hi hids (List.Perm.refl _)
  have hm := (coverResults_exact B A C typeB ids vertices (attachCover cv z)).mpr
    ⟨cv,z,List.Perm.refl _,hz,rfl⟩
  cases he : fullOptimizer B A C typeB ids vertices with
  | none =>
    have hnil := (chooseMinimum_spec (vectorPenalty typeB)
      (coverResults B A C typeB ids vertices)).1.mp he
    rw [hnil] at hm
    contradiction
  | some r => exact ⟨r,rfl⟩

/-- No feasibility or optimizer existence assumption: the executable
finite reference returns a certified minimum score for the graph. -/
theorem full_graph_optimizer
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (ids : List Nat) (vertices : List Vertex)
    (hn : vertices.Nodup) (hi : ids.Nodup)
    (hids : ∀ j u, Vertex.outside j u ∈ vertices → j ∈ ids) :
    ∃ r zs, fullOptimizer B A C typeB ids vertices = some r ∧
      vertices.Perm zs ∧
      maskCost B A C typeB (fun _ => true) [] zs = r.cost + vectorPenalty typeB r.signature ∧
      ∀ ys : List Vertex, vertices.Perm ys →
        maskCost B A C typeB (fun _ => true) [] zs ≤
          maskCost B A C typeB (fun _ => true) [] ys := by
  obtain ⟨r,hr⟩ := full_graph_optimizer_exists B A C typeB ids vertices hn hi hids
  obtain ⟨zs,hz⟩ := full_graph_optimizer_exact B A C typeB ids vertices hn hi hids r hr
  exact ⟨r,zs,hr,hz⟩

#print axioms coverResults_exact
#print axioms full_graph_optimizer_exact
#print axioms full_graph_optimizer_exists
#print axioms full_graph_optimizer
end ComponentOrderCost
