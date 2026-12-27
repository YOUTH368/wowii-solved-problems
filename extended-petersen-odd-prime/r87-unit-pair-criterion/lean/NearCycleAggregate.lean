/- SPDX-License-Identifier: MIT -/
import PrimeCyclePath
set_option warningAsError true
namespace EPGHole

section Generic
variable {I V : Type*} [DecidableEq V]

/-- Regroup one selected item and two residual lists from each slot into
one selected prefix followed by all of the pairs of residual lists. -/
theorem key_near_regroup (l : List I) (e : I → V) (a b : I → List V) :
    (l.map e ++ l.flatMap (fun i => a i ++ b i)).Perm
      (l.flatMap (fun i => [e i] ++ a i ++ b i)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    apply List.perm_iff_count.mpr
    intro v
    have hh := List.perm_iff_count.mp ih v
    simp only [List.map_cons,List.flatMap_cons,List.cons_append,List.nil_append,
      List.count_cons,List.count_append] at hh ⊢
    omega

/-- Assemble a key plus reindexed near lists into complete local cycles:
the only reindex premise is exact list permutation, never a set-level
coverage hypothesis. -/
theorem key_near_reindex (l : List I) (e : I → V) (a b c : I → List V)
    (near : List V)
    (hNear : near.Perm (l.flatMap (fun i => a i ++ b i)))
    (hCycle : ∀ i ∈ l, ([e i] ++ a i ++ b i).Perm (c i)) :
    (l.map e ++ near).Perm (l.flatMap c) := by
  apply (hNear.append_left _).trans
  apply (key_near_regroup l e a b).trans
  exact (List.Perm.refl l).flatMap hCycle
end Generic

variable {m : ℕ} [Fact (m+1).Prime]

def cycleFirst (u d : R m) : List (Edge (R m)) := pairedEdges (primePath u d)
def cycleSecond (u d : R m) : List (Edge (R m)) := pairedEdges (primePath u d).tail
def cycleFull (u d : R m) : List (Edge (R m)) :=
    List.ofFn (fun i : Fin (m+1) => (primeWalk u d i,primeWalk u d i+d))

/-- Exact directed cycle coverage by the selected key edge and its two
near-perfect residual lists. This identity needs no primality-based
nonzero-difference assumption; those enter the Near conclusions. -/
theorem primeCycleBlock_perm (u d : R m) :
    ([(u,u+d)] ++ cycleFirst u d ++ cycleSecond u d).Perm (cycleFull u d) := by
  unfold cycleFirst cycleSecond cycleFull
  rw [← prime_cycle_edges]
  apply List.Perm.trans ?_ ((path_split (primePath u d)).symm.append_right [(u,u+d)])
  apply List.perm_iff_count.mpr
  intro e
  simp only [List.count_append]
  omega

/-- For nonzero differences in an odd prime cyclic group, the two residual
matchings miss exactly the two selected endpoints and partition the
remaining directed cycle, even after arbitrary reindexing of residual lists. -/
theorem primeKeyNear_cover {I : Type*} (l : List I) (u d : I → R m)
    (near : List (Edge (R m)))
    (hNear : near.Perm (l.flatMap (fun i => cycleFirst (u i) (d i) ++ cycleSecond (u i) (d i))))
    (hd : ∀ i ∈ l, d i ≠ 0) (he : m%2=0) :
    ((l.map (fun i => (u i,u i+d i))) ++ near).Perm
      (l.flatMap (fun i => cycleFull (u i) (d i))) ∧
    (∀ i ∈ l, Near (cycleFirst (u i) (d i)) (u i) ∧
      Near (cycleSecond (u i) (d i)) (u i+d i)) := by
  refine ⟨key_near_reindex l _ _ _ _ near hNear
    (fun i _ => primeCycleBlock_perm (u i) (d i)),?_⟩
  intro i hi
  exact ⟨(prime_cycle_near_split (u i) (d i) (hd i hi) he).1,
    (prime_cycle_near_split (u i) (d i) (hd i hi) he).2.1⟩

#print axioms key_near_regroup
#print axioms key_near_reindex
#print axioms primeCycleBlock_perm
#print axioms primeKeyNear_cover
end EPGHole
