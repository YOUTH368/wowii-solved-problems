/- SPDX-License-Identifier: MIT -/
import ExecutivePaths

namespace GraphDeletionBridge
open NeighborhoodObstruction
variable {V : Type} [BEq V] [LawfulBEq V]

theorem findSome_first {α : Type} (f : Nat→Option α) (ns : List Nat) (x : α)
    (hs : ns.Pairwise (·<·)) (h : ns.findSome? f=some x) :
    ∃ n∈ns,f n=some x ∧ ∀ m∈ns,m<n→f m=none := by
  induction ns with
  | nil => simp at h
  | cons n ns ih =>
    simp only [List.findSome?_cons] at h
    obtain ⟨hn, hns⟩ := List.pairwise_cons.mp hs
    cases he : f n with
    | some y =>
      rw [he] at h
      injection h with hEq
      subst y
      refine ⟨n,List.mem_cons_self,he,?_⟩
      intro m hm hlt
      rcases List.mem_cons.mp hm with hmn|hm
      · omega
      · have := hn m hm
        omega
    | none =>
      rw [he] at h
      obtain ⟨a,ha,hfa,hfirst⟩ := ih hns h
      refine ⟨a,List.mem_cons_of_mem _ ha,hfa,?_⟩
      intro m hm hlt
      rcases List.mem_cons.mp hm with rfl|hm
      · exact he
      · exact hfirst m hm hlt

theorem firstPath_shortest (A : V→V→Bool) (vs : List V) (u v : V) (xs : List V)
    (h : firstPath A vs u v=some xs) : Shortest A vs u v xs := by
  obtain ⟨n,hn,hEq,hfirst⟩ := findSome_first (fun n=>pathExec A vs v n u)
    (List.range (vs.length+1)) xs List.pairwise_lt_range h
  have hin := List.mem_range.mp hn
  obtain ⟨hp,hlen⟩ := pathExec_sound A vs v n u xs hEq
  refine ⟨hp,?_⟩
  intro ys hy
  by_cases he : xs.length≤ys.length
  · exact he
  · have hylt : ys.length<n := by omega
    have hymem : ys.length∈List.range (vs.length+1) := List.mem_range.mpr (by omega)
    obtain ⟨out,hout⟩ := (pathExec_iff A vs v ys.length u).mpr ⟨ys,hy,Nat.le_refl _⟩
    rw [hfirst ys.length hymem hylt] at hout
    contradiction

#print axioms findSome_first
#print axioms firstPath_shortest
end GraphDeletionBridge
