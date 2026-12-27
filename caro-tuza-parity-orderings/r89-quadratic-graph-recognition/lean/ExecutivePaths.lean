/- SPDX-License-Identifier: MIT -/
import FiniteComponentSearch

namespace GraphDeletionBridge
open NeighborhoodObstruction
variable {V : Type} [BEq V] [LawfulBEq V]

/-- Extract a concrete path by following successively earlier reachable
layers. The function does not search all walks. -/
def pathExec (A : V→V→Bool) (vs : List V) (r : V) : Nat→V→Option (List V)
  | 0,u => if vs.contains u && (u==r) then some [] else none
  | n+1,u =>
    if vs.contains u then
      if u==r then some [] else
        match (reachTo A vs r n).find? (A u) with
        | none=>none
        | some v=>(pathExec A vs r n v).map (v::·)
    else none

theorem pathExec_sound (A : V→V→Bool) (vs : List V) (r : V) (n : Nat) (u : V)
    (xs : List V) (h : pathExec A vs r n u=some xs) :
    VPath A vs u r xs ∧ xs.length≤n := by
  induction n generalizing u xs with
  | zero =>
    unfold pathExec at h
    split at h
    · rename_i hh
      simp at hh
      simp at h
      obtain ⟨hu,hr⟩ := hh
      subst r
      subst xs
      exact ⟨.nil u hu,by simp⟩
    · contradiction
  | succ n ih =>
    unfold pathExec at h
    split at h
    · rename_i hh
      have hu := List.contains_iff_mem.mp hh
      split at h
      · rename_i hEq
        have hur := beq_iff_eq.mp hEq
        subst r
        simp at h
        subst xs
        exact ⟨.nil u hu,by simp⟩
      · split at h
        · contradiction
        · rename_i v he
          have hEdge := List.find?_some he
          cases hx : pathExec A vs r n v with
          | none => simp [hx] at h
          | some ys =>
            simp only [hx,Option.map_some,Option.some.injEq] at h
            subst xs
            obtain ⟨hp,hl⟩ := ih v ys hx
            exact ⟨.cons u v hu hEdge hp,by simp; omega⟩
    · contradiction

theorem pathExec_complete (A : V→V→Bool) (vs : List V) (r : V) (n : Nat) (u : V)
    (hm : u∈reachTo A vs r n) : ∃ xs,pathExec A vs r n u=some xs := by
  induction n generalizing u with
  | zero =>
    obtain ⟨hu,he⟩ := List.mem_filter.mp hm
    exact ⟨[],by simp [pathExec,hu,he]⟩
  | succ n ih =>
    obtain ⟨ys,hy,hLen⟩ := (reachTo_mem A vs r (n+1) u).mp hm
    have hu := hy.source_mem
    by_cases he : u=r
    · subst r; exact ⟨[],by simp [pathExec,hu]⟩
    · have hNext : ∃ v∈reachTo A vs r n,A u v=true := by
        cases hy with
        | nil r _ => exact False.elim (he rfl)
        | cons u v hv hEdge hpath =>
          exact ⟨v,(reachTo_mem A vs r n v).mpr ⟨_,hpath,by simp at hLen; omega⟩,hEdge⟩
      cases hf : (reachTo A vs r n).find? (A u) with
      | none =>
        obtain ⟨v,hv,hEdge⟩ := hNext
        exact False.elim ((List.find?_eq_none.mp hf) v hv hEdge)
      | some v =>
        obtain ⟨xs,hx⟩ := ih v (List.mem_of_find?_eq_some hf)
        exact ⟨v::xs,by simp [pathExec,hu,he,hf,hx]⟩

theorem pathExec_iff (A : V→V→Bool) (vs : List V) (r : V) (n : Nat) (u : V) :
    (∃ xs,pathExec A vs r n u=some xs) ↔ ∃ xs,VPath A vs u r xs ∧ xs.length≤n := by
  constructor
  · rintro ⟨xs,hx⟩;exact ⟨xs,pathExec_sound A vs r n u xs hx⟩
  · intro h;exact pathExec_complete A vs r n u ((reachTo_mem A vs r n u).mpr h)

def firstPath (A : V→V→Bool) (vs : List V) (u v : V) : Option (List V) :=
  (List.range (vs.length+1)).findSome? (fun n=>pathExec A vs v n u)

theorem firstPath_exists (A : V→V→Bool) (vs : List V) (u v : V)
    (h : ∃ xs,VPath A vs u v xs) : ∃ xs,firstPath A vs u v=some xs := by
  obtain ⟨xs,hp,hl⟩ := bounded_reachable A vs u v h
  obtain ⟨ys,hy⟩ := (pathExec_iff A vs v vs.length u).mpr ⟨xs,hp,hl⟩
  exact CertifiedDeletion.findSome_exists _ _ ⟨vs.length,List.mem_range.mpr (by omega),ys,hy⟩

/-- Earliest successful fuel produces a shortest path. -/
theorem firstPath_sound (A : V→V→Bool) (vs : List V) (u v : V) (xs : List V)
    (h : firstPath A vs u v=some xs) : ∃ n, n≤vs.length ∧ pathExec A vs v n u=some xs ∧
      VPath A vs u v xs := by
  obtain ⟨n,hn,hx⟩ := CertifiedDeletion.findSome_witness _ _ _ h
  exact ⟨n,by have := List.mem_range.mp hn;omega,hx,(pathExec_sound A vs v n u xs hx).1⟩

#print axioms pathExec_sound
#print axioms pathExec_complete
#print axioms pathExec_iff
#print axioms firstPath_exists
#print axioms firstPath_sound
end GraphDeletionBridge
