/- SPDX-License-Identifier: MIT -/
import GraphDeletionBridge

namespace GraphDeletionBridge
open NeighborhoodObstruction
variable {V : Type} [BEq V] [LawfulBEq V]

/-- Reachability within n edges, by repeatedly expanding a finite reached
set. The previous layer is evaluated once and reused for all vertices. -/
def reachTo (A : V→V→Bool) (vs : List V) (r : V) : Nat→List V
  | 0 => vs.filter (·==r)
  | n+1 =>
    let prev := reachTo A vs r n
    vs.filter (fun u => prev.contains u || prev.any (A u))

theorem reachTo_mem (A : V→V→Bool) (vs : List V) (r : V) (n : Nat) (u : V) :
    u∈reachTo A vs r n ↔ ∃ xs,VPath A vs u r xs ∧ xs.length≤n := by
  induction n generalizing u with
  | zero =>
    simp only [reachTo,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨hu,rfl⟩
      exact ⟨[],.nil u hu,by simp⟩
    · rintro ⟨xs,hp,hn⟩
      have he : xs=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
      subst xs
      cases hp with
      | nil _ hu => exact ⟨hu,rfl⟩
  | succ n ih =>
    simp only [reachTo,List.mem_filter,Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true]
    constructor
    · rintro ⟨hu,hprev|⟨v,hv,he⟩⟩
      · obtain ⟨xs,hp,hl⟩ := (ih u).mp hprev
        exact ⟨xs,hp,by omega⟩
      · obtain ⟨xs,hp,hl⟩ := (ih v).mp hv
        exact ⟨v::xs,.cons u v hu he hp,by simp; omega⟩
    · rintro ⟨xs,hp,hl⟩
      cases hp with
      | nil u hu =>
        exact ⟨hu,Or.inl ((ih r).mpr ⟨[],.nil r hu,by simp⟩)⟩
      | cons u v hu he hp =>
        exact ⟨hu,Or.inr ⟨v,(ih v).mpr ⟨_,hp,by simp at hl; omega⟩,he⟩⟩

omit [BEq V] [LawfulBEq V] in
theorem induced_nodup (A : V→V→Bool) (xs : List V)
    (h : InducedWord A xs) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    cases xs with
    | nil => simp
    | cons v rest =>
      exact List.nodup_cons.mpr ⟨h.1,ih h.2.2.2⟩

omit [BEq V] [LawfulBEq V] in
theorem bounded_reachable (A : V→V→Bool) (vs : List V) (u r : V)
    (h : ∃ xs,VPath A vs u r xs) : ∃ xs,VPath A vs u r xs ∧ xs.length≤vs.length := by
  obtain ⟨ys,hs⟩ := shortest_exists A vs u r h
  have hn := induced_nodup A (u::ys) (shortest_induced hs)
  have hm : u::ys⊆vs := fun x hx=>hs.1.vertices_mem x hx
  have hlen := hn.length_le_of_subset hm
  exact ⟨ys,hs.1,by simp at hlen; omega⟩

def componentList (A : V→V→Bool) (vs : List V) (r : V) : List V :=
  reachTo A vs r vs.length

theorem componentList_mem (A : V→V→Bool) (vs : List V) (r u : V) :
    u∈componentList A vs r ↔ ∃ xs,VPath A vs u r xs := by
  rw [componentList,reachTo_mem]
  exact ⟨fun ⟨xs,hp,_⟩=>⟨xs,hp⟩,bounded_reachable A vs u r⟩

theorem componentList_correct (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (vs : List V) (r : V) (hr : r∈vs) :
    Component A vs (componentList A vs r) r := by
  refine ⟨(componentList_mem A vs r r).mpr ⟨[],.nil r hr⟩,?_,?_⟩
  · intro v hv
    obtain ⟨_,hp⟩ := (componentList_mem A vs r v).mp hv
    exact hp.source_mem
  · intro v _
    rw [componentList_mem]
    constructor <;> rintro ⟨xs,hp⟩ <;> obtain ⟨ys,hy,_⟩ := hp.reverse_exists sym <;> exact ⟨ys,hy⟩

#print axioms reachTo_mem
#print axioms induced_nodup
#print axioms bounded_reachable
#print axioms componentList_mem
#print axioms componentList_correct
end GraphDeletionBridge
