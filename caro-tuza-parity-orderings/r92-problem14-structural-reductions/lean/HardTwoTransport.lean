/- SPDX-License-Identifier: MIT -/
import HardTwoWitness

namespace Problem14
open GraphDeletionBridge ComponentOrderCost
variable {V W : Type}

/-- Neighbor-count objective is invariant under an adjacency-preserving
encoding on the actual vertex lists. -/
theorem rawCost_map_preserve (A : V→V→Bool) (B : W→W→Bool) (f : V→W)
    (typeB : Bool) (verts before after : List V)
    (hb : before⊆verts) (ha : after⊆verts)
    (hAdj : ∀ u∈verts,∀ v∈verts,A u v=B (f u) (f v)) :
    rawCost A typeB before after=rawCost B typeB (before.map f) (after.map f) := by
  induction after generalizing before with
  | nil=>rfl
  | cons v xs ih =>
    have hv := ha List.mem_cons_self
    have hxs : xs⊆verts := fun _ hm=>ha (List.mem_cons_of_mem _ hm)
    have hb' : before++[v]⊆verts := by
      intro u hu
      rcases List.mem_append.mp hu with hu|hu
      · exact hb hu
      · simp at hu;subst u;exact hv
    have count_eq (ys : List V) (hy : ys⊆verts) :
        ys.countP (A v)=(ys.map f).countP (B (f v)) := by
      rw [List.countP_map]
      apply List.countP_congr
      intro y hy'
      rw [hAdj v hv y (hy hy')]
      rfl
    simp only [rawCost,List.map_cons,count_eq before hb,count_eq xs hxs]
    rw [ih (before++[v]) hb' hxs,List.map_append,List.map_cons,List.map_nil]

theorem TypeA_map_preserve (A : V→V→Bool) (B : W→W→Bool) (f : V→W)
    (verts ws : List V) (h : TypeA A verts)
    (hAdj : ∀ u∈verts,∀ v∈verts,A u v=B (f u) (f v))
    (hP : ws.Perm verts) : TypeA B (ws.map f) := by
  obtain ⟨order,horder,hcost⟩ := h
  refine ⟨order.map f,(hP.trans horder).map f,?_⟩
  have he := rawCost_map_preserve A B f false verts [] order (by simp)
    (fun _ hv=>horder.mem_iff.mpr hv) hAdj
  exact he.symm.trans hcost

/-- The canonical hard case theorem transfers to any actual graph with
an explicit matching/complete-incidence encoding. The structural
classification producing this encoding is a separate paper argument. -/
theorem hardTwo_TypeA_of_encoding (s t : Nat) (ht : 0<t)
    (hs : s%2=0) (htEven : t%2=0)
    (A : V→V→Bool) (verts : List V) (f : HardTwoVertex s t→V)
    (hperm : verts.Perm ((hardTwoVertices s t).map f))
    (hAdj : ∀ u∈hardTwoVertices s t,∀ v∈hardTwoVertices s t,hardTwoAdj u v=A (f u) (f v)) :
    TypeA A verts := by
  obtain ⟨order,horder,hcost⟩ := TypeA_map_preserve hardTwoAdj A f
    (hardTwoVertices s t) (hardTwoVertices s t) (hardTwo_TypeA s t ht hs htEven)
    hAdj (List.Perm.refl _)
  exact ⟨order,hperm.trans horder,hcost⟩

#print axioms rawCost_map_preserve
#print axioms TypeA_map_preserve
#print axioms hardTwo_TypeA_of_encoding
end Problem14
