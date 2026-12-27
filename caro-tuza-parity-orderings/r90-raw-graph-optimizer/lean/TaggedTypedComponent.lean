/- SPDX-License-Identifier: MIT -/
import TagBijection
import EmbeddedGlobalOptimizer

namespace GraphDeletionBridge
open ComponentOrderCost ParityAutomaton GlobalTypedBridge
variable {V : Type}

/-- Actual physical local vertex tags, not an assumed embedding. -/
def tagEmbed {k m : Nat} (j : Nat) : LocalVertex k m → Vertex
  | .inl u => .cover u.val
  | .inr u => .outside j u.val

theorem tagEmbed_injective {k m : Nat} (j : Nat) (u v : LocalVertex k m) :
    tagEmbed j u = tagEmbed j v → u=v := by
  cases u <;> cases v <;> simp [tagEmbed, Fin.ext_iff]

def untagCover (k : Nat) : Vertex → Option (Fin k)
  | .cover u => if h : u<k then some ⟨u,h⟩ else none
  | .outside _ _ => none

def coverOrderIndices (k : Nat) (cv : List Vertex) : List (Fin k) :=
  cv.filterMap (untagCover k)

theorem coverOrderIndices_exact {k m : Nat} (j : Nat) (cv : List Vertex)
    (h : ∀ v∈cv, ∃ u : Fin k, v=.cover u.val) :
    ((coverOrderIndices k cv).map (Sum.inl : Fin k→LocalVertex k m)).map (tagEmbed j)=cv := by
  induction cv with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨u,rfl⟩ := h v (by simp)
    have ht := ih (fun v hv=>h v (by simp [hv]))
    simp [coverOrderIndices,untagCover,u.isLt,tagEmbed] at ht ⊢
    exact ht

theorem tagEmbed_image (S : List V) (CS : List (List V)) (j : Nat) (hj : j<CS.length) :
    ((localVertices S.length (CS[j]?.getD []).length).map (tagEmbed j)).Perm
      ((tags S CS).filter (localView j)) := by
  apply (List.perm_ext_iff_of_nodup ?_ (List.filter_sublist.nodup (tags_nodup S CS))).mpr
  · intro v
    rw [List.mem_map,List.mem_filter]
    cases v with
    | cover u =>
      rw [cover_tag_mem]
      constructor
      · rintro ⟨a,_,he⟩
        cases a with
        | inl x => simp [tagEmbed] at he; subst u; exact ⟨x.isLt,rfl⟩
        | inr x => simp [tagEmbed] at he
      · rintro ⟨hu,_⟩
        exact ⟨.inl ⟨u,hu⟩,localVertices_all _,rfl⟩
    | outside i u =>
      rw [outside_tag_mem]
      constructor
      · rintro ⟨a,_,he⟩
        cases a with
        | inl x => simp [tagEmbed] at he
        | inr x =>
          simp [tagEmbed] at he
          obtain ⟨rfl,rfl⟩ := he
          exact ⟨⟨hj,x.isLt⟩,by simp [localView]⟩
      · rintro ⟨⟨hi,hu⟩,he⟩
        have hij : i=j := by simpa [localView] using he
        subst i
        exact ⟨.inr ⟨u,hu⟩,localVertices_all _,rfl⟩
  · exact List.Pairwise.map _ (fun a b h he=>h (tagEmbed_injective j a b he))
      (localVertices_nodup _ _)

def tagTypedComponent (G : V→V→Bool) (S : List V) (CS : List (List V)) (j t : Nat)
    (base : Fin (CS[j]?.getD []).length → Fin t) (D : Fin t→Fin t→Bool) :
      TypedComponent S.length where
  m := (CS[j]?.getD []).length
  t := t
  base := base
  B := fun u v=>coverAdj G S u.val v.val
  X := fun u v=>crossAdj G S CS j u.val v.val
  E := fun u v=>internalAdj G S CS j u.val v.val
  D := D
  emb := tagEmbed j
  coverOrder := coverOrderIndices S.length

/-- Only homogeneity is needed; every other Valid field is proved
for the actual raw tag encoding, including exact cover-order inverse. -/
theorem tagTypedComponent_valid (G : V→V→Bool) (S : List V) (CS : List (List V)) (j t : Nat)
    (base : Fin (CS[j]?.getD []).length → Fin t) (D : Fin t→Fin t→Bool)
    (hj : j<CS.length)
    (hb : ∀ u v, u≠v → internalAdj G S CS j u.val v.val=D (base u) (base v)) :
    (tagTypedComponent G S CS j t base D).Valid (coverAdj G S) (crossAdj G S CS)
      (internalAdj G S CS) (tags S CS) j := by
  refine ⟨hb,tagEmbed_image S CS j hj,?_,?_,tagEmbed_injective j,?_⟩
  · intro u v
    cases u <;> cases v <;> simp [tagTypedComponent,tagEmbed,localAdj,adj]
  · intro u
    cases u <;> rfl
  · intro cv hp
    apply coverOrderIndices_exact
    intro v hv
    have hm := List.mem_filter.mp (hp.mem_iff.mpr hv)
    cases v with
    | cover u => exact ⟨⟨u,(cover_tag_mem S CS u).mp hm.1⟩,rfl⟩
    | outside i u => simp [isCover] at hm

#print axioms tagEmbed_injective
#print axioms coverOrderIndices_exact
#print axioms tagEmbed_image
#print axioms tagTypedComponent_valid
end GraphDeletionBridge
