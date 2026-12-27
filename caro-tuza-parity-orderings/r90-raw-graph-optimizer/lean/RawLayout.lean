/- SPDX-License-Identifier: MIT -/
import TagBijection
import CertifiedDeletionSearch

namespace GraphDeletionBridge
open CertifiedDeletion ComponentOrderCost
variable {V : Type} [BEq V] [LawfulBEq V]

theorem rawLayout_nodup (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (vs S : List V) (hN : vs.Nodup) (hS : S.Nodup) :
    (S++(components A (survivors vs S)).flatten).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨hS,components_flatten_nodup A sym _ (List.filter_sublist.nodup hN),?_⟩
  intro u hu v hv he
  subst v
  exact ((survivor_mem vs S u).mp ((components_flatten_mem A _ u).mp hv)).2 hu

theorem rawLayout_perm (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (vs S : List V) (hN : vs.Nodup) (hS : S.Nodup) (hsub : S⊆vs) :
    vs.Perm (S++(components A (survivors vs S)).flatten) := by
  refine (List.perm_ext_iff_of_nodup hN (rawLayout_nodup A sym vs S hN hS)).mpr ?_
  intro v
  rw [List.mem_append,components_flatten_mem,survivor_mem]
  constructor
  · intro hv
    by_cases he : v∈S
    · exact Or.inl he
    · exact Or.inr ⟨hv,he⟩
  · intro h
    exact h.elim (fun h=>hsub h) (fun h=>h.1)

/-- A total map used only at valid tags. For the empty graph no vertex is
ever decoded and the default need not have any graph membership. -/
def decodeDefault (default : V) (S : List V) (CS : List (List V)) (v : Vertex) : V :=
  (decode S CS v).getD default

omit [BEq V] [LawfulBEq V] in
theorem decodeDefault_exact (default : V) (S : List V) (CS : List (List V))
    (v : Vertex) (hv : v∈tags S CS) : decode S CS v=some (decodeDefault default S CS v) := by
  obtain ⟨x,hx⟩ := (decode_some_mem_iff S CS v).mp hv
  simp [decodeDefault,hx]

omit [BEq V] [LawfulBEq V] in
theorem decodeDefault_inj (default : V) (S : List V) (CS : List (List V))
    (hn : (S++CS.flatten).Nodup) (v w : Vertex)
    (hv : v∈tags S CS) (hw : w∈tags S CS)
    (he : decodeDefault default S CS v=decodeDefault default S CS w) : v=w := by
  apply decode_injective S CS hn v w hv hw
  rw [decodeDefault_exact default S CS v hv,decodeDefault_exact default S CS w hw,he]

theorem mapped_nodup_of_inj {α β : Type} (f : α→β) (xs : List α)
    (hn : xs.Nodup) (hi : ∀ u∈xs,∀ v∈xs,f u=f v→u=v) : (xs.map f).Nodup := by
  induction xs with
  | nil=>simp
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hxs (fun u hu v hv=>hi u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))⟩
    intro he
    obtain ⟨v,hv,heq⟩ := List.mem_map.mp he
    have H := hi v (List.mem_cons_of_mem _ hv) x List.mem_cons_self heq
    exact hx (H ▸ hv)

omit [BEq V] [LawfulBEq V] in
theorem decodeTags_perm (default : V) (S : List V) (CS : List (List V))
    (hn : (S++CS.flatten).Nodup) :
    (tags S CS).map (decodeDefault default S CS) |>.Perm (S++CS.flatten) := by
  refine (List.perm_ext_iff_of_nodup (mapped_nodup_of_inj _ _ (tags_nodup S CS)
    (fun u hu v hv=>decodeDefault_inj default S CS hn u v hu hv)) hn).mpr ?_
  intro x
  rw [raw_mem_decode]
  constructor
  · rintro h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact ⟨v,hv,decodeDefault_exact default S CS v hv⟩
  · rintro ⟨v,hv,hx⟩
    exact List.mem_map.mpr ⟨v,hv,by simp [decodeDefault,hx]⟩

theorem decoded_adjacency (default : V) (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (S vs : List V) (v w : Vertex)
    (hv : v∈tags S (components A vs)) (hw : w∈tags S (components A vs)) :
    adj (coverAdj A S) (crossAdj A S (components A vs)) (internalAdj A S (components A vs)) v w =
      A (decodeDefault default S (components A vs) v) (decodeDefault default S (components A vs) w) := by
  rw [tagged_adjacency_exact A sym S vs v w hv hw,
    decodeDefault_exact default _ _ v hv,decodeDefault_exact default _ _ w hw]
  rfl

#print axioms rawLayout_nodup
#print axioms rawLayout_perm
#print axioms decodeDefault_inj
#print axioms decodeTags_perm
#print axioms decoded_adjacency
end GraphDeletionBridge
