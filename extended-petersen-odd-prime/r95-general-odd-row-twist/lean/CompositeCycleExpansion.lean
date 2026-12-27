/- SPDX-License-Identifier: MIT -/
import CompositeThreeRowFirst

namespace CompositeCycleExpansion
variable {A B : Type*}

/-- Each old vertex starts one block; its assigned new vertices are exactly
the internal vertices of the replacement path on its outgoing cycle edge. -/
def block (f : A → List B) (a : A) : List (A ⊕ B) :=
  Sum.inl a :: (f a).map Sum.inr

def expand (f : A → List B) (L : List A) : List (A ⊕ B) :=
  L.flatMap (block f)

theorem block_nodup (f : A → List B) (a : A) (h : (f a).Nodup) :
    (block f a).Nodup := by
  simp only [block,List.nodup_cons,List.mem_map]
  refine ⟨?_,h.map Sum.inr_injective⟩
  rintro ⟨x,_,he⟩
  cases he

theorem block_disjoint (f : A → List B) {a b : A} (hab : a≠b)
    (hf : List.Disjoint (f a) (f b)) : List.Disjoint (block f a) (block f b) := by
  intro z hz hw
  simp only [block,List.mem_cons,List.mem_map] at hz hw
  rcases hz with rfl|⟨x,hx,rfl⟩ <;> rcases hw with hw|⟨y,hy,hw⟩
  · exact hab (Sum.inl.inj hw)
  · cases hw
  · cases hw
  · exact hf hx ((Sum.inr.inj hw) ▸ hy)

theorem expand_nodup (f : A → List B) (L : List A) (hL : L.Nodup)
    (hN : ∀ a, (f a).Nodup)
    (hD : ∀ a b, a≠b → List.Disjoint (f a) (f b)) :
    (expand f L).Nodup := by
  apply List.nodup_flatMap.mpr
  exact ⟨fun a _ => block_nodup f a (hN a),
    hL.imp fun h => block_disjoint f h (hD _ _ h)⟩

theorem expand_mem_old (f : A → List B) (L : List A) (a : A) :
    Sum.inl a ∈ expand f L ↔ a∈L := by
  simp [expand,block,List.mem_flatMap]

theorem expand_mem_new (f : A → List B) (L : List A) (b : B) :
    Sum.inr b ∈ expand f L ↔ ∃ a∈L,b∈f a := by
  simp [expand,block,List.mem_flatMap]

/-- The replacement blocks form a spanning list when each new vertex
belongs to some block and the original cycle spans the old vertices. -/
theorem expand_spanning (f : A → List B) (L : List A)
    (hL : ∀ a, a∈L) (hB : ∀ b, ∃ a,b∈f a) :
    ∀ x : A ⊕ B, x∈expand f L := by
  intro x
  cases x with
  | inl a => exact (expand_mem_old f L a).mpr (hL a)
  | inr b =>
    obtain ⟨a,ha⟩ := hB b
    exact (expand_mem_new f L b).mpr ⟨a,hL a,ha⟩

theorem chain_splice {X : Type*} {R : X → X → Prop} (xs ys : List X) (a : X)
    (hx : (xs++[a]).IsChain R) (hy : (a::ys).IsChain R) :
    (xs++a::ys).IsChain R := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    cases xs with
    | nil =>
      exact List.IsChain.cons_of_ne_nil (by simp) hy hx.rel
    | cons y ys' =>
      apply List.IsChain.cons_of_ne_nil (by simp)
      · exact ih hx.tail
      · exact hx.rel

/-- A precise abstract directed cycle substitution lemma. No graph
connectivity, vertex-count or implicit traversal claim is assumed. -/
theorem expand_chain (f : A → List B) (σ : A → A)
    (R : A⊕B → A⊕B → Prop)
    (hp : ∀ a, (block f a ++ [Sum.inl (σ a)]).IsChain R)
    (L : List A) (b : A) (hL : (L++[b]).IsChain (fun a c => σ a=c)) :
    (expand f L ++ [Sum.inl b]).IsChain R := by
  induction L generalizing b with
  | nil => simp [expand]
  | cons a L ih =>
    cases L with
    | nil =>
      have he : σ a=b := hL.rel
      simpa [expand,he] using hp a
    | cons c L =>
      have he : σ a=c := hL.rel
      have htail : (expand f (c::L) ++ [Sum.inl b]).IsChain R := ih b hL.tail
      have hpath : (block f a ++ [Sum.inl c]).IsChain R := by simpa [he] using hp a
      change ((block f a ++ (block f c ++ expand f L)) ++ [Sum.inl b]).IsChain R
      rw [List.append_assoc]
      change (block f a ++ Sum.inl c :: (((f c).map Sum.inr ++ expand f L) ++ [Sum.inl b])).IsChain R
      apply chain_splice _ _ _ hpath
      simpa [expand,block,List.append_assoc] using htail

#print axioms block_nodup
#print axioms block_disjoint
#print axioms expand_nodup
#print axioms expand_mem_old
#print axioms expand_mem_new
#print axioms expand_spanning
#print axioms chain_splice
#print axioms expand_chain
end CompositeCycleExpansion
