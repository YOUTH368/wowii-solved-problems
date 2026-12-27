/- SPDX-License-Identifier: MIT -/
import CompositeFullRowExpansion
import CompositeCyclicList

namespace CompositeFullRowList
open CompositeCycleExpansion CompositeFixedIntervals CompositeFixedSnakeEdges CompositeFullRowExpansion

def goes {m : ℕ} (t : ZMod m) (σ : ZMod m→ZMod m) (x j : ZMod m) : Prop :=
  (x=j ∧ σ x=j+t) ∨ (σ x=j ∧ x=j+t)

theorem interior_mem_iff (b : Bool) (m R : ℕ) (t : ZMod m)
    (σ : ZMod m→ZMod m) (x : ZMod m) (p : ℕ×ℕ) (ht : t≠-t) :
    p∈CompositeFullRowExpansion.interior b m R t σ x ↔
      ∃ j, goes t σ x j ∧ p∈snake R (cols b m j.val) := by
  constructor
  · intro h
    unfold CompositeFullRowExpansion.interior at h
    split at h
    · rename_i he
      exact ⟨x,Or.inl ⟨rfl,he⟩,h⟩
    · split at h
      · rename_i hno he
        exact ⟨σ x,Or.inr ⟨rfl,he⟩,List.mem_reverse.mp h⟩
      · simp at h
  · rintro ⟨j,hj,hp⟩
    unfold goes at hj
    rcases hj with ⟨hx,hy⟩|⟨hy,hx⟩
    · have he : σ x=x+t := hy.trans (by rw [hx])
      rw [CompositeFullRowExpansion.interior,if_pos he,hx]
      exact hp
    · have he : x=σ x+t := hx.trans (by rw [hy])
      have hno : σ x≠x+t := by intro h; apply ht; linear_combination -h-he
      rw [CompositeFullRowExpansion.interior,if_neg hno,if_pos he,hy]
      exact List.mem_reverse.mpr hp

theorem interior_disjoint (b : Bool) (m R : ℕ) [NeZero m] (t : ZMod m)
    (σ : ZMod m→ZMod m) (hm : 3 ≤ m) (ht : t≠-t)
    (hNoTwo : ∀ x,σ (σ x)≠x) (x y : ZMod m) (hxy : x≠y) :
    List.Disjoint (CompositeFullRowExpansion.interior b m R t σ x) (CompositeFullRowExpansion.interior b m R t σ y) := by
  intro p hp hq
  obtain ⟨j,hj,hp'⟩ := (interior_mem_iff b m R t σ x p ht).mp hp
  obtain ⟨l,hl,hq'⟩ := (interior_mem_iff b m R t σ y p ht).mp hq
  have hjl : j=l := by
    by_contra! hne
    have hv : j.val≠l.val := fun he => hne (ZMod.val_injective m he)
    exact snakes_disjoint b m R j.val l.val hm hv hp' hq'
  subst l
  rcases hj with ⟨hx,hσx⟩|⟨hσx,hx⟩ <;> rcases hl with ⟨hy,hσy⟩|⟨hσy,hy⟩
  · exact hxy (hx.trans hy.symm)
  · apply hNoTwo x
    have he : σ x=y := hσx.trans hy.symm
    rw [he,hσy,←hx]
  · apply hNoTwo y
    have he : σ y=x := hσy.trans hx.symm
    rw [he,hσx,←hy]
  · exact hxy (hx.trans hy.symm)

theorem interior_covers (b : Bool) (m R : ℕ) [NeZero m] (t : ZMod m)
    (σ : ZMod m→ZMod m) (hm : 3 ≤ m) (ht : t≠-t)
    (hCover : ∀ j : ZMod m, J b m j.val → ∃ x, goes t σ x j)
    (p : ℕ×ℕ) (hp : p.1 < R ∧ p.2 < m) :
    ∃ x,p∈CompositeFullRowExpansion.interior b m R t σ x := by
  obtain ⟨j,hj,hp'⟩ := snakes_cover b m R p.1 p.2 hm hp.1 hp.2
  have hjv : ((j:ZMod m)).val=j := ZMod.val_natCast_of_lt hj.1
  obtain ⟨x,hx⟩ := hCover (j:ZMod m) (by rw [hjv]; exact hj)
  exact ⟨x,(interior_mem_iff b m R t σ x p ht).mpr ⟨j,hx,by rw [hjv]; exact hp'⟩⟩

theorem expand_head? (f : A→List B) (L : List A) (a : A) (h : L.head?=some a) :
    (expand f L).head?=some (Sum.inl a) := by
  cases L with
  | nil => simp at h
  | cons x L =>
    simp only [List.head?_cons,Option.some.injEq] at h
    subst x
    simp [expand,block]

/-- Complete cycle expansion on the bounded domain, provided the
base cycle traverses every required horizontal origin and has no two-cycle.
The result is a duplicate-free list of precisely the valid coordinates,
with all actual consecutive and closing edges in the designated class. -/
theorem full_row_list (b : Bool) (m R : ℕ) [NeZero m] (t : ZMod m)
    (σ : ZMod m→ZMod m) (m0 : 3 ≤ m) (hR : R%2=0) (hR0 : 0<R)
    (ht1 : t≠1) (htn1 : t≠-1) (ht : t≠-t)
    (hNoTwo : ∀ x,σ (σ x)≠x)
    (hCover : ∀ j : ZMod m, J b m j.val → ∃ x, goes t σ x j)
    (hc : ∀ x, BaseClass b m t x (σ x))
    (L : List (ZMod m)) (a : ZMod m)
    (hN : L.Nodup) (hS : ∀ x,x∈L) (hhead : L.head?=some a)
    (hChain : (L++[a]).IsChain (fun x y => σ x=y)) :
    ∃ W : List (V m), W.Nodup ∧ (∀ x,x∈W ↔ Good m R x) ∧
      W.head?=some (Sum.inl a) ∧ (W++[Sum.inl a]).IsChain (fullClass b m R t) := by
  let f := CompositeFullRowExpansion.interior b m R t σ
  refine ⟨expand f L,expand_nodup f L hN (interior_nodup b m R t σ)
    (interior_disjoint b m R t σ m0 ht hNoTwo),?_,expand_head? f L a hhead,?_⟩
  · intro x
    cases x with
    | inl x => simp [Good,expand_mem_old,hS]
    | inr p =>
      rw [expand_mem_new]
      constructor
      · rintro ⟨x,_,hx⟩
        exact interior_bounded b m R t σ m0 x p hx
      · intro hp
        obtain ⟨x,hx⟩ := interior_covers b m R t σ m0 ht hCover p hp
        exact ⟨x,hS x,hx⟩
  · exact expand_chain f σ (fullClass b m R t)
      (fun x => interior_chain b m R t σ x m0 hR hR0 ht1 htn1 ht (hc x)) L a hChain

#print axioms interior_mem_iff
#print axioms interior_disjoint
#print axioms interior_covers
#print axioms full_row_list
end CompositeFullRowList
