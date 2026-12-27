/- SPDX-License-Identifier: MIT -/
import CompositeFixedSnakeEdges
import CompositeTwistBase

namespace CompositeFullRowExpansion
open CompositeFixedIntervals CompositeFixedSnakeEdges CompositeCycleExpansion
open CompositeTwistBase EPGOrbit

abbrev V (m : ℕ) := ZMod m ⊕ (ℕ×ℕ)
def Good (m R : ℕ) : V m → Prop
  | .inl _ => True
  | .inr (r,j) => r < R ∧ j < m

def forward (b : Bool) (m R : ℕ) (t : ZMod m) : V m → V m → Prop
  | .inl x, .inl y => y=x+1 ∧ if b then x=0∨x=t else x≠0∧x≠t
  | .inl x, .inr (r,j) => r=0 ∧ x=(j:ZMod m) ∧ J b m j
  | .inr (r,j), .inl x => r+1=R ∧ x=(j:ZMod m)+t ∧ J b m j
  | .inr x, .inr y => stepClass b m x y

def fullClass (b : Bool) (m R : ℕ) (t : ZMod m) (x y : V m) : Prop :=
  forward b m R t x y ∨ forward b m R t y x

theorem fullClass_symm {b : Bool} {m R : ℕ} {t : ZMod m} {x y : V m}
    (h : fullClass b m R t x y) : fullClass b m R t y x := h.symm

/-- The base edge type, with its oriented horizontal origin explicitly
selected, so the expansion is independent of traversal direction. -/
def BaseClass (b : Bool) (m : ℕ) (t : ZMod m) (x y : ZMod m) : Prop :=
  fullClass b m 0 t (.inl x) (.inl y) ∨
  ∃ j : ZMod m, J b m j.val ∧ ((x=j ∧ y=j+t) ∨ (y=j ∧ x=j+t))

def interior (b : Bool) (m R : ℕ) (t : ZMod m) (σ : ZMod m→ZMod m)
    (x : ZMod m) : List (ℕ×ℕ) :=
  if σ x=x+t then snake R (cols b m x.val)
  else if x=σ x+t then (snake R (cols b m (σ x).val)).reverse
  else []

theorem path_forward (b : Bool) (m R j : ℕ) [NeZero m] (t : ZMod m)
    (hm : 3 ≤ m) (hR : R%2=0) (hR0 : 0<R) (hj : J b m j) :
    ((Sum.inl (j:ZMod m) :: (snake R (cols b m j)).map Sum.inr) ++
      [Sum.inl ((j:ZMod m)+t)]).IsChain (fullClass b m R t) := by
  have hR' : (R-1)+1=R := by omega
  obtain ⟨hhead,hlast⟩ := fixed_snake_endpoints b m (R-1) j hm (by omega) hj
  rw [hR'] at hhead hlast
  have hmid := fixed_snake_chain b m R j hm hj
  have hmap : ((snake R (cols b m j)).map (Sum.inr : ℕ×ℕ→V m)).IsChain (fullClass b m R t) := by
    rw [List.isChain_map]
    exact hmid.imp (fun {_ _} h => Or.inl h)
  rw [List.cons_append,List.isChain_cons]
  constructor
  · intro y hy
    rw [List.head?_append,List.head?_map,hhead] at hy
    change some (Sum.inr (0,j) : V m)=some y at hy
    cases hy
    exact Or.inl ⟨rfl,rfl,hj⟩
  · apply List.IsChain.append hmap (by simp)
    intro x hx y hy
    rw [List.getLast?_map,hlast] at hx
    simp only [Option.map_some,Option.mem_def,Option.some.injEq,List.head?_singleton] at hx hy
    subst x; subst y
    exact Or.inl ⟨hR',rfl,hj⟩

theorem path_backward (b : Bool) (m R j : ℕ) [NeZero m] (t : ZMod m)
    (hm : 3 ≤ m) (hR : R%2=0) (hR0 : 0<R) (hj : J b m j) :
    ((Sum.inl ((j:ZMod m)+t) :: (snake R (cols b m j)).reverse.map Sum.inr) ++
      [Sum.inl (j:ZMod m)]).IsChain (fullClass b m R t) := by
  have h := path_forward b m R j t hm hR hR0 hj
  have hrev := List.isChain_reverse.mpr
    (h.imp (fun {_ _} he => fullClass_symm he) :
      ((Sum.inl (j:ZMod m) :: (snake R (cols b m j)).map Sum.inr) ++
        [Sum.inl ((j:ZMod m)+t)]).IsChain (fun x y => fullClass b m R t y x))
  simpa [List.reverse_append,List.reverse_cons,List.map_reverse] using hrev

theorem interior_bounded (b : Bool) (m R : ℕ) [NeZero m] (t : ZMod m)
    (σ : ZMod m→ZMod m) (hm : 3 ≤ m) (x : ZMod m) :
    ∀ p∈interior b m R t σ x, p.1 < R ∧ p.2 < m := by
  rintro ⟨r,j⟩ hp
  unfold interior at hp
  split at hp
  · have h := (snake_mem R _ r j).mp hp
    exact ⟨h.1,(cols_origin_mem b m _ _ hm h.2).2⟩
  · split at hp
    · rw [List.mem_reverse] at hp
      have h := (snake_mem R _ r j).mp hp
      exact ⟨h.1,(cols_origin_mem b m _ _ hm h.2).2⟩
    · simp at hp

theorem interior_nodup (b : Bool) (m R : ℕ) (t : ZMod m)
    (σ : ZMod m→ZMod m) (x : ZMod m) : (interior b m R t σ x).Nodup := by
  unfold interior
  split
  · exact snake_nodup R _ (cols_nodup b m _)
  · split
    · exact List.nodup_reverse.mpr (snake_nodup R _ (cols_nodup b m _))
    · simp

/-- No premise about which actual graph is Hamiltonian is used here:
only the base directed edge class and the distinct directions. -/
theorem interior_chain (b : Bool) (m R : ℕ) [NeZero m] (t : ZMod m)
    (σ : ZMod m→ZMod m) (x : ZMod m) (hm : 3 ≤ m)
    (hR : R%2=0) (hR0 : 0<R)
    (ht1 : t≠1) (htn1 : t≠-1) (htself : t≠-t)
    (hc : BaseClass b m t x (σ x)) :
    (block (interior b m R t σ) x ++ [Sum.inl (σ x)]).IsChain (fullClass b m R t) := by
  rcases hc with hc|⟨j,hj,hdir⟩
  · have hneq : σ x≠x+t := by
      intro h
      rcases hc with h'|h'
      · have he : σ x=x+1 := h'.1
        have ht : t=1 := by exact add_left_cancel (h.symm.trans he)
        exact ht1 ht
      · have he : x=σ x+1 := h'.1
        have ht : t=-1 := by rw [h] at he; linear_combination -he
        exact htn1 ht
    have hneq' : x≠σ x+t := by
      intro h
      rcases hc with h'|h'
      · have he : σ x=x+1 := h'.1
        have ht : t=-1 := by rw [he] at h; linear_combination -h
        exact htn1 ht
      · have he : x=σ x+1 := h'.1
        exact ht1 (add_left_cancel (h.symm.trans he))
    simp [block,interior,hneq,hneq']
    exact hc
  · rcases hdir with ⟨hx,hy⟩|⟨hy,hx⟩
    · have he : σ x=x+t := hy.trans (by rw [hx])
      have hh := path_forward b m R x.val t hm hR hR0 (hx.symm ▸ hj)
      rw [block,interior,if_pos he]
      rw [ZMod.natCast_zmod_val,←he] at hh
      exact hh
    · have he : x=σ x+t := hx.trans (by rw [hy])
      have hno : σ x≠x+t := by
        intro h
        apply htself
        linear_combination -h-he
      have hh := path_backward b m R (σ x).val t hm hR hR0 (hy.symm ▸ hj)
      rw [block,interior,if_neg hno,if_pos he]
      rw [ZMod.natCast_zmod_val,←he] at hh
      exact hh

#print axioms fullClass_symm
#print axioms path_forward
#print axioms path_backward
#print axioms interior_bounded
#print axioms interior_nodup
#print axioms interior_chain
end CompositeFullRowExpansion
