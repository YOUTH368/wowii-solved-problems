/- SPDX-License-Identifier: MIT -/
import CompositeCircularIntervals
import CompositeFixedSnakeEdges

namespace CompositeCircularSnake
open Finset CompositeCircularIntervals
open CompositeFixedIntervals
open CompositeFixedSnakeEdges (rowPath_head rowPath_last snake_succ snake_last snake_head)

def stepClass (m : ℕ) (F : Finset ℕ) (x y : ℕ×ℕ) : Prop :=
  (x.1=y.1 ∧ (colStep m F x.2 y.2 ∨ colStep m F y.2 x.2)) ∨
  (x.1+1=y.1 ∧ x.2=y.2 ∧
     if x.1%2=0 then (x.2+1)%m∈F else x.2∈F)

theorem rowPath_chain (m r : ℕ) (F : Finset ℕ) (l : List ℕ)
    (hl : l.IsChain (colStep m F)) : (rowPath l r).IsChain (stepClass m F) := by
  unfold rowPath
  split
  · rw [List.isChain_map]
    exact hl.imp (fun {_ _} h => Or.inl ⟨rfl,Or.inl h⟩)
  · rw [List.isChain_map,List.isChain_reverse]
    exact hl.imp (fun {_ _} h => Or.inl ⟨rfl,Or.inr h⟩)

theorem snake_chain (m R : ℕ) (F : Finset ℕ) (l : List ℕ) (a t : ℕ)
    (ha : l.head?=some a) (ht : l.getLast?=some t)
    (hJ : a∈F) (hT : (t+1)%m∈F)
    (hl : l.IsChain (colStep m F)) : (snake R l).IsChain (stepClass m F) := by
  induction R with
  | zero => simp [snake]
  | succ R ih =>
    rw [snake_succ]
    apply List.IsChain.append ih (rowPath_chain m R F l hl)
    intro x hx y hy
    cases R with
    | zero => simp [snake] at hx
    | succ R =>
      rw [snake_last R l a t ha ht] at hx
      rw [rowPath_head l (R+1) a t ha ht] at hy
      simp only [Option.mem_def,Option.some.injEq] at hx hy
      subst x
      subst y
      right
      refine ⟨rfl,?_,?_⟩
      · by_cases he : R%2=0
        · simp [he,show (R+1)%2≠0 by omega]
        · simp [he,show (R+1)%2=0 by omega]
      · by_cases he : R%2=0
        · simpa [he] using hT
        · simpa [he] using hJ

theorem circular_snake_chain (m R : ℕ) (F : Finset ℕ) (hF : F⊆range m)
    (hm : 0 < m) (j : ℕ) (hj : j∈F) :
    (snake R (columns m F j)).IsChain (stepClass m F) := by
  obtain ⟨t,ht,hT⟩ := columns_last m F hF hm j hj
  exact snake_chain m R F _ j t (columns_head m F hF hm j hj) ht hj hT
    (columns_chain m F hF hm j)

theorem circular_snake_endpoints (m R : ℕ) (F : Finset ℕ) (hF : F⊆range m)
    (hm : 0 < m) (hR : R%2=1) (j : ℕ) (hj : j∈F) :
    (snake (R+1) (columns m F j)).head?=some (0,j) ∧
    (snake (R+1) (columns m F j)).getLast?=some (R,j) := by
  obtain ⟨t,ht,_⟩ := columns_last m F hF hm j hj
  exact ⟨snake_head R _ j t (columns_head m F hF hm j hj) ht,
    by rw [snake_last R _ j t (columns_head m F hF hm j hj) ht,if_neg (by omega)]⟩

#print axioms rowPath_chain
#print axioms snake_chain
#print axioms circular_snake_chain
#print axioms circular_snake_endpoints
end CompositeCircularSnake
