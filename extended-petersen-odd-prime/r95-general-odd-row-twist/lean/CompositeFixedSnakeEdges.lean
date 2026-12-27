/- SPDX-License-Identifier: MIT -/
import CompositeFixedIntervals

namespace CompositeFixedSnakeEdges
open CompositeFixedIntervals

def step (m : ℕ) (t : ℕ) : ℕ := (t+1)%m

/-- Every within-interval forward edge lands outside the same origin class. -/
def colStep (b : Bool) (m : ℕ) (u v : ℕ) : Prop := v=step m u ∧ ¬J b m v

theorem cols_chain (b : Bool) (m j : ℕ) (hm : 3 ≤ m) :
    (cols b m j).IsChain (colStep b m) := by
  cases b
  · unfold cols
    simp only [Bool.false_eq_true,if_false]
    split
    · simp
    · split
      · rw [List.isChain_map,List.isChain_range]
        intro i hi
        unfold colStep step J
        simp only [Bool.false_eq_true,if_false]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · simp
  · unfold cols
    simp only [if_true]
    split
    · simp
    · split
      · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true,colStep,step,J,if_true]
        rw [show j+1=m by omega,Nat.mod_self,Nat.mod_eq_of_lt (show 1 < m by omega)]
        omega
      · simp

theorem cols_head (b : Bool) (m j : ℕ) (hm : 3 ≤ m) (hj : J b m j) :
    (cols b m j).head?=some j := by
  cases b
  · unfold J at hj
    simp only [Bool.false_eq_true,if_false] at hj
    unfold cols
    simp only [Bool.false_eq_true,if_false]
    by_cases h0 : j=0
    · simp [h0]
    · have h1 : j=1 := by omega
      rw [if_neg h0,if_pos h1]
      have he : m-1=(m-2)+1 := by omega
      rw [he,List.range_succ_eq_map]
      simp [h1]
  · unfold J at hj
    simp only [if_true] at hj
    unfold cols
    simp only [if_true]
    split
    · simp
    · rw [if_pos (by omega)]
      simp

theorem cols_last_exists (b : Bool) (m j : ℕ) (hm : 3 ≤ m) (hj : J b m j) :
    ∃ t, (cols b m j).getLast?=some t ∧ J b m (step m t) := by
  cases b
  · unfold J at hj
    simp only [Bool.false_eq_true,if_false] at hj
    unfold cols
    simp only [Bool.false_eq_true,if_false]
    by_cases h0 : j=0
    · rw [if_pos h0]
      refine ⟨0,rfl,?_⟩
      simp [J,step,Nat.mod_eq_of_lt (show 1 < m by omega)]
      omega
    · have h1 : j=1 := by omega
      rw [if_neg h0,if_pos h1]
      refine ⟨m-1,?_,?_⟩
      · rw [List.getLast?_map]
        have he : m-1=(m-2)+1 := by omega
        rw [he,List.range_succ,List.getLast?_append]
        simp
      · unfold J step
        simp only [Bool.false_eq_true,if_false]
        rw [show m-1+1=m by omega,Nat.mod_self]
        omega
  · unfold J at hj
    simp only [if_true] at hj
    unfold cols
    simp only [if_true]
    split
    · refine ⟨j,rfl,?_⟩
      unfold J step
      simp only [if_true]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [if_pos (by omega)]
      refine ⟨1,rfl,?_⟩
      unfold J step
      simp only [if_true]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega

/-- Within a snake row, the advancing column stays outside the origin class.
Between adjacent rows, the shared column is the far end on even rows
and the interval start on odd rows. -/
def stepClass (b : Bool) (m : ℕ) (x y : ℕ×ℕ) : Prop :=
  (x.1=y.1 ∧ (colStep b m x.2 y.2 ∨ colStep b m y.2 x.2)) ∨
  (x.1+1=y.1 ∧ x.2=y.2 ∧
     if x.1%2=0 then J b m (step m x.2) else J b m x.2)

theorem rowPath_chain (b : Bool) (m r : ℕ) (l : List ℕ)
    (hl : l.IsChain (colStep b m)) : (rowPath l r).IsChain (stepClass b m) := by
  unfold rowPath
  split
  · rw [List.isChain_map]
    exact hl.imp (fun {_ _} h => Or.inl ⟨rfl,Or.inl h⟩)
  · rw [List.isChain_map,List.isChain_reverse]
    exact hl.imp (fun {_ _} h => Or.inl ⟨rfl,Or.inr h⟩)

theorem rowPath_head (l : List ℕ) (r a t : ℕ)
    (ha : l.head?=some a) (ht : l.getLast?=some t) :
    (rowPath l r).head?=some (r,if r%2=0 then a else t) := by
  unfold rowPath
  split <;> simp_all

theorem rowPath_last (l : List ℕ) (r a t : ℕ)
    (ha : l.head?=some a) (ht : l.getLast?=some t) :
    (rowPath l r).getLast?=some (r,if r%2=0 then t else a) := by
  unfold rowPath
  split <;> simp_all

theorem snake_succ (R : ℕ) (l : List ℕ) :
    snake (R+1) l=snake R l ++ rowPath l R := by
  simp [snake,List.range_succ]

theorem snake_last (R : ℕ) (l : List ℕ) (a t : ℕ)
    (ha : l.head?=some a) (ht : l.getLast?=some t) :
    (snake (R+1) l).getLast?=some (R,if R%2=0 then t else a) := by
  rw [snake_succ,List.getLast?_append,rowPath_last l R a t ha ht]
  rfl

theorem snake_head (R : ℕ) (l : List ℕ) (a t : ℕ)
    (ha : l.head?=some a) (_ht : l.getLast?=some t) :
    (snake (R+1) l).head?=some (0,a) := by
  induction R with
  | zero => simp [snake,rowPath,ha]
  | succ R ih => rw [snake_succ,List.head?_append,ih]; rfl

theorem snake_chain (b : Bool) (m R : ℕ) (l : List ℕ) (a t : ℕ)
    (ha : l.head?=some a) (ht : l.getLast?=some t)
    (hJ : J b m a) (hT : J b m (step m t))
    (hl : l.IsChain (colStep b m)) :
    (snake R l).IsChain (stepClass b m) := by
  induction R with
  | zero => simp [snake]
  | succ R ih =>
    rw [snake_succ]
    apply List.IsChain.append ih (rowPath_chain b m R l hl)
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

theorem fixed_snake_chain (b : Bool) (m R j : ℕ) (hm : 3 ≤ m) (hj : J b m j) :
    (snake R (cols b m j)).IsChain (stepClass b m) := by
  obtain ⟨t,ht,hT⟩ := cols_last_exists b m j hm hj
  exact snake_chain b m R _ j t (cols_head b m j hm hj) ht hj hT (cols_chain b m j hm)

theorem fixed_snake_endpoints (b : Bool) (m R j : ℕ) (hm : 3 ≤ m)
    (hR : R%2=1) (hj : J b m j) :
    (snake (R+1) (cols b m j)).head?=some (0,j) ∧
    (snake (R+1) (cols b m j)).getLast?=some (R,j) := by
  obtain ⟨t,ht,_⟩ := cols_last_exists b m j hm hj
  exact ⟨snake_head R _ j t (cols_head b m j hm hj) ht,
    by rw [snake_last R _ j t (cols_head b m j hm hj) ht,if_neg (by omega)]⟩

#print axioms cols_chain
#print axioms cols_head
#print axioms cols_last_exists
#print axioms rowPath_chain
#print axioms snake_chain
#print axioms fixed_snake_chain
#print axioms fixed_snake_endpoints
end CompositeFixedSnakeEdges
