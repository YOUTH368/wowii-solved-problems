/- SPDX-License-Identifier: MIT -/
import Mathlib
set_option warningAsError true
namespace EPGHole

variable {V : Type*} [DecidableEq V]

abbrev Edge (V : Type*) := V × V

def deg (xs : List (Edge V)) (v : V) : ℕ :=
  xs.countP (fun e => decide (e.1 = v ∨ e.2 = v))

def liftEdges (b : Bool) (xs : List (Edge V)) :
    List (Edge (Bool × V)) :=
  xs.map (fun e => ((b, e.1), (b, e.2)))

def spokes (xs : List V) : List (Edge (Bool × V)) :=
  xs.map (fun x => ((false,x),(true,x)))

def Perfect (xs : List (Edge V)) : Prop :=
  ∀ v, deg xs v = 1

def Near (xs : List (Edge V)) (hole : V) : Prop :=
  ∀ v, deg xs v = if v = hole then 0 else 1

theorem deg_append (xs ys : List (Edge V)) (v : V) :
    deg (xs ++ ys) v = deg xs v + deg ys v := by
  simp [deg]

theorem deg_lift (xs : List (Edge V)) (b c : Bool) (v : V) :
    deg (liftEdges b xs) (c,v) = if b=c then deg xs v else 0 := by
  unfold deg liftEdges
  rw [List.countP_map]
  by_cases h : b=c
  · subst c
    rw [if_pos rfl]
    apply List.countP_congr
    intro e he
    simp
  · rw [if_neg h]
    apply List.countP_eq_zero.mpr
    intro e he
    simp [h]

theorem deg_spokes (xs : List V) (c : Bool) (v : V) :
    deg (spokes xs) (c,v) = xs.count v := by
  unfold deg spokes
  rw [List.countP_map, List.count_eq_countP]
  apply List.countP_congr
  intro e he
  cases c <;> simp

def joined (xs ys : List (Edge V)) (ss : List V) : List (Edge (Bool × V)) :=
  liftEdges false xs ++ liftEdges true ys ++ spokes ss

theorem joined_deg (xs ys : List (Edge V)) (ss : List V) (c : Bool) (v : V) :
    deg (joined xs ys ss) (c,v) =
      (if c then deg ys v else deg xs v) + ss.count v := by
  cases c <;> simp [joined, deg_append, deg_lift, deg_spokes]

/-- The same unique missing label in the two layers is supplied by its spoke. -/
theorem paired_hole_perfect (xs ys : List (Edge V)) (x : V)
    (hx : Near xs x) (hy : Near ys x) :
    Perfect (joined xs ys [x]) := by
  rintro ⟨c,v⟩
  rw [joined_deg]
  have h0 := hx v
  have h1 := hy v
  have hc : [x].count v = if v=x then 1 else 0 := by
    by_cases h : v=x
    · subst v
      simp
    · rw [if_neg h, List.count_cons_of_ne (Ne.symm h)]
      simp
  rw [hc]
  cases c <;> by_cases hv : v=x <;> simp_all

/-- The selected horizontal matching covers exactly the labels not covered
by the middle set of spokes. This proves the additional perfect factor. -/
theorem key_perfect (xs ys : List (Edge V)) (ss : List V)
    (hx : ∀ v, deg xs v + ss.count v = 1)
    (hy : ∀ v, deg ys v + ss.count v = 1) :
    Perfect (joined xs ys ss) := by
  rintro ⟨c,v⟩
  rw [joined_deg]
  cases c <;> simp [hx, hy]

#print axioms deg_append
#print axioms deg_lift
#print axioms deg_spokes
#print axioms joined_deg
#print axioms paired_hole_perfect
#print axioms key_perfect
end EPGHole
