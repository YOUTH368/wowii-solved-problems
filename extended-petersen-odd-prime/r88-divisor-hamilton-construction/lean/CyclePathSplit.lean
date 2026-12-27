/- SPDX-License-Identifier: MIT -/
import HolePairing
set_option warningAsError true
namespace EPGHole
variable {V : Type*} [DecidableEq V]

def pairedEdges : List V → List (Edge V)
  | a::b::xs => (a,b)::pairedEdges xs
  | [] => []
  | [_] => []

def pathEdges : List V → List (Edge V)
  | a::b::xs => (a,b)::pathEdges (b::xs)
  | _ => []

theorem deg_cons_edge (a b v : V) (xs : List (Edge V)) :
    deg ((a,b)::xs) v = (if a=v ∨ b=v then 1 else 0) + deg xs v := by
  by_cases h : a=v ∨ b=v <;> simp [deg,h, Nat.add_comm]

theorem paired_even_degree (xs : List V) (v : V)
    (hn : xs.Nodup) (he : xs.length % 2 = 0) :
    deg (pairedEdges xs) v = xs.count v := by
  induction xs using pairedEdges.induct with
  | case1 a b xs ih =>
    simp only [List.nodup_cons, List.mem_cons] at hn
    have hne := fun h : a=b => hn.1 (Or.inl h)
    have he' : xs.length % 2 = 0 := by simp at he; omega
    rw [pairedEdges, deg_cons_edge, ih hn.2.2 he']
    by_cases ha : a=v <;> by_cases hb : b=v <;> simp_all [List.count_eq_zero, Nat.add_comm, Nat.add_left_comm]
  | case2 => simp [pairedEdges,deg]
  | case3 a => simp at he

omit [DecidableEq V] in
theorem paired_append_single (xs : List V) (v : V)
    (he : xs.length % 2 = 0) :
    pairedEdges (xs ++ [v]) = pairedEdges xs := by
  induction xs using pairedEdges.induct with
  | case1 a b xs ih =>
    have he' : xs.length % 2 = 0 := by simp at he; omega
    simp [pairedEdges,ih he']
  | case2 => rfl
  | case3 a => simp at he

omit [DecidableEq V] in
theorem path_split (xs : List V):
    (pathEdges xs).Perm (pairedEdges xs ++ pairedEdges xs.tail) := by
  induction xs using pairedEdges.induct with
  | case1 a b xs ih =>
    cases xs with
    | nil => simp [pathEdges,pairedEdges]
    | cons c ys =>
      simp only [pathEdges,pairedEdges,List.tail_cons,List.cons_append]
      apply List.Perm.cons
      exact (List.Perm.cons _ ih).trans (List.perm_middle.symm)
  | case2 => simp [pathEdges,pairedEdges]
  | case3 a => simp [pathEdges,pairedEdges]

/-- An even tail of a spanning odd path misses precisely the first vertex. -/
theorem tail_near (a : V) (xs : List V)
    (hn : (a::xs).Nodup) (he : xs.length % 2 = 0)
    (hc : ∀ v : V, (a::xs).count v = 1) :
    Near (pairedEdges xs) a := by
  intro v
  rw [paired_even_degree xs v (List.nodup_cons.mp hn).2 he]
  have hv := hc v
  by_cases h : v=a
  · subst v
    simp at hv
    simp [hv]
  · have h' : a ≠ v := Ne.symm h
    simp [h,h'] at hv ⊢
    exact hv

/-- An odd spanning path's first alternating matching misses its last vertex. -/
theorem first_near (xs : List V) (hn : xs.Nodup)
    (ho : xs.length % 2 = 1) (hc : ∀ v : V, xs.count v = 1)
    (hne : xs ≠ []) : Near (pairedEdges xs) (xs.getLast hne) := by
  intro v
  have hd := List.dropLast_append_getLast hne
  have he : xs.dropLast.length % 2 = 0 := by rw [List.length_dropLast]; omega
  have hn' : xs.dropLast.Nodup := by
    have hh : (xs.dropLast ++ [xs.getLast hne]).Nodup := by rw [hd]; exact hn
    exact hh.of_append_left
  have hp : pairedEdges xs = pairedEdges xs.dropLast :=
    (congrArg pairedEdges hd).symm.trans (paired_append_single _ _ he)
  rw [hp, paired_even_degree _ _ hn' he]
  have hcount := hc v
  have hdcount := congrArg (List.count v) hd
  rw [List.count_append] at hdcount
  rw [hcount] at hdcount
  by_cases h : v=xs.getLast hne
  · rw [if_pos h]
    rw [h] at hdcount ⊢
    simp at hdcount
    omega
  · have h' : xs.getLast hne ≠ v := Ne.symm h
    rw [if_neg h]
    simp [h'] at hdcount
    exact hdcount

/-- Complete split of an odd spanning path into two near-perfect matchings
with holes at the two endpoints and exact list coverage. -/
theorem odd_path_near_split (a : V) (xs : List V)
    (hn : (a::xs).Nodup) (he : xs.length % 2 = 0)
    (hc : ∀ v : V, (a::xs).count v = 1) :
    Near (pairedEdges (a::xs)) ((a::xs).getLast (List.cons_ne_nil _ _)) ∧
    Near (pairedEdges xs) a ∧
    (pathEdges (a::xs)).Perm (pairedEdges (a::xs) ++ pairedEdges xs) := by
  refine ⟨first_near _ hn (by simp; omega) hc _, tail_near a xs hn he hc, ?_⟩
  exact path_split (a::xs)

#print axioms paired_even_degree
#print axioms paired_append_single
#print axioms path_split
#print axioms tail_near
#print axioms first_near
#print axioms odd_path_near_split
end EPGHole
