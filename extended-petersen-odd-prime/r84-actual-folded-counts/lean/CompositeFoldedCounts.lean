import Mathlib

namespace CompositeFoldedCounts
open Function

/-- An actual periodic counting lemma, valid for any decidable periodic predicate. -/
theorem count_periods (p : ℕ → Prop) [DecidablePred p]
    (d : ℕ) (hp : Periodic p d) (q r : ℕ) :
    Nat.count p (d*q+r) = q*Nat.count p d + Nat.count p r := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hlen : d*(q+1)+r = d+(d*q+r) := by ring
    rw [hlen, Nat.count_add]
    have he : (fun n => p (d+n)) = p := by
      funext n
      rw [Nat.add_comm, hp n]
    have hc : Nat.count (fun n => p (d+n)) (d*q+r) = Nat.count p (d*q+r) := by
      simp only [Nat.count_eq_card_filter_range, he]
    rw [hc, ih]
    ring

/-- Number of distinct exceptional prime divisors of a residue. -/
def weight (a : ℕ) : ℕ :=
  (if a % 5 = 0 then 1 else 0) + (if a % 7 = 0 then 1 else 0) +
  (if a % 11 = 0 then 1 else 0) + (if a % 13 = 0 then 1 else 0)

def nonunit (a : ℕ) : Prop := weight a > 0
def multi (a : ℕ) : Prop := weight a ≥ 2
def poolA (a : ℕ) : Prop := a % 5 = 0 ∧ a % 7 = 0 ∧ a % 11 ≠ 0 ∧ a % 13 ≠ 0
def poolB (a : ℕ) : Prop := a % 5 ≠ 0 ∧ a % 7 ≠ 0 ∧ a % 11 = 0 ∧ a % 13 = 0

instance : DecidablePred nonunit := fun _ => inferInstanceAs (Decidable (_ > 0))
instance : DecidablePred multi := fun _ => inferInstanceAs (Decidable (_ ≥ 2))
instance : DecidablePred poolA := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
instance : DecidablePred poolB := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem weight_periodic : Periodic weight 5005 := by
  intro a
  simp only [weight, Nat.add_mod a 5005]
  norm_num
theorem nonunit_periodic : Periodic nonunit 5005 := by
  intro a
  simp only [nonunit, weight_periodic a]
theorem multi_periodic : Periodic multi 5005 := by
  intro a
  simp only [multi, weight_periodic a]
theorem poolA_periodic : Periodic poolA 5005 := by
  intro a
  simp only [poolA, Nat.add_mod a 5005]
  norm_num
theorem poolB_periodic : Periodic poolB 5005 := by
  intro a
  simp only [poolB, Nat.add_mod a 5005]
  norm_num

/-- Count elements of the genuine folded residue range {1,...,(n-1)/2}. -/
def foldedCount (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :=
  Nat.count (fun a => p (a+1)) ((n-1)/2)

theorem folded_period_formula (p : ℕ → Prop) [DecidablePred p]
    (hp : Periodic p 5005) (q : ℕ) :
    foldedCount p (5005*(2*q+1)) =
      q*Nat.count (fun a => p (a+1)) 5005 + Nat.count (fun a => p (a+1)) 2502 := by
  unfold foldedCount
  have hlen : (5005*(2*q+1)-1)/2 = 5005*q+2502 := by omega
  rw [hlen]
  apply count_periods
  intro a
  have he : a+5005+1 = a+1+5005 := by omega
  change p (a+5005+1) = p (a+1)
  rw [he, hp (a+1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem nonunit_full : Nat.count (fun a => nonunit (a+1)) 5005 = 2125 := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem nonunit_half : Nat.count (fun a => nonunit (a+1)) 2502 = 1062 := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem multi_full : Nat.count (fun a => multi (a+1)) 5005 = 397 := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem multi_half : Nat.count (fun a => multi (a+1)) 2502 = 198 := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem poolA_full : Nat.count (fun a => poolA (a+1)) 5005 = 120 := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem poolA_half : Nat.count (fun a => poolA (a+1)) 2502 = 60 := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem poolB_full : Nat.count (fun a => poolB (a+1)) 5005 = 24 := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem poolB_half : Nat.count (fun a => poolB (a+1)) 2502 = 12 := by decide

/-- Exact counts in the folded interval, not assumed count formulas. -/
theorem exceptional_counts (q : ℕ) :
    2*foldedCount nonunit (5005*(2*q+1)) = 2125*(2*q+1)-1 ∧
    2*foldedCount multi (5005*(2*q+1)) = 397*(2*q+1)-1 ∧
    foldedCount poolA (5005*(2*q+1)) = 60*(2*q+1) ∧
    foldedCount poolB (5005*(2*q+1)) = 12*(2*q+1) := by
  rw [folded_period_formula nonunit nonunit_periodic q, nonunit_full, nonunit_half,
      folded_period_formula multi multi_periodic q, multi_full, multi_half,
      folded_period_formula poolA poolA_periodic q, poolA_full, poolA_half,
      folded_period_formula poolB poolB_periodic q, poolB_full, poolB_half]
  omega

#print axioms count_periods
#print axioms weight_periodic
#print axioms nonunit_periodic
#print axioms multi_periodic
#print axioms poolA_periodic
#print axioms poolB_periodic
#print axioms folded_period_formula
#print axioms nonunit_full
#print axioms nonunit_half
#print axioms multi_full
#print axioms multi_half
#print axioms poolA_full
#print axioms poolA_half
#print axioms poolB_full
#print axioms poolB_half
#print axioms exceptional_counts

end CompositeFoldedCounts
