/- SPDX-License-Identifier: MIT -/
import Mathlib
set_option warningAsError true
namespace ParityBlock

structure Sig where
  odd : Bool
  hasIn : Bool
  hasOut : Bool
  deriving DecidableEq, Repr

def signature (i o : ℕ) : Sig :=
  ⟨decide (i % 2 = 1), decide (0 < i), decide (0 < o)⟩

def merge (a b : Sig) : Sig :=
  ⟨a.odd != b.odd, a.hasIn || b.hasIn, a.hasOut || b.hasOut⟩

def zero : Sig := ⟨false, false, false⟩

def penaltyA (s : Sig) : ℕ := if s.hasIn && !s.odd then 1 else 0

def penaltyB (s : Sig) : ℕ := if s.hasIn && !s.odd && s.hasOut then 1 else 0

theorem merge_signature (i o j p : ℕ) :
    merge (signature i o) (signature j p) = signature (i+j) (o+p) := by
  unfold merge signature
  have hodd : (decide (i % 2 = 1) != decide (j % 2 = 1)) =
      decide ((i+j) % 2 = 1) := by
    by_cases hi : i % 2 = 1 <;> by_cases hj : j % 2 = 1
    · have h : (i+j) % 2 ≠ 1 := by omega
      simp [hi, hj, h]
    · have h : (i+j) % 2 = 1 := by omega
      simp [hi, hj, h]
    · have h : (i+j) % 2 = 1 := by omega
      simp [hi, hj, h]
    · have h : (i+j) % 2 ≠ 1 := by omega
      simp [hi, hj, h]
  have hin : (decide (0 < i) || decide (0 < j)) = decide (0 < i+j) := by
    by_cases hi : 0 < i <;> by_cases hj : 0 < j <;> simp_all
  have hout : (decide (0 < o) || decide (0 < p)) = decide (0 < o+p) := by
    by_cases ho : 0 < o <;> by_cases hp : 0 < p <;> simp_all
  change Sig.mk (decide (i % 2 = 1) != decide (j % 2 = 1))
      (decide (0 < i) || decide (0 < j)) (decide (0 < o) || decide (0 < p)) =
    Sig.mk (decide ((i+j) % 2 = 1)) (decide (0 < i+j)) (decide (0 < o+p))
  rw [hodd, hin, hout]

theorem merge_assoc (a b c : Sig) : merge (merge a b) c = merge a (merge b c) := by
  rcases a with ⟨a₁,a₂,a₃⟩
  rcases b with ⟨b₁,b₂,b₃⟩
  rcases c with ⟨c₁,c₂,c₃⟩
  cases a₁ <;> cases a₂ <;> cases a₃ <;>
  cases b₁ <;> cases b₂ <;> cases b₃ <;>
  cases c₁ <;> cases c₂ <;> cases c₃ <;> rfl

theorem merge_comm (a b : Sig) : merge a b = merge b a := by
  rcases a with ⟨a₁,a₂,a₃⟩
  rcases b with ⟨b₁,b₂,b₃⟩
  cases a₁ <;> cases a₂ <;> cases a₃ <;>
  cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl

theorem zero_merge (a : Sig) : merge zero a = a := by
  rcases a with ⟨a₁,a₂,a₃⟩
  cases a₁ <;> cases a₂ <;> cases a₃ <;> rfl

theorem signature_fold (L : List (ℕ × ℕ)) :
    (L.map (fun p => signature p.1 p.2)).foldr merge zero =
      signature (L.map Prod.fst).sum (L.map Prod.snd).sum := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons, ih, merge_signature]

theorem penaltyA_eq_zero_iff (i o : ℕ) :
    penaltyA (signature i o) = 0 ↔ i = 0 ∨ i % 2 = 1 := by
  unfold penaltyA signature
  by_cases hi : i=0 <;> by_cases ho : i%2=1 <;> simp_all

theorem penaltyB_eq_zero_iff (i o : ℕ) :
    penaltyB (signature i o) = 0 ↔ i = 0 ∨ i % 2 = 1 ∨ o=0 := by
  unfold penaltyB signature
  by_cases hi : i=0 <;> by_cases hodd : i%2=1 <;> by_cases ho : o=0 <;>
    simp_all

theorem penaltyA_le_one (s : Sig) : penaltyA s ≤ 1 := by
  unfold penaltyA
  split <;> omega

theorem penaltyB_le_penaltyA (s : Sig) : penaltyB s ≤ penaltyA s := by
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

#print axioms merge_signature
#print axioms merge_assoc
#print axioms merge_comm
#print axioms zero_merge
#print axioms signature_fold
#print axioms penaltyA_eq_zero_iff
#print axioms penaltyB_eq_zero_iff
#print axioms penaltyA_le_one
#print axioms penaltyB_le_penaltyA
end ParityBlock
