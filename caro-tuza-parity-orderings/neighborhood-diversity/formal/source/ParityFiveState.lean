import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega

set_option warningAsError true
set_option maxHeartbeats 0
namespace ParityFiveState

inductive St where
  | untouched | middleEven | middleOdd | last | exhausted
  deriving DecidableEq, Repr

open St
def encode (n r : ℕ) : St :=
  if r=n then untouched else if r=0 then exhausted else if r=1 then last
  else if r%2=0 then middleEven else middleOdd

def bit (n : ℕ) : St → ℕ
  | untouched => n%2
  | middleEven | exhausted => 0
  | middleOdd | last => 1

def positive (s : St) : Prop := s ≠ exhausted

def oneCount (n : ℕ) (s : St) : Prop := s=last ∨ (s=untouched ∧ n=1)

inductive Step (n : ℕ) : St → St → Prop where
  | untouchedOne (h : n=1) : Step n untouched exhausted
  | untouchedTwo (h : n=2) : Step n untouched last
  | untouchedBigEven (h : 3≤n) (hp : (n-1)%2=0) : Step n untouched middleEven
  | untouchedBigOdd (h : 3≤n) (hp : (n-1)%2=1) : Step n untouched middleOdd
  | middleEvenNext : Step n middleEven middleOdd
  | middleEvenLast : Step n middleEven last
  | middleOddNext : Step n middleOdd middleEven
  | lastNext : Step n last exhausted

/-- A coordinate's projected suffix: each step consumes one letter of this class. -/
inductive Tail (n : ℕ) : St → ℕ → Prop where
  | stop : Tail n exhausted 0
  | cons {s t r} : Step n s t → Tail n t r → Tail n s (r+1)

/-- Every accepted coordinate suffix certifies exact boundary states and parity.
Untouched has not yet been decremented; its exact remaining count is supplied
by the total letter count, not by the suffix relation alone. -/
def SuffixOK (n : ℕ) (s : St) (r : ℕ) : Prop :=
  match s with
  | untouched => 0<r ∧ r%2=n%2
  | middleEven => 2≤r ∧ r%2=0
  | middleOdd => 2≤r ∧ r%2=1
  | last => r=1
  | exhausted => r=0

theorem tail_sound {n : ℕ} {s : St} {r : ℕ} (h : Tail n s r) :
    SuffixOK n s r := by
  induction h with
  | stop => rfl
  | @cons s t r hstep htail ih =>
    cases hstep <;> simp only [SuffixOK] at ih ⊢ <;> omega

/-- Accepted suffix plus exact consumed-count information forces the symbolic
state to equal the true remaining-count status. -/
theorem tail_forces_encode {n r : ℕ} {s : St} (_hn : 0<n) (_hr : r≤n)
    (h : Tail n s r) (hU : s=untouched ↔ r=n) :
    s=encode n r := by
  have hOK := tail_sound h
  cases s <;> simp only [SuffixOK] at hOK
  · simp [encode,hU.mp rfl]
  all_goals
    have hne : r≠n := by simpa using hU
    simp [encode,hne]; split_ifs <;> simp_all

theorem encode_bit {n r : ℕ} : bit n (encode n r)=r%2 := by
  unfold encode
  split_ifs <;> simp_all [bit]

theorem encode_positive {n r : ℕ} (hn : 0<n) :
    positive (encode n r) ↔ 0<r := by
  unfold positive encode
  split_ifs <;> simp_all <;> omega

theorem encode_one {n r : ℕ} (_hn : 0<n) :
    oneCount n (encode n r) ↔ r=1 := by
  unfold oneCount encode
  split_ifs <;> simp_all

theorem encode_untouched {n r : ℕ} :
    encode n r=untouched ↔ r=n := by
  unfold encode
  split_ifs <;> simp_all

/-- Each true decrement is allowed by the state-transition graph. -/
theorem encode_step {n r : ℕ} (hr : 0<r) (hrn : r≤n) :
    Step n (encode n r) (encode n (r-1)) := by
  unfold encode
  split_ifs
  all_goals first
    | exact Step.untouchedOne (by omega)
    | exact Step.untouchedTwo (by omega)
    | exact Step.untouchedBigEven (by omega) (by omega)
    | exact Step.untouchedBigOdd (by omega) (by omega)
    | exact Step.middleEvenNext
    | exact Step.middleEvenLast
    | exact Step.middleOddNext
    | exact Step.lastNext
    | omega

#print axioms tail_sound
#print axioms tail_forces_encode
#print axioms encode_bit
#print axioms encode_positive
#print axioms encode_one
#print axioms encode_untouched
#print axioms encode_step
end ParityFiveState
