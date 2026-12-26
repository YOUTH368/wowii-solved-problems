/- SPDX-License-Identifier: MIT -/
import ParityCountWalk
import ParitySymbolicDegree

set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace ParityFiveState
open St
variable {ι : Type*} [DecidableEq ι]

/-- Quotient of a twin-type partition: each type is a clique or independent,
and other-neighbor types are specified by a finite set. -/
structure QuotientData (ι : Type*) where
  clique : ι → Bool
  nbr : ι → Finset ι

/-- Actual legality (for a live type) in the reverse deletion interpretation. -/
def actualLegal (B : Bool) (Q : QuotientData ι) (n r : ι→ℕ) (i : ι) : Prop :=
  legalA (Q.clique i) (Q.nbr i) r i ∨
    (B=true ∧ degree (Q.clique i) (Q.nbr i) r i =
      degree (Q.clique i) (Q.nbr i) n i)

/-- Symbolic legality at the same type in the compressed automaton. -/
def symbolicLegal (B : Bool) (Q : QuotientData ι) (n : ι→ℕ) (s : ι→St) (i : ι) : Prop :=
  symbolicA (Q.clique i) (Q.nbr i) n s i ∨
    (B=true ∧ noRemovedNeighbor (Q.clique i) (Q.nbr i) s i)

theorem actual_symbolic_legal (B : Bool) (Q : QuotientData ι) (n r : ι→ℕ)
    (i : ι) (hn : ∀ j,0<n j) (hi : 0<r i) (hle : ∀ j,r j≤n j) :
    actualLegal B Q n r i ↔ symbolicLegal B Q n (fun j=>encode (n j) (r j)) i := by
  unfold actualLegal symbolicLegal
  rw [actual_symbolic_A _ _ _ _ _ hn hi,symbolic_no_removed_neighbor _ _ _ _ _ hle hi]

open Classical in
def defectBit (P : Prop) : ℕ := if P then 0 else 1

theorem defectBit_congr {P R : Prop} (h : P↔R) : defectBit P=defectBit R := by
  rw [show P=R from propext h]

def actualCost (B : Bool) (Q : QuotientData ι) (n r : ι→ℕ) (i : ι) : ℕ :=
  defectBit (actualLegal B Q n r i)

def symbolicCost (B : Bool) (Q : QuotientData ι) (n : ι→ℕ) (s : ι→St) (i : ι) : ℕ :=
  defectBit (symbolicLegal B Q n s i)

theorem actual_symbolic_cost (B : Bool) (Q : QuotientData ι) (n r : ι→ℕ)
    (i : ι) (hn : ∀ j,0<n j) (hi : 0<r i) (hle : ∀ j,r j≤n j) :
    actualCost B Q n r i = symbolicCost B Q n (fun j=>encode (n j) (r j)) i :=
  defectBit_congr (actual_symbolic_legal B Q n r i hn hi hle)

/-- Defect of a quotient deletion word. Counts are the surviving suffix
counts, including the vertex about to be removed. -/
def wordCost (B : Bool) (Q : QuotientData ι) (n : ι→ℕ) : List ι→ℕ
  | [] => 0
  | i::w => actualCost B Q n (fun j=>(i::w).count j) i + wordCost B Q n w

/-- Symbolic walks retaining all decrement transitions and recording a
cost of one exactly at a symbolic violation. -/
inductive CostWalk (B : Bool) (Q : QuotientData ι) (n : ι→ℕ) :
    (ι→St) → List ι → ℕ → Prop where
  | stop : CostWalk B Q n (fun _=>exhausted) [] 0
  | cons {s t w c} (i : ι) :
      Step (n i) (s i) (t i) →
      (∀ j,j≠i→t j=s j) →
      CostWalk B Q n t w c →
      CostWalk B Q n s (i::w) (symbolicCost B Q n s i+c)

omit [DecidableEq ι] in
theorem CostWalk.forgetCost {B : Bool} {Q : QuotientData ι} {n : ι→ℕ} {s w c}
    (h : CostWalk B Q n s w c) : CountWalk n s w := by
  induction h with
  | stop => exact CountWalk.stop
  | cons i hs ho hw ih => exact CountWalk.cons i hs ho ih

/-- The arbitrary symbolic walk cost is exact once letter counts and untouched
indicators are truthful. In particular no accepted path can under-report
violations by fabricating earlier boundary states. -/
theorem costWalk_sound {B : Bool} {Q : QuotientData ι} {n : ι→ℕ} {s w c}
    (h : CostWalk B Q n s w c) (hn : ∀ j,0<n j)
    (hc : ∀ j,w.count j≤n j) (hU : ∀ j,s j=untouched ↔ w.count j=n j) :
    c=wordCost B Q n w := by
  induction h with
  | stop => rfl
  | @cons s t w c i hs ho hw ih =>
    have hstep := CountWalk.cons i hs ho hw.forgetCost
    have henc := countWalk_state_correct hstep hn hc hU
    obtain ⟨hc',hU'⟩ := countWalk_step_invariant hs ho hc hU
    have htail := ih hc' hU'
    have hi : 0<(i::w).count i := by simp
    have heq : s=(fun j=>encode (n j) ((i::w).count j)) := funext henc
    rw [wordCost,htail,heq,actual_symbolic_cost B Q n _ i hn hi hc]

/-- Every deletion word whose counts fit in the declared multiplicities
admits a cost walk starting at its genuine count encoding. -/
theorem wordCost_realizes_walk (B : Bool) (Q : QuotientData ι) (n : ι→ℕ) (w : List ι)
    (hn : ∀ j,0<n j) (hc : ∀ j,w.count j≤n j) :
    CostWalk B Q n (fun j=>encode (n j) (w.count j)) w (wordCost B Q n w) := by
  induction w with
  | nil =>
    have h : (fun j=>encode (n j) ([].count j)) = (fun _=>exhausted) := by
      funext j
      simp [encode,show ¬0=n j by have := hn j; omega]
    rw [h,wordCost]
    exact CostWalk.stop
  | cons i w ih =>
    have hc' : ∀ j,w.count j≤n j := by
      intro j
      have h := hc j
      by_cases he : i=j <;> simp_all [List.count_cons]; omega
    have hi : 0<(i::w).count i := by simp
    have hs : Step (n i) (encode (n i) ((i::w).count i)) (encode (n i) (w.count i)) := by
      have h := encode_step hi (hc i)
      convert h using 1
      simp
    have ho : ∀ j,j≠i→encode (n j) (w.count j)=encode (n j) ((i::w).count j) := by
      intro j hj
      simp [Ne.symm hj]
    have h := CostWalk.cons i hs ho (ih hc')
    rw [wordCost,actual_symbolic_cost B Q n _ i hn hi hc]
    exact h

/-- For any exact-multiplicity word, a symbolic walk exists with exactly
its true quotient count of violated vertices. -/
theorem exact_word_cost_walk_iff (B : Bool) (Q : QuotientData ι) (n : ι→ℕ)
    (w : List ι) (c : ℕ) (hn : ∀ j,0<n j) (hc : ∀ j,w.count j=n j) :
    CostWalk B Q n (fun _=>untouched) w c ↔ c=wordCost B Q n w := by
  have hle : ∀ j,w.count j≤n j := fun j => (hc j).le
  constructor
  · intro h
    apply costWalk_sound h hn hle
    intro j
    simp [hc j]
  · intro h
    subst c
    have h := wordCost_realizes_walk B Q n w hn hle
    have he : (fun j=>encode (n j) (w.count j)) = (fun _=>untouched) := by
      funext j
      simp [encode,hc j]
    rwa [he] at h

#print axioms actual_symbolic_legal
#print axioms actual_symbolic_cost
#print axioms CostWalk.forgetCost
#print axioms costWalk_sound
#print axioms wordCost_realizes_walk
#print axioms exact_word_cost_walk_iff
end ParityFiveState
