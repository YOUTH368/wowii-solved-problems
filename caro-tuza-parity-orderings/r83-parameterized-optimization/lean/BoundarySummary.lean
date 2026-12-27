import Mathlib

/-! Exact finite degree summaries used by the bounded-treewidth parity-order DP.
The graph-level DP and its complexity are stated separately in the paper proof. -/
namespace ParityTreeDP

@[ext] structure Summary where
  inZero : Bool
  inOdd : Bool
  outZero : Bool
  deriving DecidableEq, Repr

def summary (i o : Nat) : Summary := ⟨i == 0, i % 2 == 1, o == 0⟩

def merge (s t : Summary) : Summary :=
  ⟨s.inZero && t.inZero, s.inOdd != t.inOdd, s.outZero && t.outZero⟩

def badA (s : Summary) : Bool := !s.inZero && !s.inOdd

def badB (s : Summary) : Bool := badA s && !s.outZero

theorem merge_counts (i j o p : Nat) :
    merge (summary i o) (summary j p) = summary (i+j) (o+p) := by
  apply Summary.ext
  · rw [Bool.eq_iff_iff]
    simp [merge, summary, Nat.add_eq_zero_iff]
  · rw [Bool.eq_iff_iff]
    simp only [merge, summary, bne_iff_ne, beq_iff_eq]
    by_cases hi : i % 2 = 1 <;> by_cases hj : j % 2 = 1
    all_goals (simp_all; omega)
  · rw [Bool.eq_iff_iff]
    simp [merge, summary, Nat.add_eq_zero_iff]

theorem badA_counts (i o : Nat) : badA (summary i o) = true ↔ i ≠ 0 ∧ i % 2 = 0 := by
  simp [badA, summary]

theorem badB_counts (i o : Nat) : badB (summary i o) = true ↔ i ≠ 0 ∧ i % 2 = 0 ∧ o ≠ 0 := by
  simp [badB, badA, summary]
  omega

theorem merge_assoc (a b c : Summary) : merge (merge a b) c = merge a (merge b c) := by
  rcases a with ⟨a₁,a₂,a₃⟩; rcases b with ⟨b₁,b₂,b₃⟩; rcases c with ⟨c₁,c₂,c₃⟩
  cases a₁ <;> cases a₂ <;> cases a₃ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases c₁ <;> cases c₂ <;> cases c₃ <;> rfl

structure Block (α : Type) where
  left : List α
  right : List α
  common : α

def glue {α : Type} : List (Block α) → List α → List α → List α
  | [], l, r => l ++ r
  | b :: bs, l, r => b.left ++ b.right ++ [b.common] ++ glue bs l r

def leftOrder {α : Type} : List (Block α) → List α → List α
  | [], l => l
  | b :: bs, l => b.left ++ [b.common] ++ leftOrder bs l

def rightOrder {α : Type} : List (Block α) → List α → List α
  | [], r => r
  | b :: bs, r => b.right ++ [b.common] ++ rightOrder bs r

theorem glue_filter_left {α : Type} (p : α → Bool) (bs : List (Block α)) (l r : List α)
    (hbs : ∀ b ∈ bs, b.left.filter p = b.left ∧ b.right.filter p = [] ∧ p b.common = true)
    (hl : l.filter p = l) (hr : r.filter p = []) :
    (glue bs l r).filter p = leftOrder bs l := by
  induction bs with
  | nil => simp [glue, leftOrder, hl, hr]
  | cons b bs ih =>
    have h := hbs b (by simp)
    have ht : ∀ x ∈ bs, x.left.filter p = x.left ∧ x.right.filter p = [] ∧ p x.common = true := by
      intro x hx; exact hbs x (by simp [hx])
    simp [glue, leftOrder, h.1, h.2.1, h.2.2, ih ht]

theorem glue_filter_right {α : Type} (p : α → Bool) (bs : List (Block α)) (l r : List α)
    (hbs : ∀ b ∈ bs, b.right.filter p = b.right ∧ b.left.filter p = [] ∧ p b.common = true)
    (hl : l.filter p = []) (hr : r.filter p = r) :
    (glue bs l r).filter p = rightOrder bs r := by
  induction bs with
  | nil => simp [glue, rightOrder, hl, hr]
  | cons b bs ih =>
    have h := hbs b (by simp)
    have ht : ∀ x ∈ bs, x.right.filter p = x.right ∧ x.left.filter p = [] ∧ p x.common = true := by
      intro x hx; exact hbs x (by simp [hx])
    simp [glue, rightOrder, h.1, h.2.1, h.2.2, ih ht]

#print axioms merge_counts
#print axioms badA_counts
#print axioms badB_counts
#print axioms merge_assoc
#print axioms glue_filter_left
#print axioms glue_filter_right
end ParityTreeDP
