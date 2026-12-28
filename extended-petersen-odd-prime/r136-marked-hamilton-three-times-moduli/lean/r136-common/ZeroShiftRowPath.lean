/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Equiv.Basic
namespace ZeroShiftRowPath

def row (t i:ℕ) : ℕ := if i=0 then 0 else if i≤t then t+1-i else i

theorem row_bound (L t i:ℕ) (ht:t<L) (hi:i<L) : row t i<L := by
  unfold row
  repeat' first | split | omega

theorem row_invol (t i:ℕ) : row t (row t i)=i := by
  unfold row
  by_cases h:i=0
  · simp [h]
  · by_cases h':i≤t
    · rw [if_neg h,if_pos h',if_neg (by omega),if_pos (by omega)]
      omega
    · simp [h,h']

def perm (L t:ℕ) (ht:t<L) : Equiv.Perm (Fin L) where
  toFun i := ⟨row t i.val,row_bound L t i.val ht i.isLt⟩
  invFun i := ⟨row t i.val,row_bound L t i.val ht i.isLt⟩
  left_inv i := Fin.ext (row_invol t i.val)
  right_inv i := Fin.ext (row_invol t i.val)

theorem row_jump_first (t:ℕ) (ht:1≤t) : row t 0=0 ∧ row t 1=t := by simp [row,ht]

theorem row_jump_second (t:ℕ) (ht:0<t) : row t t=1 ∧ row t (t+1)=t+1 := by
  simp [row,show t≠0 by omega,show ¬t+1≤t by omega]

theorem row_descend (t i:ℕ) (hi:0<i) (hit:i<t) :
    row t i=row t (i+1)+1 := by
  simp [row,show i≠0 by omega,show i≤t by omega,show i+1≤t by omega]
  omega

theorem row_ascend (t i:ℕ) (hit:t<i) :
    row t (i+1)=row t i+1 := by
  simp [row,show i≠0 by omega,show ¬i≤t by omega,show ¬i+1≤t by omega]

/-- Each consecutive path edge is exactly a unit B step or one of the two C jumps. -/
theorem row_edge (L t i:ℕ) (ht:3≤t) (_htL:t+1<L) (hi:i+1<L) :
    (i=0 ∧ row t i=0 ∧ row t (i+1)=t) ∨
    (i=t ∧ row t i=1 ∧ row t (i+1)=t+1) ∨
    (0<i ∧ i<t ∧ row t i=row t (i+1)+1) ∨
    (t<i ∧ row t (i+1)=row t i+1) := by
  by_cases h0:i=0
  · subst i
    exact Or.inl ⟨rfl,(row_jump_first t (by omega)).1,(row_jump_first t (by omega)).2⟩
  by_cases he:i=t
  · subst i
    exact Or.inr (Or.inl ⟨rfl,(row_jump_second t (by omega)).1,(row_jump_second t (by omega)).2⟩)
  by_cases hl:i<t
  · exact Or.inr (Or.inr (Or.inl ⟨by omega,hl,row_descend t i (by omega) hl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega,row_ascend t i (by omega)⟩))

def BCut (L t:ℕ) : Finset ℕ := (Finset.Icc 1 (t-1)) ∪ (Finset.Icc (t+1) (L-2))
def label (t j:ℕ):ℕ := (if j<t then t-j else j)%2

theorem BCut_card (L t:ℕ) (ht:3≤t) (hL:t+1<L) : (BCut L t).card=L-3 := by
  have hdis : Disjoint (Finset.Icc 1 (t-1)) (Finset.Icc (t+1) (L-2)) := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    simp only [Finset.mem_Icc] at hj hk
    omega
  rw [BCut,Finset.card_union_of_disjoint hdis,Nat.card_Icc,Nat.card_Icc]
  omega

theorem label_start (t:ℕ) (ht:3≤t) (ho:t%2=1) : label t 1=0 := by
  simp [label,show 1<t by omega]
  omega

theorem label_end (L t:ℕ) (ht:3≤t) (hL:t+1<L) (ho:t%2=1) (hodd:L%2=1) :
    (if t=L-2 then label t (t-1) else label t (L-2))=1 := by
  by_cases h:t=L-2
  · rw [if_pos h]
    simp [label,show t-1<t by omega]
    omega
  · simp [h,label,show ¬L-2<t by omega]
    omega

theorem label_alternate (t j:ℕ) (_hj:0<j) (ht:j+1<t ∨ t<j) :
    label t j ≠ label t (j+1) := by
  rcases ht with h|h
  · simp [label,show j<t by omega,show j+1<t by omega]; omega
  · simp [label,show ¬j<t by omega,show ¬j+1<t by omega]; omega

theorem label_bridge (t:ℕ) (ht:3≤t) (ho:t%2=1) :
    label t (t-1)≠label t (t+1) := by
  simp [label,show t-1<t by omega,show ¬t+1<t by omega]
  omega

#print axioms row_invol
#print axioms perm
#print axioms row_edge
#print axioms BCut_card
#print axioms label_start
#print axioms label_end
#print axioms label_alternate
#print axioms label_bridge
end ZeroShiftRowPath
