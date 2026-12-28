/- SPDX-License-Identifier: MIT -/
import FiveRowConnectivity
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

namespace FivePathArithmetic
open Finset Relation FiveRowConnectivity
def rows (L B C : ℕ) (i : Fin 5) : ℕ :=
  if i=0 then 0 else if i=1 then L-B else if i=2 then C-B else if i=3 then 2*C-B else 2*C-2*B

def gaps (L B C : ℕ) (i : Fin 5) : ℕ :=
  if i=0 then C-B else if i=1 then B else if i=2 then C-B else if i=3 then L-2*C else B

theorem rows_lt (L B C : ℕ) (hb : 0<B) (hbc : B<C) (hc : 2*C<L) (i : Fin 5) :
    rows L B C i < L := by
  fin_cases i <;> simp [rows] <;> omega

theorem rows_inj (L B C : ℕ) (hb : 0<B) (hbc : B<C) (hc : 2*C<L) :
    Function.Injective (rows L B C) := by
  intro i j he
  fin_cases i <;> fin_cases j <;> simp [rows] at he ⊢ <;> omega

theorem gap_pos (L B C : ℕ) (hb : 0<B) (hbc : B<C) (hc : 2*C<L) (i : Fin 5) :
    0<gaps L B C i := by
  fin_cases i <;> simp [gaps] <;> omega

theorem gap_end (L B C : ℕ) (hb : 0<B) (hbc : B<C) (hc : 2*C<L) (i : Fin 5) :
    (rows L B C i + gaps L B C i) % L = rows L B C (nextOne i) := by
  fin_cases i <;> simp [rows,gaps,nextOne] <;>
    first | rw [Nat.mod_eq_of_lt (by omega)] <;> omega | rw [show L-B+B=L by omega,Nat.mod_self]

theorem gap_empty (L B C : ℕ) (hb : 0<B) (hbc : B<C) (hc : 2*C<L)
    (i j : Fin 5) (s : ℕ) (hs : 0<s) (hst : s<gaps L B C i) :
    (rows L B C i+s)%L ≠ rows L B C j := by
  have hsmall : rows L B C i+s<L := by
    fin_cases i <;> simp [rows,gaps] at hst ⊢ <;> omega
  rw [Nat.mod_eq_of_lt hsmall]
  fin_cases i <;> fin_cases j <;> simp [rows,gaps] at hst ⊢ <;> omega

theorem iterate_add (L : ℕ) (h x : ZMod L) (t:ℕ) :
    (fun r : ZMod L => r+h)^[t] x = x+(t : ZMod L)*h := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply',ih,Nat.cast_succ];ring

theorem unit_path (L B C : ℕ) (hb : 0<B) (hbc : B<C) (hc : 2*C<L)
    (h : (ZMod L)ˣ) :
    ∃ T : Fin 5→ZMod L,
      Function.Injective T ∧
      T 1=T 0-(B : ZMod L)*h ∧
      T 2=T 1+(C : ZMod L)*h ∧
      T 3=T 2+(C : ZMod L)*h ∧
      T 4=T 3-(B : ZMod L)*h ∧
      (∀ x, ∃ i:Fin 5,∃ t:ℕ,(fun r : ZMod L => r+h)^[t] x=T i) ∧
      (∀ i:Fin 5,EqvGen (Adj (fun r : ZMod L => r+h) T) (T i+h) (T (nextOne i))) := by
  let : NeZero L := ⟨by omega⟩
  let T : Fin 5→ZMod L := fun i => (rows L B C i : ZMod L)*h
  have hT : Function.Injective T := by
    intro i j he
    have he' := (Units.mul_left_inj h).mp he
    have hv := congrArg ZMod.val he'
    rw [ZMod.val_natCast_of_lt (rows_lt L B C hb hbc hc i),
      ZMod.val_natCast_of_lt (rows_lt L B C hb hbc hc j)] at hv
    exact rows_inj L B C hb hbc hc hv
  refine ⟨T,hT,?_,?_,?_,?_,?_,?_⟩
  · simp [T,rows,Nat.cast_sub (by omega : B≤L)]
  · simp [T,rows,Nat.cast_sub (by omega : B≤L),Nat.cast_sub (by omega : B≤C)]
    ring
  · simp [T,rows,Nat.cast_sub (by omega : B≤2*C),Nat.cast_sub (by omega : B≤C)]
    ring
  · simp [T,rows,Nat.cast_sub (by omega : B≤2*C),Nat.cast_sub (by omega : 2*B≤2*C)]
    ring
  · intro x
    let y := -x*(↑h⁻¹ : ZMod L)
    refine ⟨0,y.val,?_⟩
    rw [iterate_add,ZMod.natCast_zmod_val]
    simp [T,rows,y,mul_assoc]
  · intro i
    let q := gaps L B C i
    have hq : 0<q := gap_pos L B C hb hbc hc i
    apply segment (fun r : ZMod L => r+h) T i (nextOne i) (q-1)
    · rw [iterate_add]
      have he : ((rows L B C i+q : ℕ) : ZMod L) = rows L B C (nextOne i) := by
        rw [←ZMod.natCast_mod, gap_end L B C hb hbc hc i]
      have hcast : ((q-1 : ℕ) : ZMod L)+1=q := by
        rw [Nat.cast_sub (by omega : 1≤q),Nat.cast_one,sub_add_cancel]
      dsimp [T]
      rw [← he,Nat.cast_add]
      linear_combination (congrArg (fun z : ZMod L => z*(h : ZMod L)) hcast)
    · intro s hs hm
      obtain ⟨j,_,hj⟩ := mem_image.mp hm
      rw [iterate_add] at hj
      have he : ((rows L B C i+1+s : ℕ) : ZMod L)*h = (rows L B C j : ZMod L)*h := by
        dsimp [T] at hj
        rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
        linear_combination -hj
      have hh := congrArg ZMod.val ((Units.mul_left_inj h).mp he)
      rw [ZMod.val_natCast,ZMod.val_natCast_of_lt (rows_lt L B C hb hbc hc j)] at hh
      exact gap_empty L B C hb hbc hc i j (1+s) (by omega) (by omega) (by simpa [Nat.add_assoc] using hh)

#print axioms unit_path
end FivePathArithmetic
