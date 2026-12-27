/- SPDX-License-Identifier: MIT -/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Card

namespace CompositeAdjacentCRT
open Finset

def Adjacent (n : ℕ) := {x : ZMod n // IsUnit x ∧ IsUnit (x+1)}

theorem adjacent_mul (m n : ℕ) (hc : m.Coprime n) :
    Nat.card (Adjacent (m*n))=Nat.card (Adjacent m)*Nat.card (Adjacent n) := by
  let e := ZMod.chineseRemainder hc
  let f : Adjacent (m*n) ≃ Adjacent m × Adjacent n :=
    { toFun := fun x=>⟨⟨(e x.val).1,by
          have hu := x.property.1.map e
          have hv := x.property.2.map e
          rw [map_add,map_one] at hv
          exact ⟨(Prod.isUnit_iff.mp hu).1,(Prod.isUnit_iff.mp hv).1⟩⟩,
        ⟨(e x.val).2,by
          have hu := x.property.1.map e
          have hv := x.property.2.map e
          rw [map_add,map_one] at hv
          exact ⟨(Prod.isUnit_iff.mp hu).2,(Prod.isUnit_iff.mp hv).2⟩⟩⟩
      invFun := fun x=>⟨e.symm (x.1.val,x.2.val),by
        have hu : IsUnit (x.1.val,x.2.val) := Prod.isUnit_iff.mpr ⟨x.1.property.1,x.2.property.1⟩
        have hv : IsUnit ((x.1.val,x.2.val)+1) := Prod.isUnit_iff.mpr ⟨x.1.property.2,x.2.property.2⟩
        have hv' := hv.map e.symm
        rw [map_add,map_one] at hv'
        exact ⟨hu.map e.symm,hv'⟩⟩
      left_inv := by intro x; apply Subtype.ext; exact e.symm_apply_apply x.val
      right_inv := by intro x; apply Prod.ext <;> apply Subtype.ext
                      · exact congrArg Prod.fst (e.apply_symm_apply (x.1.val,x.2.val))
                      · exact congrArg Prod.snd (e.apply_symm_apply (x.1.val,x.2.val)) }
  rw [Nat.card_congr f,Nat.card_prod]

theorem adjacent_prime (p : ℕ) (hp : p.Prime) :
    Nat.card (Adjacent p)=p-2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let S : Finset (ZMod p) := {0,-1}
  have hS : S.card=2 := by simp [S,show (0:ZMod p)≠ -1 by simp]
  have he : Adjacent p ≃ {x : ZMod p // x∉ S} := by
    apply Equiv.subtypeEquivRight
    intro x
    change (IsUnit x ∧ IsUnit (x+1)) ↔ x∉ S
    simp [S,isUnit_iff_ne_zero,add_eq_zero_iff_eq_neg]
  rw [Nat.card_congr he,Nat.card_eq_fintype_card,Fintype.card_subtype_compl,ZMod.card]
  simpa [Fintype.card_coe] using congrArg (fun x=>p-x) hS

theorem adjacent_one : Nat.card (Adjacent 1)=1 := by
  classical
  have h : ∀ x : ZMod 1,IsUnit x ∧ IsUnit (x+1) := by
    intro x
    have hx : x=1 := Subsingleton.elim _ _
    constructor
    · rw [hx]; exact isUnit_one
    · have he : x+1=1 := Subsingleton.elim _ _
      rw [he]; exact isUnit_one
  unfold Adjacent
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv h),Nat.card_eq_fintype_card,ZMod.card]

theorem adjacent_prime_product (S : Finset ℕ) (hs : ∀ p∈S,p.Prime) :
    Nat.card (Adjacent (∏ p∈S,p))=∏ p∈S,(p-2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using adjacent_one
  | @insert p S hpS ih =>
    have hp := hs p (mem_insert_self _ _)
    have hS : ∀ q∈S,q.Prime := fun q hq=>hs q (mem_insert_of_mem hq)
    rw [prod_insert hpS,prod_insert hpS,adjacent_mul,adjacent_prime p hp,ih hS]
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact (hp.coprime_iff_not_dvd).mpr (fun hd=>hpS ((Nat.dvd_prime (hS q hq)).mp hd |>.resolve_left hp.ne_one ▸ hq))

#print axioms adjacent_mul
#print axioms adjacent_prime
#print axioms adjacent_one
#print axioms adjacent_prime_product
end CompositeAdjacentCRT
