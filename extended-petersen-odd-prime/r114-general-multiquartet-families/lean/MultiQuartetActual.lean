/- SPDX-License-Identifier: MIT -/
import MultiQuartetMulticycle
import IntegerSlotTransfer

namespace MultiQuartetActual
open Finset EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG
open MultiQuartetMulticycle IntegerSlotTransfer
abbrev V (h : ℕ) := ZMod (4*(2*h)+1)

/-- Quadratic interval packing conditions; add-one form is equivalent
to 4m(m+1)  ≤  4h−1 since h is positive. -/
def Admissible (h m : ℕ) : Prop :=
  1 ≤ m ∧ 3*m+1 ≤ h ∧ 4*m*(m+1)+1 ≤ 4*h

theorem admissible_int {h m : ℕ} (ha : Admissible h m) :
    1 ≤ (m:ℤ) ∧ 3*(m:ℤ)+1 ≤ h ∧ 4*(m:ℤ)*((m:ℤ)+1) ≤ 4*(h:ℤ)-1 := by
  obtain ⟨hm,hh,hp⟩ := ha
  have hp' : 4*(m:ℤ)*((m:ℤ)+1)+1 ≤ 4*(h:ℤ) := by exact_mod_cast hp
  exact ⟨by exact_mod_cast hm,by exact_mod_cast hh,by omega⟩

def extendChoice {m : ℕ} (c : Fin m → Fin 6) (z : ℤ) : Fin 6 :=
  if hz : 0 ≤ z ∧ z<(m:ℤ) then c ⟨z.toNat,by omega⟩ else 0

theorem extendChoice_val {m : ℕ} (c : Fin m → Fin 6) (z : Fin m) :
    extendChoice c (z.val:ℤ)=c z := by
  unfold extendChoice
  rw [dif_pos (by have := z.isLt; omega)]
  congr 1

/-- All integer arithmetic of the quadratically packed blocks is
transported through the reusable multi-cycle graph interface. -/
theorem multi_certificate (h m : ℕ) (ha : Admissible h m) (c : ℤ → Fin 6) :
    SlotCertificate (2*h) (next h m) (vSlot h m c) (dLen h m c) := by
  obtain ⟨hm,hh,hp⟩ := admissible_int ha
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj hk
    push_cast at hk ⊢
    exact next_bounds h m j hm hh hj hk
  · intro i j hi hik hj hjk he
    push_cast at hik hjk
    exact next_inj h m i j hm hh hi hik hj hjk he
  · intro j b hj hk
    push_cast at hk ⊢
    have hb:=vSlot_bounds h m j c b hm hh hp hj hk
    exact ⟨hb.1,by omega⟩
  · intro i j b e hi hik hj hjk he
    push_cast at hik hjk
    exact vSlot_inj h m i j c b e hm hh hp hi hik hj hjk he
  · intro j b hj hk
    push_cast at hk
    have he:= dLen_bounds h m j c b hm hh hj hk
    exact ⟨he.1,by push_cast;have := he.2;omega⟩
  · intro i j b e hi hik hj hjk he
    push_cast at hik hjk
    exact dLen_inj h m i j c b e hm hh hi hik hj hjk he
  · intro a ha
    have ha' : a∈Set.Icc 1 (4*(h:ℤ)) := ⟨ha.1,by have := ha.2;push_cast at *;omega⟩
    obtain ⟨b,j,hj,hjk,he⟩:=dLen_surj h m a c hm hh ha'
    exact ⟨b,j,hj,by push_cast;omega,he⟩
  · intro j hj hk
    push_cast at hk ⊢
    exact vLeft h m j c hm hh hj hk
  · intro j hj hk
    push_cast at hk ⊢
    exact vRight h m j c hm hh hj hk

def multiLayer (h m : ℕ) (c : Fin m → Fin 6) : Finset (V h) :=
  IntegerSlotTransfer.layer (2*h) (dLen h m (extendChoice c))

theorem multi_semiprime_factors (h m q : ℕ) (ha : Admissible h m)
    (hq : q.Prime) (hq7 : 7 ≤ q) (hn : 4*(2*h)+1=3*q) (c : Fin m → Fin 6) :
    HasFactors (extendedPetersen (multiLayer h m c)) (2*(2*h)+1) :=
  integer_slot_factors (multi_certificate h m ha (extendChoice c)) q hq hq7 hn

theorem multi_semiprime_class1 (h m q : ℕ) (ha : Admissible h m)
    (hq : q.Prime) (hq7 : 7 ≤ q) (hn : 4*(2*h)+1=3*q) (c : Fin m → Fin 6) :
    HasChromaticIndex (extendedPetersen (multiLayer h m c)) (2*(2*h)+1) :=
  integer_slot_class1 (multi_certificate h m ha (extendChoice c)) q hq hq7 hn

#print axioms admissible_int
#print axioms extendChoice_val
#print axioms multi_certificate
#print axioms multi_semiprime_factors
#print axioms multi_semiprime_class1
end MultiQuartetActual
