/- SPDX-License-Identifier: MIT -/
import SquareFlipSeed
import OddDefaultFresh

namespace OddDefaultFlip
open Finset EPGOrbit EPGGraph EPGHole EPGGeneral OddEPG
open CompositeAbstractKeyedEPG SquareFlipKey SquareFlipGraph SquareFlipSeed OddDefaultFresh
abbrev V (k : ℕ) := ZMod (4*k+1)
abbrev I (k : ℕ) := Fin (2*k)

variable {k : ℕ} [NeZero (2*k)]

theorem zero_pred_val : ((0:I k)-1).val=2*k-1 := by
  have hk : 0<k := by have := NeZero.pos (2*k);omega
  let i : Fin k := ⟨k-1,by omega⟩
  have hn : nextEvenPos i=(0:I k) := by
    apply Fin.ext
    change (if (k-1)+1=k then 0 else 2*(k-1)+2)=0
    rw [if_pos (by omega)]
  have h : oddPos i+1=0 := (odd_succ i).trans hn
  have he : oddPos i=(0:I k)-1 := eq_sub_of_add_eq h
  rw [←he]
  change 2*(k-1)+1=2*k-1
  omega

theorem zero_succ_val : ((0:I k)+1).val=1 := by
  rw [zero_add,Fin.val_one',Nat.mod_eq_of_lt (pos_size (k:=k))]

theorem zero_flip_free_a (r : ℤ) (hk : 3≤k) (hr : 4*r=3*((k:ℤ)+1)) :
    ∀ i,newMiddle (zLabel k (aLabel k r noSwitch)) 0≠ zLabel k (aLabel k r noSwitch) i := by
  have hk' : 3≤(k:ℤ) := by exact_mod_cast hk
  have hW : WideA k r noSwitch := by simp [WideA,noSwitch]
  have hv : newMiddle (zLabel k (aLabel k r noSwitch)) 0=((k:ℤ)+2*r-3:ℤ) := by
    unfold newMiddle zLabel
    rw [zero_pred_val,zero_succ_val,Fin.val_zero]
    have he : (((2*k-1:ℕ):ℤ))=2*(k:ℤ)-1 := by omega
    simp only [Nat.cast_one,Nat.cast_zero]
    rw [he,a_last,a_first _ _ hk' hr,a_zero _ _ hk']
    have hn : ((4*(k:ℤ)+1:ℤ):V k)=0 := by
      rw [show 4*(k:ℤ)+1=((4*k+1:ℕ):ℤ) by push_cast;ring,Int.cast_natCast,ZMod.natCast_self]
    push_cast at *
    linear_combination hn
  intro i hi
  rw [hv] at hi
  change (((k:ℤ)+2*r-3:ℤ):V k)=(aLabel k r noSwitch (i.val:ℤ):V k) at hi
  have hi0 : 0≤(i.val:ℤ) := by positivity
  have hi1 : (i.val:ℤ)<2*(k:ℤ) := by exact_mod_cast i.isLt
  have hb := aLabel_range noSwitch hk' hr hi0 hi1 hW
  rw [ZMod.intCast_eq_intCast_iff',show ((4*k+1:ℕ):ℤ)=4*(k:ℤ)+1 by push_cast;ring,
      Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt hb.1 hb.2] at hi
  exact a_fresh_int k r i.val hk' hr hi0 hi1 hi.symm

theorem zero_flip_free_b (r : ℤ) (hk : 5≤k) (hr : 4*r=3*(k:ℤ)+1) :
    ∀ i,newMiddle (zLabel k (bLabel k r noSwitch)) 0≠ zLabel k (bLabel k r noSwitch) i := by
  have hk' : 5≤(k:ℤ) := by exact_mod_cast hk
  have hW : WideB k r noSwitch := by simp [WideB,noSwitch]
  have hv : newMiddle (zLabel k (bLabel k r noSwitch)) 0=((k:ℤ)+2*r-3:ℤ) := by
    unfold newMiddle zLabel
    rw [zero_pred_val,zero_succ_val,Fin.val_zero]
    have he : (((2*k-1:ℕ):ℤ))=2*(k:ℤ)-1 := by omega
    simp only [Nat.cast_one,Nat.cast_zero]
    rw [he,b_last,b_first _ _ hk' hr,b_zero _ _ hk']
    have hn : ((4*(k:ℤ)+1:ℤ):V k)=0 := by
      rw [show 4*(k:ℤ)+1=((4*k+1:ℕ):ℤ) by push_cast;ring,Int.cast_natCast,ZMod.natCast_self]
    push_cast at *
    linear_combination hn
  intro i hi
  rw [hv] at hi
  change (((k:ℤ)+2*r-3:ℤ):V k)=(bLabel k r noSwitch (i.val:ℤ):V k) at hi
  have hi0 : 0≤(i.val:ℤ) := by positivity
  have hi1 : (i.val:ℤ)<2*(k:ℤ) := by exact_mod_cast i.isLt
  have hb := bLabel_range noSwitch hk' hr hi0 hi1 hW
  rw [ZMod.intCast_eq_intCast_iff',show ((4*k+1:ℕ):ℤ)=4*(k:ℤ)+1 by push_cast;ring,
      Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt hb.1 hb.2] at hi
  exact b_fresh_int k r i.val hk' hr hi0 hi1 hi.symm

theorem default_rainbow_a (r : ℤ) (hk : 3≤k) (hr : 4*r=3*((k:ℤ)+1)) :
    Rainbow (zLabel k (aLabel k r noSwitch)) (rawLength k (slotDiff k (aPairIndex k r) noSwitch)) := by
  have hk' : 3≤(k:ℤ) := by exact_mod_cast hk
  have hW : WideA k r noSwitch := by simp [WideA,noSwitch]
  have hsp : noSwitch r=false := rfl
  have ord:=aPairIndex_bij hk' hr
  apply rainbow_from_slots
  · exact aZLabel_injective k r noSwitch hk' hr hW
  · exact slotDiff_inj noSwitch ord
  · exact slotDiff_mem noSwitch ord
  · exact slotDiff_surj noSwitch ord
  · intro b i
    have h := a_key_slot_orbit k r noSwitch hk' hr hW hsp b i
    cases b <;> exact h

theorem default_rainbow_b (r : ℤ) (hk : 5≤k) (hr : 4*r=3*(k:ℤ)+1) :
    Rainbow (zLabel k (bLabel k r noSwitch)) (rawLength k (slotDiff k (bPairIndex k r) noSwitch)) := by
  have hk' : 5≤(k:ℤ) := by exact_mod_cast hk
  have hW : WideB k r noSwitch := by simp [WideB,noSwitch]
  have hsp : noSwitch r=false := rfl
  have hsp1 : noSwitch 1=false := rfl
  have ord:=bPairIndex_bij hk' hr
  apply rainbow_from_slots
  · exact bZLabel_injective k r noSwitch hk' hr hW
  · exact slotDiff_inj noSwitch ord
  · exact slotDiff_mem noSwitch ord
  · exact slotDiff_surj noSwitch ord
  · intro b i
    have h := b_key_slot_orbit k r noSwitch hk' hr hW hsp1 hsp b i
    cases b <;> exact h

/-- The boundary reflection gives a genuinely different connection set;
the predecessor's length was not present on the initial even side. -/
theorem zero_flip_changes_partition (l : I k→V k) (hl : Function.Injective l) :
    partitionLeft (flipLengths l 0)≠partitionLeft l := by
  have hk : 0<k := by have := NeZero.pos (2*k);omega
  have hj : ∃ i : Fin k,evenPos i=(0:I k) := by
    refine ⟨⟨0,hk⟩,?_⟩
    rfl
  have hp : ∀ i : Fin k,evenPos i≠(0:I k)-1 := by
    intro i he
    have h := congrArg Fin.val he
    rw [zero_pred_val] at h
    change 2*i.val=2*k-1 at h
    omega
  intro he
  have hm : l ((0:I k)-1)∈partitionLeft (flipLengths l 0) := by
    rw [flip_left_exchange l hl 0 hj hp]
    exact mem_insert_self _ _
  rw [he] at hm
  obtain ⟨i,_,hi⟩:=mem_image.mp hm
  exact hp i (hl hi)

/-- The default odd-key reflections produce actual EPG factorizations at
semiprime moduli, for both congruence classes of odd k. -/
theorem default_flip_a_factors (q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*k+1=3*q) (r : ℤ) (hk : 3≤k) (hr : 4*r=3*((k:ℤ)+1)) :
    HasFactors (extendedPetersen
      (partitionLeft (flipLengths (rawLength k (slotDiff k (aPairIndex k r) noSwitch)) 0))) (2*k+1) :=
  flip_semiprime_factors q hq hq7 hn _ _ (default_rainbow_a r hk hr) 0 (zero_flip_free_a r hk hr)

theorem default_flip_b_factors (q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*k+1=3*q) (r : ℤ) (hk : 5≤k) (hr : 4*r=3*(k:ℤ)+1) :
    HasFactors (extendedPetersen
      (partitionLeft (flipLengths (rawLength k (slotDiff k (bPairIndex k r) noSwitch)) 0))) (2*k+1) :=
  flip_semiprime_factors q hq hq7 hn _ _ (default_rainbow_b r hk hr) 0 (zero_flip_free_b r hk hr)

#print axioms zero_pred_val
#print axioms zero_succ_val
#print axioms zero_flip_free_a
#print axioms zero_flip_free_b
#print axioms default_rainbow_a
#print axioms default_rainbow_b
#print axioms zero_flip_changes_partition
#print axioms default_flip_a_factors
#print axioms default_flip_b_factors
end OddDefaultFlip
