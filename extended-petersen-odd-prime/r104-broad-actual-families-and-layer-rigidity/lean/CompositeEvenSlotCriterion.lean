/- SPDX-License-Identifier: MIT -/
import CompositeBroadSignedFamily
import BoundarySlotCompatibility

namespace CompositeEvenSlotCriterion
open Finset EvenEPG CompositeSignedEvenKey CompositeArbitrarySlotPairing CompositeMixedBlockBits
open LowerSlotCompatibility CompositeIsolatedReserve

def slotRank (h j : ℕ) : ℕ := if j < h then h+j+1 else 2*h-j
def slotEvenLength (h j : ℕ) : ℕ :=
  if j < h then 2*slotRank h j else if j=2*h-1 then 2*h else 2*slotRank h j-2

theorem slot_value_nat (h : ℕ) (hh : 1 ≤ h) (sw : ℤ→Bool) (b : Bool) (j : Fin (2*h)) :
    (signedEvenDiff h sw b j).val=pick (2*slotRank h j.val-1) (slotEvenLength h j.val) (sw (slotRank h j.val:ℤ)) b := by
  have hj := j.isLt
  have hR : pairIndex (h:ℤ) (j.val:ℤ)=(slotRank h j.val:ℤ) := by
    unfold pairIndex slotRank
    split <;> split <;> omega
  have hE : 2*evenIndex (h:ℤ) (j.val:ℤ)=(slotEvenLength h j.val:ℤ) := by
    by_cases hJ : j.val < h
    · have hJi : (j.val:ℤ)<(h:ℤ) := by exact_mod_cast hJ
      rw [evenIndex,if_pos hJi,slotEvenLength,if_pos hJ,hR]
      push_cast
      ring
    · have hJi : ¬ (j.val:ℤ)<(h:ℤ) := by omega
      rw [evenIndex,if_neg hJi,slotEvenLength,if_neg hJ]
      by_cases hL : j.val=2*h-1
      · rw [if_pos hL,if_pos (by omega)]
        push_cast
        ring
      · rw [if_neg hL,if_neg (by omega),hR]
        have hP : 1 ≤ slotRank h j.val := by unfold slotRank; split <;> omega
        omega
  have hR0 : 1 ≤ slotRank h j.val := by unfold slotRank; split <;> omega
  have hv := signedEvenDiff_val h sw hh b j
  rw [slotInt,oddLen,evenLen,hR,hE] at hv
  unfold pick
  by_cases he : sw (slotRank h j.val:ℤ)=b
  · rw [if_pos he]
    rw [if_pos he.symm] at hv
    omega
  · rw [if_neg he]
    rw [if_neg (Ne.symm he)] at hv
    omega

theorem upper_block_iff (h i : ℕ) (hi : 0 < i) (s t : Bool) :
    (∀ b:Bool,(8*h+1).gcd ((pick (2*i-1) (2*i) s b).gcd
      (pick (2*(i+1)-1) (2*(i+1)) t b))=1) ↔
      (3 ∣ (8*h+1) ∧ i%3=2 → s=t) := by
  have he : 4*(2*h)+1=8*h+1 := by omega
  have h0 := pair_folded_coprime (2*h) i (i+1) 1 hi (by omega) (by omega) (by decide)
  have h1 := pair_folded_coprime (2*h) i (i+1) 0 hi (by omega) (by omega) (by decide)
  have hs := short_pair_coprime (2*h) i
  have hl := long_pair_coprime_iff (2*h) i hi
  rw [he] at h0 h1 hs hl
  simp only [Nat.sub_zero] at h1
  cases s <;> cases t <;> simp [Bool.forall_bool,pick,h0,h1,hs,hl]

theorem dep_sw_one_two_false (h : ℕ) (hh : 2 ≤ h) (sw : ℤ→Bool) (ha : admissibleDependent h sw) :
    sw 1=false ∧ sw 2=false := by
  constructor
  · exact swapped_closing_false_dep (by omega) ha
  · cases he : sw 2
    · rfl
    · have ht := ha 2 he
      rcases ht with ht|ht <;> omega

/-- Exact condition for the fixed adjacent-slot partition of either layer.
This is not a converse to graph class-1 itself. -/
theorem dependent_slots_iff (h : ℕ) (hh : 2 ≤ h) (sw : ℤ→Bool) (ha : admissibleDependent h sw) :
    SlotsCompatible (2*h) (signedEvenDiff h sw) ↔
      ∀ j, j < h-1 → 3 ∣ (8*h+1) → j%3=0 →
        sw (slotRank h (2*j):ℤ)=sw (slotRank h (2*j+1):ℤ) := by
  have hiff (j : ℕ) (hj : j < h) :
      (∀ b:Bool,(8*h+1).gcd ((pick (2*slotRank h (2*j)-1) (slotEvenLength h (2*j)) (sw (slotRank h (2*j):ℤ)) b).gcd
      (pick (2*slotRank h (2*j+1)-1) (slotEvenLength h (2*j+1)) (sw (slotRank h (2*j+1):ℤ)) b))=1) ↔
      (j < h-1 → 3 ∣ (8*h+1) → j%3=0 →
        sw (slotRank h (2*j):ℤ)=sw (slotRank h (2*j+1):ℤ)) := by
    by_cases hc : j=h-1
    · subst j
      have hR : slotRank h (2*(h-1))=2 := by unfold slotRank; rw [if_neg (by omega)]; omega
      have hS : slotRank h (2*(h-1)+1)=1 := by unfold slotRank; rw [if_neg (by omega)]; omega
      have hE : slotEvenLength h (2*(h-1))=2 := by unfold slotEvenLength; rw [if_neg (by omega),if_neg (by omega),hR]
      have hF : slotEvenLength h (2*(h-1)+1)=2*h := by unfold slotEvenLength; rw [if_neg (by omega),if_pos (by omega)]
      obtain ⟨h1,h2⟩ := dep_sw_one_two_false h hh sw ha
      rw [hR,hS,hE,hF]
      change (∀ b : Bool, (8*h+1).gcd ((pick (2*2-1) 2 (sw 2) b).gcd (pick (2*1-1) (2*h) (sw 1) b))=1) ↔ (_ → _ → _ → sw 2=sw 1)
      rw [h1,h2]
      constructor
      · intro _ h; omega
      · intro _ b
        cases b
        · simp [pick]
        · simpa [pick] using (closure_block h).2
    · have hlt : j < h-1 := by omega
      by_cases hu : 2*j+1 < h
      · have hR : slotRank h (2*j)=h+2*j+1 := by simp [slotRank,show 2*j < h by omega]
        have hS : slotRank h (2*j+1)=h+2*j+1+1 := by simp [slotRank,hu]; omega
        have hE : slotEvenLength h (2*j)=2*(h+2*j+1) := by simp [slotEvenLength,hR,show 2*j < h by omega]
        have hF : slotEvenLength h (2*j+1)=2*(h+2*j+1+1) := by simp [slotEvenLength,hu,hS]
        rw [hR,hS,hE,hF,upper_block_iff h _ (by omega)]
        have he : 3 ∣ (8*h+1) ∧ (h+2*j+1)%3=2 ↔ 3 ∣ (8*h+1) ∧ j%3=0 := by omega
        rw [he]
        tauto
      · by_cases hl : h ≤ 2*j
        · have hR : slotRank h (2*j)=2*h-2*j := by simp [slotRank,show ¬2*j < h by omega]
          have hS : slotRank h (2*j+1)=2*h-2*j-1 := by rw [slotRank,if_neg hu]; omega
          have hE : slotEvenLength h (2*j)=2*(2*h-2*j)-2 := by simp [slotEvenLength,hR,show ¬2*j < h by omega,show 2*j≠2*h-1 by omega]
          have hF : slotEvenLength h (2*j+1)=2*(2*h-2*j-1)-2 := by simp [slotEvenLength,hu,hS,show 2*j+1≠2*h-1 by omega]
          rw [hR,hS,hE,hF,lower_block_iff h _ (by omega)]
          have he : 3 ∣ (8*h+1) ∧ (2*h-2*j)%3=2 ↔ 3 ∣ (8*h+1) ∧ j%3=0 := by omega
          rw [he]
          tauto
        · have hb : 2*j+1=h := by omega
          have hR : slotRank h (2*j)=2*h := by rw [slotRank,if_pos (by omega)]; omega
          have hS : slotRank h (2*j+1)=h := by rw [slotRank,if_neg hu]; omega
          have hE : slotEvenLength h (2*j)=4*h := by rw [slotEvenLength,if_pos (by omega),hR]; omega
          have hF : slotEvenLength h (2*j+1)=2*h-2 := by rw [slotEvenLength,if_neg hu,if_neg (by omega),hS]
          rw [hR,hS,hE,hF,show 2*(2*h)-1=4*h-1 by omega,cross_block_iff h (by omega)]
          have he : 3 ∣ (8*h+1) → j%3=0 := by omega
          tauto
  constructor
  · intro hG j hj h3 hm
    have hj' : j < (2*h)/2 := by omega
    apply (hiff j (by omega)).mp _ hj h3 hm
    intro b
    have hg := hG j hj' b
    rw [slot_value_nat h (by omega),slot_value_nat h (by omega)] at hg
    simpa [show 4*(2*h)+1=8*h+1 by omega] using hg
  · intro hG j hj b
    have hg := (hiff j (by omega)).mpr (hG j) b
    rw [slot_value_nat h (by omega),slot_value_nat h (by omega)]
    simpa [show 4*(2*h)+1=8*h+1 by omega] using hg

theorem dependent_slots_no_three (h : ℕ) (hh : 2 ≤ h) (sw : ℤ→Bool)
    (ha : admissibleDependent h sw) (hn : ¬3 ∣ (8*h+1)) :
    SlotsCompatible (2*h) (signedEvenDiff h sw) := by
  exact (dependent_slots_iff h hh sw ha).mpr (fun _ _ h3 _=>False.elim (hn h3))

#print axioms slot_value_nat
#print axioms upper_block_iff
#print axioms dep_sw_one_two_false
#print axioms dependent_slots_iff
#print axioms dependent_slots_no_three
end CompositeEvenSlotCriterion
