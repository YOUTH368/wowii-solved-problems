/- SPDX-License-Identifier: MIT -/
import OddEPGFullLabels

namespace OddDefaultFresh
open OddEPG

def noSwitch : ℤ→Bool := fun _=>false

theorem a_zero (k r : ℤ) (hk : 3≤k) : aLabel k r noSwitch 0=0 := by
  unfold aLabel
  rw [if_neg (by omega),if_pos (by decide)]
  decide

theorem b_zero (k r : ℤ) (hk : 5≤k) : bLabel k r noSwitch 0=0 := by
  unfold bLabel
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by decide)]
  decide

theorem a_first (k r : ℤ) (hk : 3≤k) (hr : 4*r=3*(k+1)) :
    aLabel k r noSwitch 1=4*k := by
  unfold aLabel
  rw [if_neg (by omega),if_neg (by decide)]
  change aMiddle k r noSwitch 1=4*k
  unfold aMiddle ordinaryMiddle aIndex noSwitch
  rw [if_neg (by decide : ¬ (false=true)),if_pos (by omega)]
  ring

theorem b_first (k r : ℤ) (hk : 5≤k) (hr : 4*r=3*k+1) :
    bLabel k r noSwitch 1=4*k-2 := by
  unfold bLabel
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by decide)]
  change bMiddle k r noSwitch 1=4*k-2
  unfold bMiddle ordinaryMiddle bIndex noSwitch
  rw [if_neg (by decide : ¬ (false=true)),if_pos (by omega)]
  ring

theorem a_last (k r : ℤ) : aLabel k r noSwitch (2*k-1)=k+2*r-2 := by
  simp [aLabel]

theorem b_last (k r : ℤ) : bLabel k r noSwitch (2*k-1)=k+2*r := by
  unfold bLabel
  rw [if_neg (by omega),if_neg (by omega),if_pos rfl]

/-- The reflection of the first vertex in the default Case A key gives
the integer representative k+2r−3, strictly outside every existing label. -/
theorem a_fresh_int (k r t : ℤ) (hk : 3≤k) (hr : 4*r=3*(k+1))
    (ht0 : 0≤t) (ht1 : t<2*k) :
    aLabel k r noSwitch t≠k+2*r-3 := by
  have hW : WideA k r noSwitch := by simp [WideA,noSwitch]
  unfold aLabel
  split
  · omega
  · split
    · omega
    · have hm := aMiddle_wide_range noSwitch hk hr (j:=(t+1)/2) (by omega) (by omega) hW
      have h := hm.2.2.2.2 rfl
      omega

theorem b_fresh_int (k r t : ℤ) (hk : 5≤k) (hr : 4*r=3*k+1)
    (ht0 : 0≤t) (ht1 : t<2*k) :
    bLabel k r noSwitch t≠k+2*r-3 := by
  have hW : WideB k r noSwitch := by simp [WideB,noSwitch]
  unfold bLabel
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split
        · omega
        · have hm := bMiddle_wide_range noSwitch hk hr (j:=(t+1)/2) (by omega) (by omega) hW
          have h := hm.2.2.2.2 rfl
          omega

#print axioms a_zero
#print axioms b_zero
#print axioms a_first
#print axioms b_first
#print axioms a_last
#print axioms b_last
#print axioms a_fresh_int
#print axioms b_fresh_int
end OddDefaultFresh
