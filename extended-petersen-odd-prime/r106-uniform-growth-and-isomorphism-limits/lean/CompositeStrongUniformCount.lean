/- SPDX-License-Identifier: MIT -/
import CompositeClosedDependentGraphCount
import CompositeDependentCompositeCount
import CompositeWideRankGraph

namespace CompositeStrongUniformCount
open Finset EPGHole EPGGraph CompositeWholeExponentialFamily CompositeParityMatchingEPG CompositeClosedDependentGraphCount DependentBadInventory
open CompositeWideMaskBounds CompositeWideRankMasks CompositeWideAllowedRanks CompositeWideRankGraph

/-- Good-dependent slots have density 2/27 of h, up to a small absolute error. -/
theorem good_count_lower (q : ℕ) : 2*(3*q+1)≤27*goodCount q+54 := by
  unfold goodCount left
  omega

theorem free_loss_upper (q : ℕ) : 6*freeLoss q≤3*q+7 := by
  unfold freeLoss
  omega

theorem exponents_nonnegative (q : ℕ) :
    freeLoss q+goodCount q+mixedCount q+2*doubleCount q≤3*q+1 := by
  unfold freeLoss goodCount mixedCount doubleCount left
  split <;> omega

theorem closed_scaled_exponent (q : ℕ) :
    7*(7*(3*q+1)/8-3) ≤
      7*(3*q+1-freeLoss q-(goodCount q+mixedCount q)-2*doubleCount q)+
        11*(goodCount q+mixedCount q)+14*doubleCount q := by
  have hg:=good_count_lower q
  have hc:=free_loss_upper q
  have hn:=exponents_nonnegative q
  omega

/-- A clean finite lower bound with exponent slope 7/8 in h, slightly
below the sharp asymptotic logarithmic slope of this constructed family. -/
theorem closed_count_lower (q : ℕ) :
    2^(7*(3*q+1)/8-3)≤closedCount q := by
  let a:=goodCount q+mixedCount q
  let v:=doubleCount q
  let e:=3*q+1-freeLoss q-a-2*v
  let t:=7*(3*q+1)/8-3
  have h3 : 2^(11*a)≤(3^a)^7 := by
    calc
      _ = (2^11)^a := by rw [pow_mul]
      _ ≤ (3^7)^a := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have h5 : 2^(14*v)≤(5^v)^7 := by
    calc
      _ = (2^14)^v := by rw [pow_mul]
      _ ≤ (5^7)^v := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  apply (Nat.pow_le_pow_iff_left (n:=7) (by decide)).mp
  calc
    (2^t)^7 = 2^(7*t) := by rw [←pow_mul,Nat.mul_comm]
    _ ≤ 2^(7*e+11*a+14*v) := Nat.pow_le_pow_right (by decide) (closed_scaled_exponent q)
    _ = (2^e)^7*2^(11*a)*2^(14*v) := by rw [pow_add,pow_add,←pow_mul,Nat.mul_comm 7 e]
    _ ≤ (2^e)^7*(3^a)^7*(5^v)^7 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl _) h3) h5
    _ = (closedCount q)^7 := by
      unfold closedCount
      rw [mul_pow,mul_pow]

theorem odd_exponent_strong (k : ℕ) (hk : 3≤k) :
    7*k/16-4 ≤ 2*((k-1)/3)-badQuota k ((k-1)/3)-4 := by
  unfold badQuota
  split <;> omega

theorem no_three_count_lower (h : ℕ) :
    2^h≤2^(h-(h/3-(2*h+2)/9))*3^(h/3-(2*h+2)/9) := by
  let d:=h/3-(2*h+2)/9
  have hd : d≤h := by dsimp [d]; omega
  calc
    2^h=2^(h-d)*2^d := by rw [←pow_add,Nat.sub_add_cancel hd]
    _ ≤ 2^(h-d)*3^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) d)

/-- One finite lower bound, valid for all admissible odd cyclic moduli.
Counts literal connection sets, not all one-factorable graphs. -/
theorem stronger_uniform_literal (k : ℕ) (hk : 2≤k) :
    ∃ F : Finset (Finset (ZMod (4*k+1))),
      2^(7*k/16-4)≤F.card ∧ ∀ R∈F,HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  by_cases he : k%2=1
  · obtain ⟨F,hF,hC⟩ := wide_odd_graph_lower k (by omega) he
    exact ⟨F,(Nat.pow_le_pow_right (by decide) (odd_exponent_strong k (by omega))).trans hF,hC⟩
  · obtain ⟨h,rfl⟩ : ∃ h:ℕ,k=2*h := ⟨k/2,by omega⟩
    by_cases hh : h=1
    · subst h
      refine ⟨{oddFoldedLengths 2},by decide,?_⟩
      intro R hR
      rw [mem_singleton] at hR
      rw [hR]
      exact CompositeOddBFMActual.whole_default_actual 2 (by decide)
    · have hh' : 2≤h := by omega
      by_cases h3 : 3∣8*h+1
      · let q:=h/3
        have heq : h=3*q+1 := by dsimp [q]; omega
        have hq : 1≤q := by omega
        rw [heq]
        obtain ⟨F,hF,hC⟩ := closed_dependent_graph_count q hq
        refine ⟨F,?_,hC⟩
        rw [hF]
        exact (Nat.pow_le_pow_right (by decide) (by omega)).trans (closed_count_lower q)
      · obtain ⟨F,hF,hC⟩ := CompositeDependentCompositeCount.dependent_composite_count h hh' h3
        refine ⟨F,?_,hC⟩
        rw [hF]
        exact (Nat.pow_le_pow_right (by decide) (show 7*(2*h)/16-4≤h by omega)).trans (no_three_count_lower h)

#print axioms good_count_lower
#print axioms free_loss_upper
#print axioms exponents_nonnegative
#print axioms closed_scaled_exponent
#print axioms closed_count_lower
#print axioms odd_exponent_strong
#print axioms no_three_count_lower
#print axioms stronger_uniform_literal
end CompositeStrongUniformCount
