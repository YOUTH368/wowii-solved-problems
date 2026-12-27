/- SPDX-License-Identifier: MIT -/
import CompositeOddPowerSwapCount
import CompositeOddPowerSafeIndices
import CompositePowerExponentialFamily

namespace CompositeAllPowerExponentialFamily
open Finset EPGHole EPGOrbit EPGGraph EPGGeneral
open CompositeOddPowerSafeSwaps CompositeOddPowerSwapCount CompositeOddPowerSafeIndices
open CompositePowerExponentialFamily

theorem odd_power_explicit_exponential_family (k p e : ℕ) (hk : 3≤k) (hodd : k%2=1)
    (hn : 4*k+1=p^e) (hp : p.Prime) (hp3 : 3≤p)
    (he : 0<e) (hB : 200≤p^(e-1)) :
    ∃ F : Finset (Finset (ZMod (4*k+1))),
      F.card=2^((p^(e-1)/200)*(p/2)) ∧
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  let B := p^(e-1)
  let U := oddPowerSafePairIndices p B
  have hoddp := hp.eq_two_or_odd.resolve_left (by omega)
  have hpow : p^e=p*B := by dsimp [B]; rw [←pow_succ',show e-1+1=e by omega]
  have hn' : 4*k+1=p*B := hn.trans hpow
  have hU := odd_power_safe_indices_sound p B k hp3 hB hoddp hodd hn'
  have hs : ∀ a∈U, OddSafeIndex k p B (a:ℤ) := by
    intro a ha
    obtain ⟨ha0,_,had,hdOdd,hdEven,hbig⟩ := hU a ha
    have hcastOdd : (2*(a:ℤ)-1).toNat=2*a-1 := by omega
    have hcastEven : (2*(a:ℤ)).toNat=2*a := by omega
    exact ⟨had,by rw [hcastOdd]; exact hdOdd,by rw [hcastEven]; exact hdEven,
      by rw [hcastOdd]; exact hbig⟩
  refine ⟨oddSafeFamily k U,?_,?_⟩
  · rw [oddSafeFamily_card k U (fun a ha => ⟨(hU a ha).1,(hU a ha).2.1⟩)]
    rw [show U.card=(B/200)*(p/2) from card_odd_power_safe_indices p B hp3]
  · exact oddSafeFamily_chromaticIndex k p e hk hodd hn hp hp3 U hs

/-- Every sufficiently large prime-power modulus congruent to one modulo
four (including both parities of k) has an explicit exponential family
of literal connection sets whose extended Petersen graphs are class 1. -/
theorem all_power_explicit_exponential_family (p e : ℕ) (hp : p.Prime)
    (hp3 : 3≤p) (he : 0<e) (hmod : p^e%4=1) (hB : 200≤p^(e-1)) :
    ∃ k : ℕ, 2≤k ∧ 4*k+1=p^e ∧
      ∃ F : Finset (Finset (ZMod (4*k+1))),
        2^((p^(e-1)/200)*(p/2))≤F.card ∧
        ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  let k := p^e/4
  have hpow : p^e=p*p^(e-1) := by rw [←pow_succ',show e-1+1=e by omega]
  have hbig : 600≤p^e := by
    rw [hpow]
    exact Nat.mul_le_mul hp3 hB
  have hm := Nat.mod_add_div (p^e) 4
  have hk : 2≤k := by dsimp [k]; omega
  have hn : 4*k+1=p^e := by dsimp [k]; omega
  by_cases ho : k%2=1
  · obtain ⟨F,hc,hF⟩ := odd_power_explicit_exponential_family k p e (by omega) ho hn hp hp3 he hB
    exact ⟨k,hk,hn,F,by rw [hc],hF⟩
  · have hhmod : p^e%8=1 := by omega
    obtain ⟨h,hh,hn',F,hc,hF⟩ := power_explicit_exponential_family p e hp hp3 he hhmod (by omega)
    refine ⟨2*h,by omega,hn',F,?_,hF⟩
    rw [hc]
    apply Nat.pow_le_pow_right (by decide : 0<2)
    exact Nat.mul_le_mul_right _ (by omega)

#print axioms odd_power_explicit_exponential_family
#print axioms all_power_explicit_exponential_family
end CompositeAllPowerExponentialFamily
