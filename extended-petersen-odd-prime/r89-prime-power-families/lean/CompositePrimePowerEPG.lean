/- SPDX-License-Identifier: MIT -/
import CompositePowerPairBridge
import CompositePowerPartner
import MatchedRainbowEPG

namespace CompositePrimePowerEPG
open Finset EPGHole EPGOrbit EPGGraph OddEPG EPGGeneral CompositePairCycles CompositeUnitNormalize
open CompositePowerPairBridge CompositePowerPartner CompositeDefaultEvenKey CompositePrimeSquareEPG MatchedRainbowEPG

theorem power_partner_pair (k p e a : ℕ) (hn : 4*k+1=p^e)
    (hp : p.Prime) (hp3 : 3≤p)
    (ha : a∈Icc 1 (2*k)) (hnu : ¬(4*k+1).Coprime a) :
    PairDecomp k (a:ZMod (4*k+1)) (powerPartner p e a:ZMod (4*k+1)) := by
  obtain ⟨_,hu,_,A,M,j,hA,hM,hn',he⟩ := powerPartner_spec k p e a hn hp hp3 ha hnu
  exact divisor_congruent_pair k a (powerPartner p e a) A M j hn' hA hM hu he

/-- Unconditional prime-power EPG result for the default odd/even
positive folded lengths when the modulus is 1 mod 8. -/
theorem power_default_chromaticIndex (h p e : ℕ) (hh : 1≤h)
    (hn : 4*(2*h)+1=p^e) (hp : p.Prime) (hp3 : 3≤p) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (defaultEvenDiff h false))) (2*(2*h)+1) := by
  classical
  refine matched_rainbow_chromaticIndex (2*h) (by omega) (powerPartner p e)
    (defaultEvenDiff h) ?_ ?_ ?_ ?_
    (defaultEvenDiff_injective h hh) (defaultEvenDiff_positive h hh)
    (defaultEvenDiff_surj h hh) (defaultEvenLabel h)
    (defaultEvenLabel_injective h hh) (defaultEven_key h hh)
  · intro b i hnu
    have ha : (defaultEvenDiff h b i).val∈Icc 1 (2*(2*h)) := by
      have hv := (mem_positiveLengths_iff _).mp (defaultEvenDiff_positive h hh b i)
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    obtain ⟨hb,_,hpar,_⟩ := powerPartner_spec (2*h) p e (defaultEvenDiff h b i).val hn hp hp3 ha hnu
    exact defaultEven_same_parity_onto h hh b i _ hb hpar
  · intro a ha hnu
    exact (powerPartner_spec (2*h) p e a hn hp hp3 ha hnu).2.1
  · intro a ha b hb hna hnb he
    exact powerPartner_injOn (2*h) p e hn hp hp3 ⟨ha,hna⟩ ⟨hb,hnb⟩ he
  · intro a ha hnu
    exact power_partner_pair (2*h) p e a hn hp hp3 ha hnu

theorem power_even_parameter (p e : ℕ) (hp3 : 3≤p) (he : 0<e)
    (hmod : p^e%8=1) : ∃ h : ℕ,1≤h ∧ 4*(2*h)+1=p^e := by
  let h := p^e/8
  have hdiv := Nat.mod_add_div (p^e) 8
  have hpow : 3≤p^e := hp3.trans (Nat.le_self_pow (by omega : e≠0) p)
  refine ⟨h,by dsimp [h]; omega,by dsimp [h]; omega⟩

theorem power_odd_partition_chromaticIndex (p e : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (he : 0<e) (hmod : p^e%8=1) :
    ∃ h : ℕ,1≤h ∧ 4*(2*h)+1=p^e ∧
      HasChromaticIndex
        (extendedPetersen ((positiveLengths (4*(2*h)+1)).filter (fun a => a.val%2=1)))
        (2*(2*h)+1) := by
  obtain ⟨h,hh,hn⟩ := power_even_parameter p e hp3 he hmod
  refine ⟨h,hh,hn,?_⟩
  rw [←square_default_odd_lengths h hh]
  exact power_default_chromaticIndex h p e hh hn hp hp3

/-- An especially simple infinite subfamily: every positive even
exponent of every odd prime automatically gives modulus 1 mod 8. -/
theorem even_power_mod_eight (p e : ℕ) (hp : p.Prime) (hp3 : 3≤p) :
    p^(2*e)%8=1 := by
  have ho : Odd (p^e) := (hp.odd_of_ne_two (by omega)).pow
  obtain ⟨t,ht⟩ := ho
  have hmod : (t*(t+1))%2=0 := by
    rw [Nat.mul_mod]
    by_cases ht0 : t%2=0
    · simp [ht0]
    · have ht1 : t%2=1 := by omega
      have ht2 : (t+1)%2=0 := by omega
      simp [ht1,ht2]
  have hm := Nat.mod_add_div (t*(t+1)) 2
  have hpoly : (p^e)*(p^e)=4*(t*(t+1))+1 := by rw [ht]; ring
  rw [mul_comm 2 e,pow_mul,pow_two,hpoly]
  omega

theorem even_power_odd_partition_chromaticIndex (p e : ℕ) (hp : p.Prime)
    (hp3 : 3≤p) (he : 0<e) :
    ∃ h : ℕ,1≤h ∧ 4*(2*h)+1=p^(2*e) ∧
      HasChromaticIndex
        (extendedPetersen ((positiveLengths (4*(2*h)+1)).filter (fun a => a.val%2=1)))
        (2*(2*h)+1) :=
  power_odd_partition_chromaticIndex p (2*e) hp hp3 (by omega) (even_power_mod_eight p e hp hp3)

#print axioms power_partner_pair
#print axioms power_default_chromaticIndex
#print axioms power_even_parameter
#print axioms power_odd_partition_chromaticIndex
#print axioms even_power_mod_eight
#print axioms even_power_odd_partition_chromaticIndex
end CompositePrimePowerEPG
