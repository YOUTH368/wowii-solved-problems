/- SPDX-License-Identifier: MIT -/
import CompositePowerSafeSwaps
import CompositePowerSafeIndices

namespace CompositePowerExponentialFamily
open Finset EPGHole EPGOrbit EPGGraph EPGGeneral
open CompositePrimePowerEPG CompositePowerSafeSwaps CompositeSafeSwapCount CompositePowerSafeIndices

theorem power_explicit_safe_indices (h p e : ℕ) (hn : 4*(2*h)+1=p^e)
    (hp : p.Prime) (hp3 : 3≤p) (he : 0<e) (hB : 100≤p^(e-1)) :
    ∀ a∈powerSafePairIndices p (p^(e-1)), PowerSafeFirstBlock h p (p^(e-1)) a := by
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hpow : p^e=p*p^(e-1) := by rw [←pow_succ',show e-1+1=e by omega]
  have hn' : 8*h+1=p*p^(e-1) := by omega
  exact power_safe_indices_sound p (p^(e-1)) h hp3 hB hodd hn'

/-- Explicit exponentially large signed families at prime powers
n=p^e≡1 mod 8. The exponent is floor(p^(e−1)/100)*floor(p/2),
so the family is exponential in n even for fixed p as e grows. -/
theorem power_explicit_exponential_family (p e : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (he : 0<e) (hmod : p^e%8=1) (hB : 100≤p^(e-1)) :
    ∃ h : ℕ, 1≤h ∧ 4*(2*h)+1=p^e ∧
      ∃ F : Finset (Finset (ZMod (4*(2*h)+1))),
        F.card=2^((p^(e-1)/100)*(p/2)) ∧
        ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  obtain ⟨h,hh,hn⟩ := power_even_parameter p e hp3 he hmod
  let U := powerSafePairIndices p (p^(e-1))
  have hU := power_explicit_safe_indices h p e hn hp hp3 he hB
  refine ⟨h,hh,hn,safeFamily h U,?_,?_⟩
  · rw [safeFamily_card h U hh (fun a ha => ⟨by have := (hU a ha).1; omega,
      (hU a ha).2.1⟩)]
    rw [show U.card=(p^(e-1)/100)*(p/2) from card_power_safe_indices p (p^(e-1)) hp3]
  · exact power_safeFamily_chromaticIndex h p e hh hn hp hp3 U hU

theorem even_power_explicit_exponential_family (p e : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (he : 0<e) (hB : 100≤p^(2*e-1)) :
    ∃ h : ℕ, 1≤h ∧ 4*(2*h)+1=p^(2*e) ∧
      ∃ F : Finset (Finset (ZMod (4*(2*h)+1))),
        F.card=2^((p^(2*e-1)/100)*(p/2)) ∧
        ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) :=
  power_explicit_exponential_family p (2*e) hp hp3 (by omega)
    (even_power_mod_eight p e hp hp3) hB

#print axioms power_explicit_safe_indices
#print axioms power_explicit_exponential_family
#print axioms even_power_explicit_exponential_family
end CompositePowerExponentialFamily
