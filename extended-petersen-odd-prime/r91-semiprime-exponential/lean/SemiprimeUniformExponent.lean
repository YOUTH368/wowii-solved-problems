/- SPDX-License-Identifier: MIT -/
import CompositeSemiprimeExponentialFamily

namespace SemiprimeUniformExponent
open Finset EPGHole EPGOrbit EPGGraph EPGGeneral
open CompositeSemiprimeExponentialFamily

/-- Uniform explicit exponent lower bound, independent of the ratio of the
two primes. It counts literal connection sets, not graph isomorphism types. -/
theorem semiprime_score_linear (p q : ℕ) (hp : 7≤p) (hq : 200≤q) :
    (p*q)/1600≤(q/200)*(p/2-1) := by
  have hp' : p≤4*(p/2-1) := by omega
  have hq' : q≤400*(q/200) := by omega
  have h := Nat.mul_le_mul hp' hq'
  apply Nat.div_le_of_le_mul
  calc
    p*q≤4*(p/2-1)*(400*(q/200)) := h
    _=1600*((q/200)*(p/2-1)) := by ring

theorem semiprime_uniform_exponential_family (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hp7 : 7≤p) (hpq : p<q)
    (hq200 : 200≤q) (hmod : (p*q)%4=1) :
    ∃ k : ℕ, 2≤k ∧ 4*k+1=p*q ∧
      ∃ F : Finset (Finset (ZMod (4*k+1))),
        2^((p*q)/1600)≤F.card ∧
        ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  obtain ⟨k,hk,hn,F,hF,hG⟩ := semiprime_explicit_exponential_family p q hp hq hp7 hpq hq200 hmod
  exact ⟨k,hk,hn,F,(Nat.pow_le_pow_right (by decide : 0<2) (semiprime_score_linear p q hp7 hq200)).trans hF,hG⟩

#print axioms semiprime_score_linear
#print axioms semiprime_uniform_exponential_family
end SemiprimeUniformExponent
