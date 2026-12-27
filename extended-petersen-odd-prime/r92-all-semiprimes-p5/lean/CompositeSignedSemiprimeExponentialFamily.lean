/- SPDX-License-Identifier: MIT -/
import SignedSemiprimeSafeIndices
import CompositeMatchingSafeEven
import CompositeMatchingSafeOdd
import CompositeSignedSemiprimeEPG

namespace CompositeSignedSemiprimeExponentialFamily
open Finset EPGHole EPGOrbit EPGGraph EPGGeneral OddEPG
open SignedSemiprimeSafeIndices CompositeSemiprimePartner CompositeSignedSemiprimePartner CompositeSignedSemiprimeEPG CompositeMatchingSafeEven
open CompositeMatchingSafeOdd CompositeSafeSwapCount CompositeOddPowerSwapCount

theorem middle_not_protected (k p q d : ℕ) (hn : 4*k+1=p*q)
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5≤p) (hpq : p<q) (hband : 4*q<p*(q-11))
    (hpd : ¬ (p∣d)) (hqd : ¬ (q∣d)) (hl : 4*q<2*d) (hu : 2*d<p*(q-11)) :
    ¬MatchingProtected k (signedSemiprimePartner p q) d := by
  intro hb
  rcases hb with hnu|⟨a,ha,hnu,hpa⟩
  · have hnu' : ¬(p*q).Coprime d := by rwa [hn] at hnu
    exact (semiprime_nonunit_classes p q d hp hq hnu').elim hpd hqd
  · have hbands := CompositeSignedSemiprimePartner.signedSemiprimePartner_bands k p q a hn hp hq hp5 hpq hband ha hnu
    by_cases hd : p∣a
    · have h := hbands.1 hd
      omega
    · have h := (hbands.2 hd).2
      omega

theorem signed_semiprime_even_family (h p q : ℕ) (hh : 1≤h)
    (hn : 4*(2*h)+1=p*q) (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5≤p) (hpq : p<q) (hq200 : 200≤q) :
    ∃ F : Finset (Finset (ZMod (4*(2*h)+1))),
      2^((q/200)*(p/2-1))≤F.card ∧
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  let U := safeRanks p q
  have hband := signed_semiprime_large_q_band p q hp5 (by omega)
  have hpodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hU : ∀ a∈U, h < a ∧ a ≤ 2*h ∧ 4*h+1 ≤ 3*a ∧
      ¬MatchingProtected (2*h) (signedSemiprimePartner p q) (2*a-1) ∧
      ¬MatchingProtected (2*h) (signedSemiprimePartner p q) (2*a) := by
    intro a ha
    obtain ⟨ha1,ha2,ha3,hop,hep,hoq,heq,hlo,hhi⟩ :=
      safeRanks_even_arithmetic p q h (by omega) hq200 hpodd (by omega) a ha
    exact ⟨ha1,ha2,ha3,
      middle_not_protected (2*h) p q _ hn hp hq hp5 hpq hband hop hoq hlo (by omega),
      middle_not_protected (2*h) p q _ hn hp hq hp5 hpq hband hep heq (by omega) hhi⟩
  refine ⟨safeFamily h U,?_,?_⟩
  · rw [safeFamily_card h U hh (fun a ha=>⟨by have := (hU a ha).1; omega,(hU a ha).2.1⟩)]
    exact Nat.pow_le_pow_right (by decide : 0<2) (card_safeRanks_sharp_lower p q hp.pos hpq)
  · intro R hR
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
    have htU : T⊆U := mem_powerset.mp hT
    have hm := signed_semiprime_parity_matching (2*h) p q hn hp hq hp5 hpq hband
    apply matching_safe_even_from_indices h (signedSemiprimePartner p q) (subsetSwitch T) hh hm
    intro a ha
    have ht : 0≤a ∧ a.toNat∈T := of_decide_eq_true ha
    exact ⟨ht.1,hU _ (htU ht.2)⟩

theorem signed_semiprime_odd_family (k p q : ℕ) (hk : 3≤k) (hkodd : k%2=1)
    (hn : 4*k+1=p*q) (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5≤p) (hpq : p<q) (hq200 : 200≤q) :
    ∃ F : Finset (Finset (ZMod (4*k+1))),
      2^((q/200)*(p/2-1))≤F.card ∧
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  let U := safeRanks p q
  have hband := signed_semiprime_large_q_band p q hp5 (by omega)
  have hpodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hU : ∀ a∈U, 1 ≤ a ∧ a ≤ k ∧ oddAllowed k (a:ℤ) ∧
      ¬MatchingProtected k (signedSemiprimePartner p q) (2*a-1) ∧
      ¬MatchingProtected k (signedSemiprimePartner p q) (2*a) := by
    intro a ha
    obtain ⟨ha1,ha2,ha3,hop,hep,hoq,heq,hlo,hhi⟩ :=
      safeRanks_arithmetic p q k (by omega) hq200 hpodd hkodd hn a ha
    exact ⟨ha1,ha2,ha3,
      middle_not_protected k p q _ hn hp hq hp5 hpq hband hop hoq hlo (by omega),
      middle_not_protected k p q _ hn hp hq hp5 hpq hband hep heq (by omega) hhi⟩
  refine ⟨oddSafeFamily k U,?_,?_⟩
  · rw [oddSafeFamily_card k U (fun a ha=>⟨(hU a ha).1,(hU a ha).2.1⟩)]
    exact Nat.pow_le_pow_right (by decide : 0<2) (card_safeRanks_sharp_lower p q hp.pos hpq)
  · intro R hR
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
    have htU : T⊆U := mem_powerset.mp hT
    have hm := signed_semiprime_parity_matching k p q hn hp hq hp5 hpq hband
    apply matching_safe_odd_from_indices k hk hkodd (signedSemiprimePartner p q) hm (subsetSwitch T)
    intro a ha
    have ht : 0≤a ∧ a.toNat∈T := of_decide_eq_true ha
    have hcast : (a.toNat:ℤ)=a := by omega
    obtain ⟨ha1,ha2,had,hop,hep⟩ := hU _ (htU ht.2)
    refine ⟨by rwa [hcast] at had,?_,?_⟩
    · have he : (2*a-1).toNat=2*a.toNat-1 := by omega
      rwa [he]
    · have he : (2*a).toNat=2*a.toNat := by omega
      rwa [he]

/-- Both parities of k, with an exponential number of literal connection
sets for sufficiently large products of distinct primes. -/
theorem signed_semiprime_explicit_exponential_family (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5≤p) (hpq : p<q)
    (hq200 : 200≤q) (hmod : (p*q)%4=1) :
    ∃ k : ℕ, 2≤k ∧ 4*k+1=p*q ∧
      ∃ F : Finset (Finset (ZMod (4*k+1))),
        2^((q/200)*(p/2-1))≤F.card ∧
        ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  let k := p*q/4
  have hbig : 1000≤p*q := Nat.mul_le_mul hp5 hq200
  have hdiv := Nat.mod_add_div (p*q) 4
  have hn : 4*k+1=p*q := by dsimp [k]; omega
  have hk : 2≤k := by omega
  by_cases ho : k%2=1
  · obtain ⟨F,hc,hF⟩ := signed_semiprime_odd_family k p q (by omega) ho hn hp hq hp5 hpq hq200
    exact ⟨k,hk,hn,F,hc,hF⟩
  · let h := k/2
    have he : k=2*h := by dsimp [h]; omega
    have hh : 1≤h := by omega
    have hn' : 4*(2*h)+1=p*q := by omega
    obtain ⟨F,hc,hF⟩ := signed_semiprime_even_family h p q hh hn' hp hq hp5 hpq hq200
    exact ⟨2*h,by omega,hn',F,hc,hF⟩

/-- A ratio-independent exponent valid down to p=5. -/
theorem signed_semiprime_score_linear (p q : ℕ) (hp : 5≤p) (hq : 200≤q) :
    (p*q)/2000≤(q/200)*(p/2-1) := by
  have hp' : p≤5*(p/2-1) := by omega
  have hq' : q≤400*(q/200) := by omega
  have h := Nat.mul_le_mul hp' hq'
  apply Nat.div_le_of_le_mul
  calc
    p*q≤5*(p/2-1)*(400*(q/200)) := h
    _=2000*((q/200)*(p/2-1)) := by ring

theorem signed_semiprime_uniform_exponential_family (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5≤p) (hpq : p<q)
    (hq200 : 200≤q) (hmod : (p*q)%4=1) :
    ∃ k : ℕ, 2≤k ∧ 4*k+1=p*q ∧
      ∃ F : Finset (Finset (ZMod (4*k+1))),
        2^((p*q)/2000)≤F.card ∧
        ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  obtain ⟨k,hk,hn,F,hF,hG⟩ := signed_semiprime_explicit_exponential_family p q hp hq hp5 hpq hq200 hmod
  exact ⟨k,hk,hn,F,(Nat.pow_le_pow_right (by decide : 0<2) (signed_semiprime_score_linear p q hp5 hq200)).trans hF,hG⟩

#print axioms middle_not_protected
#print axioms signed_semiprime_even_family
#print axioms signed_semiprime_odd_family
#print axioms signed_semiprime_explicit_exponential_family
#print axioms signed_semiprime_score_linear
#print axioms signed_semiprime_uniform_exponential_family
end CompositeSignedSemiprimeExponentialFamily
