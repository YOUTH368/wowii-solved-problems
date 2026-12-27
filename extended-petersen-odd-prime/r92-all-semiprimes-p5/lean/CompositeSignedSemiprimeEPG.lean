/- SPDX-License-Identifier: MIT -/
import CompositeSignedDivisorPair
import CompositeSignedSemiprimePartner
import CompositeParityMatchingEPG

namespace CompositeSignedSemiprimeEPG
open Finset EPGHole EPGOrbit EPGGraph EPGGeneral
open CompositeParityMatchingEPG CompositeSignedSemiprimePartner CompositeSignedDivisorPair

theorem signed_semiprime_parity_matching (k p q : ℕ) (hn : 4*k+1=p*q)
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5≤p) (hpq : p<q)
    (hband : 4*q<p*(q-11)) :
    ParityMatching k (signedSemiprimePartner p q) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha hnu
    obtain ⟨hb,_,hpar,_⟩ := signedSemiprimePartner_spec k p q a hn hp hq hp5 hpq hband ha hnu
    exact ⟨hb,hpar⟩
  · intro a ha hnu
    exact (signedSemiprimePartner_spec k p q a hn hp hq hp5 hpq hband ha hnu).2.1
  · intro a ha b hb hna hnb he
    exact signedSemiprimePartner_injOn k p q hn hp hq hp5 hpq hband ⟨ha,hna⟩ ⟨hb,hnb⟩ he
  · intro a ha hnu
    obtain ⟨_,hu,_,A,M,j,hA,hM,hn',he⟩ := signedSemiprimePartner_spec k p q a hn hp hq hp5 hpq hband ha hnu
    exact divisor_signed_congruent_pair k a (signedSemiprimePartner p q a) A M j hn' hA hM hu he

/-- A sign-reflected low partner makes the band criterion work for the
fixed small prime p=5, as well as all larger primes. -/
theorem signed_semiprime_default_chromaticIndex (k p q : ℕ) (hn : 4*k+1=p*q)
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5≤p) (hpq : p<q)
    (hband : 4*q<p*(q-11)) :
    HasChromaticIndex (extendedPetersen (oddFoldedLengths k)) (2*k+1) := by
  have hbig : 25≤p*q := Nat.mul_le_mul hp5 (by omega : 5≤q)
  exact matching_default_chromaticIndex k (by omega) _ (signed_semiprime_parity_matching k p q hn hp hq hp5 hpq hband)

theorem signed_semiprime_mod_four_odd_partition_chromaticIndex (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5≤p) (hpq : p<q)
    (hband : 4*q<p*(q-11)) (hmod : (p*q)%4=1) :
    ∃ k : ℕ, 2≤k ∧ 4*k+1=p*q ∧
      HasChromaticIndex
        (extendedPetersen ((positiveLengths (4*k+1)).filter (fun a => a.val%2=1)))
        (2*k+1) := by
  let k := (p*q)/4
  have hbig : 25≤p*q := Nat.mul_le_mul hp5 (by omega : 5≤q)
  have hm := Nat.mod_add_div (p*q) 4
  have hn : 4*k+1=p*q := by dsimp [k]; omega
  exact ⟨k,by dsimp [k]; omega,hn,signed_semiprime_default_chromaticIndex k p q hn hp hq hp5 hpq hband⟩

theorem signed_semiprime_large_q_band (p q : ℕ) (hp5 : 5≤p) (hq56 : 56≤q) :
    4*q<p*(q-11) := by
  have h := Nat.mul_le_mul_right (q-11) hp5
  omega

#print axioms signed_semiprime_parity_matching
#print axioms signed_semiprime_default_chromaticIndex
#print axioms signed_semiprime_mod_four_odd_partition_chromaticIndex
#print axioms signed_semiprime_large_q_band
end CompositeSignedSemiprimeEPG
