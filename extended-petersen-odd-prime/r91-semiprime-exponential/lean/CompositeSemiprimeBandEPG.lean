/- SPDX-License-Identifier: MIT -/
import CompositeParityMatchingEPG
import CompositeSemiprimeBand

namespace CompositeSemiprimeBandEPG
open Finset EPGHole EPGOrbit EPGGraph EPGGeneral
open CompositeParityMatchingEPG CompositeSemiprimePartner CompositePowerPairBridge

theorem semiprime_band_parity_matching (k p q : ℕ) (hn : 4*k+1=p*q)
    (hp : p.Prime) (hq : q.Prime) (hp7 : 7≤p) (hpq : p<q) (hband : 5*q<p*(q-11)) :
    ParityMatching k (semiprimePartner p q) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha hnu
    obtain ⟨hb,_,hpar,_⟩ := CompositeSemiprimeBand.semiprimePartner_spec k p q a hn hp hq hp7 hpq hband ha hnu
    exact ⟨hb,hpar⟩
  · intro a ha hnu
    exact (CompositeSemiprimeBand.semiprimePartner_spec k p q a hn hp hq hp7 hpq hband ha hnu).2.1
  · intro a ha b hb hna hnb he
    exact CompositeSemiprimeBand.semiprimePartner_injOn k p q hn hp hq hp7 hpq hband ⟨ha,hna⟩ ⟨hb,hnb⟩ he
  · intro a ha hnu
    obtain ⟨_,hu,_,A,M,j,hA,hM,hn',he⟩ := CompositeSemiprimeBand.semiprimePartner_spec k p q a hn hp hq hp7 hpq hband ha hnu
    exact divisor_congruent_pair k a (semiprimePartner p q a) A M j hn' hA hM hu he

/-- The default odd/even positive folded partition is class 1 at every
semiprime modulus n=pq=4k+1 with distinct primes 7≤p<q satisfying the explicit separating-band inequality. No external
Hamilton decomposition or rainbow key premise remains. -/
theorem semiprime_band_default_chromaticIndex (k p q : ℕ) (hn : 4*k+1=p*q)
    (hp : p.Prime) (hq : q.Prime) (hp7 : 7≤p) (hpq : p<q) (hband : 5*q<p*(q-11)) :
    HasChromaticIndex (extendedPetersen (oddFoldedLengths k)) (2*k+1) := by
  have hbig : 49≤p*q := Nat.mul_le_mul hp7 (by omega : 7≤q)
  exact matching_default_chromaticIndex k (by omega) _ (semiprime_band_parity_matching k p q hn hp hq hp7 hpq hband)

/-- Every pair satisfying the separating-band inequality in the same
residue class modulo four gives an actual literal odd/even EPG family. -/
theorem semiprime_band_mod_four_odd_partition_chromaticIndex (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hp7 : 7≤p) (hpq : p<q) (hband : 5*q<p*(q-11)) (hmod : (p*q)%4=1) :
    ∃ k : ℕ, 2≤k ∧ 4*k+1=p*q ∧
      HasChromaticIndex
        (extendedPetersen ((positiveLengths (4*k+1)).filter (fun a => a.val%2=1)))
        (2*k+1) := by
  let k := (p*q)/4
  have hbig : 49≤p*q := Nat.mul_le_mul hp7 (by omega : 7≤q)
  have hm := Nat.mod_add_div (p*q) 4
  have hn : 4*k+1=p*q := by dsimp [k]; omega
  exact ⟨k,by dsimp [k]; omega,hn,semiprime_band_default_chromaticIndex k p q hn hp hq hp7 hpq hband⟩

/-- For large q the simple band inequality is automatic for p≥7. -/
theorem semiprime_large_q_band (p q : ℕ) (hp7 : 7≤p) (hq200 : 200≤q) :
    5*q<p*(q-11) := by
  have h := Nat.mul_le_mul_right (q-11) hp7
  omega

#print axioms semiprime_band_parity_matching
#print axioms semiprime_band_default_chromaticIndex
#print axioms semiprime_band_mod_four_odd_partition_chromaticIndex
#print axioms semiprime_large_q_band
end CompositeSemiprimeBandEPG
