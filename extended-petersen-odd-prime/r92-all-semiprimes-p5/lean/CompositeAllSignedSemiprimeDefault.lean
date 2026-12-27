/- SPDX-License-Identifier: MIT -/
import CompositeSignedSemiprimeEPG

namespace CompositeAllSignedSemiprimeDefault
open Finset EPGHole EPGOrbit EPGGraph EPGGeneral
open CompositeSignedSemiprimePartner CompositeSignedSemiprimeEPG
open CompositeSignedDivisorPair CompositeParityMatchingEPG

/-- The fallback partner differs only at the single overlapping small case
n=65: a=13 is assigned to 11 rather than 21. -/
def smallSignedPartner (p q a : ℕ) : ℕ :=
  if p=5 ∧ q=13 ∧ a=13 then 11 else signedSemiprimePartner p q a

def smallNonunits (k : ℕ) : Finset ℕ :=
  (Icc 1 (2*k)).filter (fun a=>¬(4*k+1).Coprime a)

def smallCert (k p q : ℕ) : Prop :=
  let S := smallNonunits k
  let P := smallSignedPartner p q
  (S.image P).card=S.card ∧
  ∀ a∈S, let b:=P a; let A:= if p∣a then p else q
    b∈Icc 1 (2*k) ∧ (4*k+1).Coprime b ∧ b%2=a%2 ∧
      ((A*b)%(4*k+1)=a ∨ (A*b+a)%(4*k+1)=0)

instance (k p q : ℕ) : Decidable (smallCert k p q) := by
  unfold smallCert
  infer_instance

/-- Finite certificate implies actual parity matching via existing
signed divisor-pair decomposition, not via a finite graph-coloring oracle. -/
theorem smallCert_parity_matching (k p q : ℕ) (hn : 4*k+1=p*q)
    (hp3 : 3≤p) (hq3 : 3≤q) (hc : smallCert k p q) :
    ParityMatching k (smallSignedPartner p q) := by
  let S := smallNonunits k
  let P := smallSignedPartner p q
  have hmem (a : ℕ) (ha : a∈Icc 1 (2*k)) (hnu : ¬(4*k+1).Coprime a) : a∈S :=
    mem_filter.mpr ⟨ha,hnu⟩
  have hcI : Set.InjOn P (S:Set ℕ) := card_image_iff.mp hc.1
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha hnu
    obtain ⟨hb,_,hpar,_⟩ := hc.2 a (hmem a ha hnu)
    exact ⟨hb,hpar⟩
  · intro a ha hnu
    exact (hc.2 a (hmem a ha hnu)).2.1
  · intro a ha b hb hna hnb he
    exact hcI (hmem a ha hna) (hmem b hb hnb) he
  · intro a ha hnu
    let A := if p∣a then p else q
    let M := if p∣a then q else p
    have hA : 3≤A := by dsimp [A]; split <;> assumption
    have hM : 3≤M := by dsimp [M]; split <;> assumption
    have hnAM : 4*k+1=A*M := by
      dsimp [A,M]
      split <;> simp_all [mul_comm]
    obtain ⟨_,hu,_,hcong⟩ := hc.2 a (hmem a ha hnu)
    change (A*P a)%(4*k+1)=a ∨ (A*P a+a)%(4*k+1)=0 at hcong
    rcases hcong with he|he
    · let j := (A*P a)/(4*k+1)
      have hm := Nat.mod_add_div (A*P a) (4*k+1)
      rw [he] at hm
      apply divisor_signed_congruent_pair k a (P a) A M j hnAM hA hM hu
      left
      dsimp [j]
      calc
        A*P a=a+(4*k+1)*(A*P a/(4*k+1)) := hm.symm
        _=a+(A*P a/(4*k+1))*(4*k+1) := by ring
    · obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero he
      exact divisor_signed_congruent_pair k a (P a) A M j hnAM hA hM hu (Or.inr (by simpa [mul_comm] using hj))

set_option maxHeartbeats 10000000 in
theorem smallCert_5_13 : smallCert 16 5 13 := by decide
set_option maxHeartbeats 10000000 in
theorem smallCert_5_17 : smallCert 21 5 17 := by decide
set_option maxHeartbeats 10000000 in
theorem smallCert_5_29 : smallCert 36 5 29 := by decide
set_option maxHeartbeats 10000000 in
theorem smallCert_5_37 : smallCert 46 5 37 := by decide
set_option maxHeartbeats 10000000 in
theorem smallCert_5_41 : smallCert 51 5 41 := by decide
set_option maxHeartbeats 10000000 in
theorem smallCert_5_53 : smallCert 66 5 53 := by decide
set_option maxHeartbeats 10000000 in
theorem smallCert_7_11 : smallCert 19 7 11 := by decide
set_option maxHeartbeats 10000000 in
theorem smallCert_7_19 : smallCert 33 7 19 := by decide
set_option maxHeartbeats 10000000 in
theorem smallCert_7_23 : smallCert 40 7 23 := by decide

theorem semiprime_band_or_small (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5≤p) (hpq : p<q) (hmod : (p*q)%4=1) :
    4*q<p*(q-11) ∨
    (p=5 ∧ (q=13 ∨ q=17 ∨ q=29 ∨ q=37 ∨ q=41 ∨ q=53)) ∨
    (p=7 ∧ (q=11 ∨ q=19 ∨ q=23)) := by
  by_cases hband : 4*q<p*(q-11)
  · exact Or.inl hband
  · right
    have hmodp : p%4=q%4 := by
      have hpodd := hp.eq_two_or_odd.resolve_left (by omega)
      have hqodd := hq.eq_two_or_odd.resolve_left (by omega)
      have hp4 : p%4=1 ∨ p%4=3 := by omega
      have hq4 : q%4=1 ∨ q%4=3 := by omega
      rw [Nat.mul_mod] at hmod
      rcases hp4 with hp4|hp4 <;> rcases hq4 with hq4|hq4 <;> simp_all
    have hgap : p+4≤q := by omega
    have hp13 : p<13 := by
      by_contra! h13
      have hq17 : 17≤q := by omega
      have h := Nat.mul_le_mul_right (q-11) h13
      omega
    interval_cases p <;> norm_num at hp
    · have hq55 : q≤55 := by omega
      left
      refine ⟨rfl,?_⟩
      interval_cases q <;> norm_num at hq <;> norm_num at hmod <;> norm_num
    · have hq25 : q≤25 := by omega
      right
      refine ⟨rfl,?_⟩
      interval_cases q <;> norm_num at hq <;> norm_num at hmod <;> norm_num
    · have hq17 : q≤17 := by omega
      have hbad : q.Prime ∧ (11*q)%4=1 := ⟨hq,hmod⟩
      interval_cases q <;> norm_num at hbad

/-- All distinct prime products 4k+1 with smaller prime at least five:
the band construction covers the infinite domain, nine finite certificate
instances cover exactly the remaining cases. -/
theorem all_signed_semiprime_default (k p q : ℕ) (hn : 4*k+1=p*q)
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5≤p) (hpq : p<q) :
    HasChromaticIndex (extendedPetersen (oddFoldedLengths k)) (2*k+1) := by
  have hmod : (p*q)%4=1 := by omega
  rcases semiprime_band_or_small p q hp hq hp5 hpq hmod with hband | ⟨rfl,hsmall⟩ | ⟨rfl,hsmall⟩
  · exact signed_semiprime_default_chromaticIndex k p q hn hp hq hp5 hpq hband
  · rcases hsmall with rfl|rfl|rfl|rfl|rfl|rfl
    · have hk : k=16 := by omega
      subst k
      exact matching_default_chromaticIndex 16 (by decide) _ (smallCert_parity_matching 16 5 13 hn (by decide) (by decide) smallCert_5_13)
    · have hk : k=21 := by omega
      subst k
      exact matching_default_chromaticIndex 21 (by decide) _ (smallCert_parity_matching 21 5 17 hn (by decide) (by decide) smallCert_5_17)
    · have hk : k=36 := by omega
      subst k
      exact matching_default_chromaticIndex 36 (by decide) _ (smallCert_parity_matching 36 5 29 hn (by decide) (by decide) smallCert_5_29)
    · have hk : k=46 := by omega
      subst k
      exact matching_default_chromaticIndex 46 (by decide) _ (smallCert_parity_matching 46 5 37 hn (by decide) (by decide) smallCert_5_37)
    · have hk : k=51 := by omega
      subst k
      exact matching_default_chromaticIndex 51 (by decide) _ (smallCert_parity_matching 51 5 41 hn (by decide) (by decide) smallCert_5_41)
    · have hk : k=66 := by omega
      subst k
      exact matching_default_chromaticIndex 66 (by decide) _ (smallCert_parity_matching 66 5 53 hn (by decide) (by decide) smallCert_5_53)
  · rcases hsmall with rfl|rfl|rfl
    · have hk : k=19 := by omega
      subst k
      exact matching_default_chromaticIndex 19 (by decide) _ (smallCert_parity_matching 19 7 11 hn (by decide) (by decide) smallCert_7_11)
    · have hk : k=33 := by omega
      subst k
      exact matching_default_chromaticIndex 33 (by decide) _ (smallCert_parity_matching 33 7 19 hn (by decide) (by decide) smallCert_7_19)
    · have hk : k=40 := by omega
      subst k
      exact matching_default_chromaticIndex 40 (by decide) _ (smallCert_parity_matching 40 7 23 hn (by decide) (by decide) smallCert_7_23)

#print axioms smallCert_parity_matching
#print axioms smallCert_5_13
#print axioms smallCert_5_17
#print axioms smallCert_5_29
#print axioms smallCert_5_37
#print axioms smallCert_5_41
#print axioms smallCert_5_53
#print axioms smallCert_7_11
#print axioms smallCert_7_19
#print axioms smallCert_7_23
#print axioms semiprime_band_or_small
#print axioms all_signed_semiprime_default
end CompositeAllSignedSemiprimeDefault
