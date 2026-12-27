/- SPDX-License-Identifier: MIT -/
import CompositeThreeSemiprimePartner
import CompositeThreePrimeDefault21
import CompositeAllSignedSemiprimeDefault
import CompositeDivisorPair

namespace CompositeThreeSemiprimeEPG
open Finset EPGHole EPGOrbit EPGGraph EPGGeneral CompositeUnitNormalize
open CompositeDivisorPair CompositeThreeSemiprimePartner CompositeParityMatchingEPG
open CompositeAllSignedSemiprimeDefault
abbrev G (k : ℕ) := ZMod (4*k+1)

/-- The only new cycle decomposition required for the three-prime case:
a positive folded multiple of three, normalized against the unit 1. -/
def ThreeRowAt (k q : ℕ) : Prop :=
  ∀ c : ℕ, 0 < c → 2*c < q → q.Coprime c →
    PairDecomp k ((3*c:ℕ):G k) 1

theorem three_folded_nonunit_pair (k q a : ℕ) (hn : 4*k+1=3*q)
    (hq : q.Prime) (hq7 : 7≤q) (hrow : ThreeRowAt k q)
    (ha : a∈Icc 1 (2*k)) (hnu : ¬(4*k+1).Coprime a) :
    PairDecomp k (a:G k) 1 := by
  have ha' := mem_Icc.mp ha
  by_cases h3 : 3∣a
  · obtain ⟨c,hc⟩ := h3
    have hc0 : 0<c := by omega
    have hcq : 2*c<q := by omega
    have hcop : q.Coprime c := hq.coprime_iff_not_dvd.mpr
      (fun hd => (not_le_of_gt (show c<q by omega)) (Nat.le_of_dvd hc0 hd))
    rw [hc]
    exact hrow c hc0 hcq hcop
  · rw [three_nonunit_q_eq k q a hn hq ha hnu h3]
    exact divisor_pair_decomposition_auto k q 3 (by omega) (by omega) (by decide)

theorem three_normalized_nonunit (k q : ℕ) (hn : 4*k+1=3*q)
    (hq : q.Prime) (hq7 : 7≤q) (hrow : ThreeRowAt k q) :
    NormalizedNonunitAt k := by
  intro a ha hnu
  have hv0 : 0<a.val := by
    by_contra! h
    exact ha ((ZMod.val_eq_zero _).mp (by omega))
  have hv := a.val_lt
  have hnc : ¬(4*k+1).Coprime a.val := by
    intro hc
    exact hnu (by simpa only [ZMod.natCast_zmod_val] using
      (ZMod.isUnit_iff_coprime a.val (4*k+1)).mpr hc.symm)
  by_cases hfold : a.val≤2*k
  · simpa only [ZMod.natCast_zmod_val] using
      three_folded_nonunit_pair k q a.val hn hq hq7 hrow (mem_Icc.mpr ⟨by omega,hfold⟩) hnc
  · let : NeZero a := ⟨ha⟩
    have hnval : (-a).val=4*k+1-a.val := ZMod.val_neg_of_ne_zero a
    have hneg : ¬IsUnit (-a) := by simpa only [IsUnit.neg_iff] using hnu
    have hnc' : ¬(4*k+1).Coprime (-a).val := by
      intro hc
      exact hneg (by simpa only [ZMod.natCast_zmod_val] using
        (ZMod.isUnit_iff_coprime (-a).val (4*k+1)).mpr hc.symm)
    apply pair_neg_left
    simpa only [ZMod.natCast_zmod_val] using
      three_folded_nonunit_pair k q (-a).val hn hq hq7 hrow (mem_Icc.mpr ⟨by omega,by omega⟩) hnc'

theorem three_parity_matching (k q : ℕ) (hn : 4*k+1=3*q)
    (hq : q.Prime) (hq11 : 11≤q) (hrow : ThreeRowAt k q) :
    ParityMatching k (threeSemiprimePartner q) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha hnu
    obtain ⟨hb,_,hp⟩ := threeSemiprimePartner_spec k q a hn hq hq11 ha hnu
    exact ⟨hb,hp⟩
  · intro a ha hnu
    exact (threeSemiprimePartner_spec k q a hn hq hq11 ha hnu).2.1
  · intro a ha b hb hna hnb he
    exact threeSemiprimePartner_injOn k q hn hq hq11 ⟨ha,hna⟩ ⟨hb,hnb⟩ he
  · intro a ha hnu
    let b := threeSemiprimePartner q a
    obtain ⟨hb,hcu,_⟩ := threeSemiprimePartner_spec k q a hn hq hq11 ha hnu
    have ha' := mem_Icc.mp ha
    have hb' := mem_Icc.mp hb
    have hvalA : (a:G k).val=a := ZMod.val_natCast_of_lt (by omega)
    have hvalB : (b:G k).val=b := ZMod.val_natCast_of_lt (by omega)
    have hposA : (a:G k)∈positiveLengths (4*k+1) := (mem_positiveLengths_iff _).mpr
      (by rw [hvalA]; constructor <;> omega)
    have hposB : (b:G k)∈positiveLengths (4*k+1) := (mem_positiveLengths_iff _).mpr
      (by rw [hvalB]; constructor <;> omega)
    have hbu : IsUnit (b:G k) := (ZMod.isUnit_iff_coprime b (4*k+1)).mpr hcu.symm
    have hau : ¬IsUnit (a:G k) := fun hu => hnu ((ZMod.isUnit_iff_coprime a (4*k+1)).mp hu).symm
    have hne : (a:G k)≠(b:G k) := fun he => hau (he ▸ hbu)
    have hop : (a:G k)≠-(b:G k) := fun he => positiveLengths_noOpposite _ hposB (he ▸ hposA)
    apply one_unit_from_normalized (three_normalized_nonunit k q hn hq (by omega) hrow)
    · intro he
      have hv := congrArg ZMod.val he
      rw [hvalA,ZMod.val_zero] at hv
      omega
    · intro he
      have hv := congrArg ZMod.val he
      rw [hvalB,ZMod.val_zero] at hv
      omega
    · exact hne
    · exact hop
    · exact Or.inr hbu

theorem three_semiprime_default_from_rows (k q : ℕ) (hn : 4*k+1=3*q)
    (hq : q.Prime) (hq3 : 3<q) (hrow : ThreeRowAt k q) :
    HasChromaticIndex (extendedPetersen (oddFoldedLengths k)) (2*k+1) := by
  by_cases hq11 : 11≤q
  · exact matching_default_chromaticIndex k (by omega) _
      (three_parity_matching k q hn hq hq11 hrow)
  · have hqeq : q=7 := by
      interval_cases q <;> omega
    have hk : k=5 := by omega
    subst k
    exact CompositeThreePrimeDefault21.default21_chromaticIndex

theorem all_semiprime_default_from_rows (k p q : ℕ) (hn : 4*k+1=p*q)
    (hp : p.Prime) (hq : q.Prime) (hp3 : 3≤p) (hpq : p<q)
    (hrow : p=3 → ThreeRowAt k q) :
    HasChromaticIndex (extendedPetersen (oddFoldedLengths k)) (2*k+1) := by
  by_cases hp5 : 5≤p
  · exact all_signed_semiprime_default k p q hn hp hq hp5 hpq
  · have hp' : p=3 := by interval_cases p <;> omega
    have hh := hrow hp'
    subst p
    exact three_semiprime_default_from_rows k q hn hq hpq hh

#print axioms three_folded_nonunit_pair
#print axioms three_normalized_nonunit
#print axioms three_parity_matching
#print axioms three_semiprime_default_from_rows
#print axioms all_semiprime_default_from_rows
end CompositeThreeSemiprimeEPG
