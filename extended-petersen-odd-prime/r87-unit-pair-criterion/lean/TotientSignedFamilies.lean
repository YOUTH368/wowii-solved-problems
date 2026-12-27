import TotientIntegerRainbow
import CompositeSignedFamilies
import OddEPGWideFamily
import EvenEPGDependentActual

namespace TotientSignedFamilies
open Set EPGHole EPGOrbit EPGGraph OddEPG EPGGeneral EvenEPG
open CompositePairCycles CompositeFourPrimeEPG CompositeIntegerRainbow CompositeSignedFamilies CompositeUnitNormalize TotientEPG TotientIntegerRainbow

/-- Composite counterpart of rainbow_key_factors, using the same literal
side length set and exact modular alternating key. -/
theorem rainbow_order_totient_factors (k : ℕ) (hk : 0<k)
    (ht : 3*k+k%2≤(4*k+1).totient)
    (oneunit : OneUnitAt k)
    (order : ℤ → ℤ) (sw : ℤ → Bool)
    (ord : BijOn order (Icc 1 (k:ℤ)) (Icc 1 (k:ℤ)))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (h : ∀ b i, s((pairForSide f b i).1,(pairForSide f b i).2) ∈
      edgeOrbit (slotDiff k order sw b i)) :
    HasFactors (extendedPetersen (sideDiffs k order sw false)) (2*k+1) := by
  change HasFactors (extendedPetersen (slotLengthSet (slotDiff k order sw false))) (2*k+1)
  exact totient_rainbow_factors k hk ht oneunit (slotDiff k order sw)
    (slotDiff_inj sw ord) (OddEPG.slotDiff_mem sw ord) (slotDiff_surj sw ord) f hf h

/-- The explicit wide odd swap family, now for the exact universal one-unit supply threshold,
conditional on the restricted one-unit Hamilton interface. -/
theorem odd_totient_prescribed_factors (k : ℕ) (sw : ℤ → Bool)
    (hk : 3 ≤ k) (hodd : k%2=1)
    (ht : 3*k+k%2≤(4*k+1).totient)
    (oneunit : OneUnitAt k)
    (hS : ∀ i, sw i=true → oddAllowed k i) :
    HasFactors (extendedPetersen (prescribedLengths k sw)) (2*k+1) := by
  by_cases h3 : k%4=3
  · let r : ℤ := 3*((k:ℤ)+1)/4
    have hm : (k:ℤ)%4=3 := by exact_mod_cast h3
    have hr : 4*r=3*((k:ℤ)+1) := by dsimp [r]; omega
    have hk' : 3 ≤ (k:ℤ) := by exact_mod_cast hk
    have hA : ∀ i, sw i=true → aAllowed k r i := by
      intro i hi
      simpa only [oddAllowed,if_pos h3,r] using hS i hi
    obtain ⟨hW,hsp⟩ := aAllowed_wide k r sw hA
    rw [←sideDiffs_eq_prescribed sw (aPairIndex_bij hk' hr)]
    apply rainbow_order_totient_factors k (by omega) ht oneunit
      (aPairIndex k r) sw (aPairIndex_bij hk' hr)
      (zLabel k (aLabel k r sw)) (aZLabel_injective k r sw hk' hr hW)
    intro b i
    have h := a_key_slot_orbit k r sw hk' hr hW hsp b i
    cases b <;> exact h
  · have h1 : k%4=1 := by omega
    let r : ℤ := (3*(k:ℤ)+1)/4
    have hm : (k:ℤ)%4=1 := by exact_mod_cast h1
    have hr : 4*r=3*(k:ℤ)+1 := by dsimp [r]; omega
    have hk' : 5 ≤ (k:ℤ) := by omega
    have hB : ∀ i, sw i=true → bAllowed k r i := by
      intro i hi
      simpa only [oddAllowed,if_neg h3,r] using hS i hi
    obtain ⟨hW,h1',hr'⟩ := bAllowed_wide k r sw hB
    rw [←sideDiffs_eq_prescribed sw (bPairIndex_bij hk' hr)]
    apply rainbow_order_totient_factors k (by omega) ht oneunit
      (bPairIndex k r) sw (bPairIndex_bij hk' hr)
      (zLabel k (bLabel k r sw)) (bZLabel_injective k r sw hk' hr hW)
    intro b i
    have h := b_key_slot_orbit k r sw hk' hr hW h1' hr' b i
    cases b <;> exact h

theorem odd_totient_prescribed_chromaticIndex (k : ℕ) (sw : ℤ → Bool)
    (hk : 3 ≤ k) (hodd : k%2=1)
    (ht : 3*k+k%2≤(4*k+1).totient)
    (oneunit : OneUnitAt k)
    (hS : ∀ i, sw i=true → oddAllowed k i) :
    HasChromaticIndex (extendedPetersen (prescribedLengths k sw)) (2*k+1) := by
  classical
  exact hasFactors_chromaticIndex _
    (odd_totient_prescribed_factors k sw hk hodd ht oneunit hS)

theorem even_totient_independent_factors (h : ℕ) (sw : ℤ → Bool) (hh : 1≤h)
    (ht : 3*(2*h)+(2*h)%2≤(4*(2*h)+1).totient)
    (oneunit : OneUnitAt (2*h))
    (ha : admissible h sw) :
    HasFactors (extendedPetersen (compositeEvenLengths h sw)) (2*(2*h)+1) := by
  have hh' : 1≤(h:ℤ) := by exact_mod_cast hh
  apply integer_totient_rainbow_factors (2*h) (by omega) ht oneunit (slotInt h sw) (label h sw)
  · intro q hq hu
    push_cast at hu ⊢
    obtain ⟨h1,h2⟩ := label_range hh' ha hq (by omega)
    exact ⟨h1,by omega⟩
  · intro q r hq hqr hru he
    push_cast at hru
    exact (ne_of_lt hqr) (label_inj hh' ha hq (by omega) (by omega) (by omega) he)
  · intro b j hj hu
    push_cast at hu ⊢
    obtain ⟨h1,h2⟩ := slotInt_bounds sw b hh' hj hu
    exact ⟨h1,by omega⟩
  · intro b c j l hj hju hl hlu he
    push_cast at hju hlu
    exact slotInt_inj sw b c hh' hj hju hl hlu he
  · intro a ha'
    have h1 := ha'.1
    have h2 := ha'.2
    push_cast at h2 ⊢
    exact slotInt_surj sw hh' h1 (by omega)
  · intro j hj hu
    push_cast at hu ⊢
    exact left_cyclic_length hh' ha hj hu
  · intro j hj hu
    push_cast at hu ⊢
    exact right_cyclic_length hh' ha hj hu

theorem even_totient_independent_chromaticIndex (h : ℕ) (sw : ℤ → Bool) (hh : 1≤h)
    (ht : 3*(2*h)+(2*h)%2≤(4*(2*h)+1).totient)
    (oneunit : OneUnitAt (2*h))
    (ha : admissible h sw) :
    HasChromaticIndex (extendedPetersen (compositeEvenLengths h sw)) (2*(2*h)+1) := by
  classical
  exact hasFactors_chromaticIndex _ (even_totient_independent_factors h sw hh ht oneunit ha)

theorem even_totient_dependent_factors (h : ℕ) (sw : ℤ → Bool) (hh : 1≤h)
    (ht : 3*(2*h)+(2*h)%2≤(4*(2*h)+1).totient)
    (oneunit : OneUnitAt (2*h))
    (ha : admissibleDependent h sw) :
    HasFactors (extendedPetersen (compositeEvenLengths h sw)) (2*(2*h)+1) := by
  have hh' : 1≤(h:ℤ) := by exact_mod_cast hh
  apply integer_totient_rainbow_factors (2*h) (by omega) ht oneunit (slotInt h sw) (label h sw)
  · intro q hq hu
    push_cast at hu ⊢
    obtain ⟨h1,h2⟩ := label_range_dep hh' ha hq (by omega)
    exact ⟨h1,by omega⟩
  · intro q r hq hqr hru he
    push_cast at hru
    exact (ne_of_lt hqr) (label_inj_dep hh' ha hq (by omega) (by omega) (by omega) he)
  · intro b j hj hu
    push_cast at hu ⊢
    obtain ⟨h1,h2⟩ := slotInt_bounds sw b hh' hj hu
    exact ⟨h1,by omega⟩
  · intro b c j l hj hju hl hlu he
    push_cast at hju hlu
    exact slotInt_inj sw b c hh' hj hju hl hlu he
  · intro a ha'
    have h1 := ha'.1
    have h2 := ha'.2
    push_cast at h2 ⊢
    exact slotInt_surj sw hh' h1 (by omega)
  · intro j hj hu
    push_cast at hu ⊢
    exact left_cyclic_length_dep hh' ha hj hu
  · intro j hj hu
    push_cast at hu ⊢
    exact right_cyclic_length_dep hh' ha hj hu

theorem even_totient_dependent_chromaticIndex (h : ℕ) (sw : ℤ → Bool) (hh : 1≤h)
    (ht : 3*(2*h)+(2*h)%2≤(4*(2*h)+1).totient)
    (oneunit : OneUnitAt (2*h))
    (ha : admissibleDependent h sw) :
    HasChromaticIndex (extendedPetersen (compositeEvenLengths h sw)) (2*(2*h)+1) := by
  classical
  exact hasFactors_chromaticIndex _ (even_totient_dependent_factors h sw hh ht oneunit ha)

#print axioms rainbow_order_totient_factors
#print axioms odd_totient_prescribed_factors
#print axioms odd_totient_prescribed_chromaticIndex
#print axioms even_totient_independent_factors
#print axioms even_totient_independent_chromaticIndex
#print axioms even_totient_dependent_factors
#print axioms even_totient_dependent_chromaticIndex

end TotientSignedFamilies
