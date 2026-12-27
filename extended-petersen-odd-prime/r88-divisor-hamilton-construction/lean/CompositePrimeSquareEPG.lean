/- SPDX-License-Identifier: MIT -/
import CompositeDefaultEvenKey
import SquareEPG

namespace CompositePrimeSquareEPG
open Finset EPGHole EPGOrbit EPGGraph EPGGeneral OddEPG CompositeDefaultEvenKey CompositeKeyedLayer SquareEPG

theorem prime_square_even_parameter (p : ℕ) (hp : p.Prime) (hp3 : 3≤p) :
    ∃ h : ℕ, 1≤h ∧ 4*(2*h)+1=p*p := by
  obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega)
  have ht1 : 1≤t := by omega
  let h := t*(t+1)/2
  have hmod : (t*(t+1))%2=0 := by
    rw [Nat.mul_mod]
    by_cases he : t%2=0
    · simp [he]
    · have ho : t%2=1 := by omega
      have he' : (t+1)%2=0 := by omega
      simp [ho,he']
  have htwice : 2*h=t*(t+1) := by
    dsimp [h]
    have hm := Nat.mod_add_div (t*(t+1)) 2
    omega
  have hbig : 2≤t*(t+1) := by
    calc
      2=1*2 := by decide
      _≤t*(t+1) := Nat.mul_le_mul ht1 (by omega)
  refine ⟨h,by omega,?_⟩
  rw [htwice,ht]
  ring

theorem prime_square_default_closed (h p : ℕ) (hh : 1≤h)
    (hn : 4*(2*h)+1=p*p) (hp : p.Prime) (hp3 : 3≤p) :
    ∀ b i, ¬ (4*(2*h)+1).Coprime (defaultEvenDiff h b i).val →
      ∃ j, (defaultEvenDiff h b j).val=(defaultEvenDiff h b i).val/p := by
  intro b i hnu
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  apply defaultEven_division_closed h hh p hp.pos hodd b i
  by_contra hnd
  have hc := hp.coprime_iff_not_dvd.mpr hnd
  have hc' : (p*p).Coprime (defaultEvenDiff h b i).val := by
    rw [←Nat.pow_two,Nat.coprime_pow_left_iff (by decide : 0<2)]
    exact hc
  rw [←hn] at hc'
  exact hnu hc'

theorem square_default_even_chromaticIndex (h p : ℕ) (hh : 1≤h)
    (hn : 4*(2*h)+1=p*p) (hp : p.Prime) (hp3 : 3≤p) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (defaultEvenDiff h false))) (2*(2*h)+1) := by
  classical
  exact square_rainbow_chromaticIndex (2*h) p (by omega) hn hp hp3
    (defaultEvenDiff h) (prime_square_default_closed h p hh hn hp hp3)
    (defaultEvenDiff_injective h hh) (defaultEvenDiff_positive h hh)
    (defaultEvenDiff_surj h hh) (defaultEvenLabel h)
    (defaultEvenLabel_injective h hh) (defaultEven_key h hh)

/-- Unswapped default partition is precisely the odd positive folded lengths. -/
theorem square_default_odd_lengths (h : ℕ) (hh : 1≤h) :
    slotLengthSet (defaultEvenDiff h false) =
      (positiveLengths (4*(2*h)+1)).filter (fun a => a.val%2=1) := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨defaultEvenDiff_positive h hh false i,
      by simpa using defaultEvenDiff_parity h hh false i⟩
  · intro ha
    obtain ⟨ha,hpar⟩ := mem_filter.mp ha
    obtain ⟨b,i,rfl⟩ := defaultEvenDiff_surj h hh a ha
    cases b
    · exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    · have hp := defaultEvenDiff_parity h hh true i
      simp at hp
      omega

theorem square_odd_partition_chromaticIndex (p : ℕ) (hp : p.Prime) (hp3 : 3≤p) :
    ∃ h : ℕ, 1≤h ∧ 4*(2*h)+1=p*p ∧
      HasChromaticIndex
        (extendedPetersen ((positiveLengths (4*(2*h)+1)).filter (fun a => a.val%2=1)))
        (2*(2*h)+1) := by
  obtain ⟨h,hh,hn⟩ := prime_square_even_parameter p hp hp3
  refine ⟨h,hh,hn,?_⟩
  rw [←square_default_odd_lengths h hh]
  exact square_default_even_chromaticIndex h p hh hn hp hp3

#print axioms prime_square_even_parameter
#print axioms prime_square_default_closed
#print axioms square_default_even_chromaticIndex
#print axioms square_default_odd_lengths
#print axioms square_odd_partition_chromaticIndex

end CompositePrimeSquareEPG
