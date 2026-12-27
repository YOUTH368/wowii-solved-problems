import TotientEPG
import CompositeIntegerRainbow
import IntegerRainbowKey

namespace TotientIntegerRainbow
open Set EPGHole EPGOrbit EPGGraph OddEPG EPGGeneral CompositePairCycles CompositeFourPrimeEPG CompositeIntegerRainbow CompositeUnitNormalize TotientEPG

theorem integer_totient_rainbow_factors (k : ℕ) (hk : 0<k)
    (ht : 3*k+k%2≤(4*k+1).totient)
    (oneunit : OneUnitAt k) (length : Bool → ℤ → ℤ) (label : ℤ → ℤ)
    (hR : ∀ q : ℤ, 0≤q → q<2*(k:ℤ) → 0≤label q ∧ label q<4*(k:ℤ)+1)
    (hI : ∀ q r : ℤ, 0≤q → q<r → r<2*(k:ℤ) → label q ≠ label r)
    (hlen : ∀ b j, 0≤j → j<(k:ℤ) → length b j ∈ Icc 1 (2*(k:ℤ)))
    (hinj : ∀ b c j l, 0≤j → j<(k:ℤ) → 0≤l → l<(k:ℤ) →
      length b j = length c l → b=c ∧ j=l)
    (hsurj : ∀ a∈Icc 1 (2*(k:ℤ)), ∃ b j, 0≤j ∧ j<(k:ℤ) ∧ length b j=a)
    (hleft : ∀ j, 0≤j → j<(k:ℤ) →
      cyclicDist k (label (2*j)) (label (2*j+1)) = length false j)
    (hright : ∀ j, 0≤j → j<(k:ℤ) →
      cyclicDist k (label (2*j+1)) (closeLabel k label (2*j+2)) = length true j) :
    HasFactors (extendedPetersen (slotLengthSet (compositeIntSlotDiff k length false))) (2*k+1) := by
  classical
  have : NeZero (4*k+1) := ⟨by omega⟩
  have hob (i : Fin k) : (i.val:ℤ)<(k:ℤ) := by exact_mod_cast i.isLt
  have hnon (i : Fin k) : 0≤(i.val:ℤ) := by positivity
  refine totient_rainbow_factors k hk ht oneunit (compositeIntSlotDiff k length) ?_ ?_ ?_
    (zLabel k label) (zLabel_injective label hR hI) ?_
  · rintro ⟨b,i⟩ ⟨c,j⟩ he
    have hh := intLength_cast_inj (hlen b i.val (hnon i) (hob i))
      (hlen c j.val (hnon j) (hob j)) he
    obtain ⟨hb,hj⟩ := hinj b c i.val j.val (hnon i) (hob i) (hnon j) (hob j) hh
    exact Prod.ext hb (Fin.ext (by exact_mod_cast hj))
  · intro b i
    exact intLength_mem_pos (hlen b i.val (hnon i) (hob i))
  · intro a ha
    have hval := (mem_positiveLengths_iff a).mp ha
    have hb : (a.val:ℤ)∈Icc 1 (2*(k:ℤ)) := ⟨by omega,by omega⟩
    obtain ⟨b,j,hj0,hj1,he⟩ := hsurj _ hb
    let i : Fin k := ⟨j.toNat,by omega⟩
    refine ⟨b,i,?_⟩
    change ((length b (i.val:ℤ)):ZMod (4*k+1)) = a
    have hij : (i.val:ℤ)=j := by dsimp [i]; omega
    rw [hij,he,Int.cast_natCast,ZMod.natCast_zmod_val]
  · intro b i
    cases b
    · exact zLabel_left_orbit label i _ (hleft i.val (hnon i) (hob i))
    · exact zLabel_right_orbit label i _ (hright i.val (hnon i) (hob i))

#print axioms integer_totient_rainbow_factors
end TotientIntegerRainbow
