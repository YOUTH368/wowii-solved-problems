/- SPDX-License-Identifier: MIT -/
import OddDefaultNonTransversal

namespace OddSemiprimeNewFamily
open Finset EPGOrbit EPGGraph EPGHole EPGGeneral OddEPG
open CompositeAbstractKeyedEPG SquareFlipKey SquareFlipGraph SquareFlipSeed OddDefaultFresh OddDefaultFlip OddDefaultNonTransversal

theorem rainbow_left_valid {k : ℕ} [NeZero (2*k)] (f l : Fin (2*k)→ZMod (4*k+1))
    (h : Rainbow f l) : (partitionLeft l).card=k ∧ partitionLeft l⊆positiveLengths (4*k+1) := by
  classical
  constructor
  · unfold partitionLeft slotLengthSet
    rw [card_image_of_injective]
    · simp
    · exact h.2.1.comp (fun i j hij => congrArg Prod.snd ((edgePos_injective k) (a₁:=(false,i)) (a₂:=(false,j)) hij))
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h.2.2.1 _

/-- Every odd compatible semiprime parameter has an actual Class-1
extended Petersen graph whose literal left set is not an adjacent-pair
transversal. The extra family requires no unproved key premise. -/
theorem odd_semiprime_nontransversal (k q : ℕ) (hk : 3≤k) (hodd : k%2=1)
    (hn : 4*k+1=3*q) (hq : q.Prime) (hq7 : 7≤q) :
    ∃ R : Finset (ZMod (4*k+1)), R.card=k ∧ R⊆positiveLengths (4*k+1) ∧ HasFactors (extendedPetersen R) (2*k+1) ∧
      ∃ a : ℤ, a∈Set.Icc 1 (k:ℤ) ∧ ((2*a-1:ℤ):ZMod (4*k+1))∈R ∧
        ((2*a:ℤ):ZMod (4*k+1))∈R := by
  have : NeZero (2*k) := ⟨by omega⟩
  by_cases h : k%4=3
  · let r : ℤ := 3*((k:ℤ)+1)/4
    have h' : (k:ℤ)%4=3 := by exact_mod_cast h
    have hr : 4*r=3*((k:ℤ)+1) := by dsimp [r];omega
    let R := partitionLeft (flipLengths (rawLength k (slotDiff k (aPairIndex k r) noSwitch)) 0)
    have valid := rainbow_left_valid _ _ (flip_rainbow _ _ 0 (default_rainbow_a r hk hr) (zero_flip_free_a r hk hr))
    refine ⟨R,valid.1,valid.2,default_flip_a_factors q hq hq7 hn r hk hr,?_⟩
    exact flip_has_full_adjacent_pair (by omega) _ (aPairIndex_bij (by exact_mod_cast hk) hr)
  · have hk5 : 5≤k := by omega
    have hm : k%4=1 := by omega
    have h' : (k:ℤ)%4=1 := by exact_mod_cast hm
    let r : ℤ := (3*(k:ℤ)+1)/4
    have hr : 4*r=3*(k:ℤ)+1 := by dsimp [r];omega
    let R := partitionLeft (flipLengths (rawLength k (slotDiff k (bPairIndex k r) noSwitch)) 0)
    have valid := rainbow_left_valid _ _ (flip_rainbow _ _ 0 (default_rainbow_b r hk5 hr) (zero_flip_free_b r hk5 hr))
    refine ⟨R,valid.1,valid.2,default_flip_b_factors q hq hq7 hn r hk5 hr,?_⟩
    exact flip_has_full_adjacent_pair (by omega) _ (bPairIndex_bij (by exact_mod_cast hk5) hr)

#print axioms rainbow_left_valid
#print axioms odd_semiprime_nontransversal
end OddSemiprimeNewFamily
