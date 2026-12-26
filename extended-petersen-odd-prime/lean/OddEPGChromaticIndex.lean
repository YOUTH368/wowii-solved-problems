/- SPDX-License-Identifier: MIT -/
import OddEPGWideFamily
import GraphFactorColor
set_option warningAsError true
namespace OddEPG
open EPGHole EPGGraph

variable (k : ℕ) [Fact (4*k+1).Prime]

/-- For the explicitly prescribed wider family, the literal graph has proper
edge coloring with 2k+1 colors and no smaller proper edge coloring.
Together with one-factorizability, this is the Class-1 conclusion. -/
theorem odd_prime_prescribed_chromaticIndex (sw : ℤ → Bool)
    (hk : 3 ≤ k) (hodd : k%2=1)
    (hS : ∀ i, sw i=true → oddAllowed k i) :
    HasChromaticIndex (extendedPetersen (prescribedLengths k sw)) (2*k+1) := by
  classical
  exact hasFactors_chromaticIndex _
    (odd_prime_prescribed_factors k sw hk hodd hS)

theorem odd_prime_odd_lengths_chromaticIndex (hk : 3 ≤ k) (hodd : k%2=1) :
    HasChromaticIndex (extendedPetersen
      ((Finset.Icc (1:ℤ) (k:ℤ)).image (fun i : ℤ => ((2*i-1:ℤ) : ZMod (4*k+1))))) (2*k+1) := by
  classical
  exact hasFactors_chromaticIndex _ (odd_prime_odd_lengths_factors k hk hodd)

#print axioms odd_prime_prescribed_chromaticIndex
#print axioms odd_prime_odd_lengths_chromaticIndex
end OddEPG
