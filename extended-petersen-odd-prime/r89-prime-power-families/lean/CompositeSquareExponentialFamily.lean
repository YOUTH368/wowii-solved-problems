/- SPDX-License-Identifier: MIT -/
import CompositeSafeSwapCount
import CompositeSquareSafeIndices

namespace CompositeSquareExponentialFamily
open Finset EPGHole EPGOrbit EPGGraph EPGGeneral
open CompositePrimeSquareEPG CompositeSafeSwapCount CompositeSquareSafeIndices

theorem explicit_safe_indices (h p : ℕ) (hn : 4*(2*h)+1=p*p)
    (hp : p.Prime) (hp100 : 100≤p) :
    ∀ a∈safePairIndices p, SafeFirstBlock h p a := by
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hn' : 8*h+1=p*p := by omega
  intro a ha
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := safe_indices_sound p h hp100 hodd hn' a ha
  exact ⟨h1,h2,h3,h5,h4,h6⟩

/-- For every sufficiently large odd prime p, an explicit family of
exactly 2^((p/100)*(p/2)) distinct literal connection sets at n=p²;
all associated EPGs have chromatic index their regular degree. -/
theorem square_explicit_exponential_family (p : ℕ) (hp : p.Prime) (hp100 : 100≤p) :
    ∃ h : ℕ, 1≤h ∧ 4*(2*h)+1=p*p ∧
      ∃ F : Finset (Finset (ZMod (4*(2*h)+1))),
        F.card=2^((p/100)*(p/2)) ∧
        ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  obtain ⟨h,hh,hn⟩ := prime_square_even_parameter p hp (by omega)
  let U := safePairIndices p
  have hU := explicit_safe_indices h p hn hp hp100
  refine ⟨h,hh,hn,safeFamily h U,?_,?_⟩
  · rw [safeFamily_card h U hh (fun a ha => ⟨by have := (hU a ha).1; omega,
      (hU a ha).2.1⟩)]
    rw [show U.card=(p/100)*(p/2) from card_safe_indices p hp100]
  · exact safeFamily_chromaticIndex h p hh hn hp (by omega) U hU

#print axioms explicit_safe_indices
#print axioms square_explicit_exponential_family
end CompositeSquareExponentialFamily
