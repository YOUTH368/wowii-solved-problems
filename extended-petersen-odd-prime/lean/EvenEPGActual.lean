/- SPDX-License-Identifier: MIT -/
import IntegerRainbowKey
import EvenEPGSteps
import GraphFactorColor
set_option warningAsError true
namespace EvenEPG
open Set EPGHole EPGOrbit EPGGraph OddEPG EPGGeneral

theorem left_cyclic_length {h j : ℤ} {sw : ℤ → Bool} (hh : 1≤h)
    (ha : admissible h sw) (hj : 0≤j) (hu : j<2*h) :
    cyclicDist (2*h) (label h sw (2*j)) (label h sw (2*j+1)) =
      slotInt h sw false j := by
  have hs := (signed_pair_steps hh ha hj hu).1
  have hx := label_range hh ha (q:=2*j) (by omega) (by omega)
  have hy := label_range hh ha (q:=2*j+1) (by omega) (by omega)
  have hb := (slotInt_bounds sw false hh hj hu).2
  have habs := abs_signedStep sw false hh hj hu
  have hr : 2*|signedStep h sw false j| < 8*h+1 := by omega
  unfold cyclicDist
  rw [show 4*(2*h)+1=8*h+1 by ring]
  exact (stepRep_length (by omega) hx hy hr hs).trans habs

theorem close_eq_next {h j : ℤ} (sw : ℤ → Bool) :
    closeLabel (2*h) (label h sw) (2*j+2) = label h sw (2*nextRank h j) := by
  unfold closeLabel nextRank
  by_cases hc : j=2*h-1
  · rw [if_pos hc,if_pos (show 2*j+2=2*(2*h) by omega)]
    simp
  · rw [if_neg hc,if_neg (show 2*j+2≠2*(2*h) by omega)]
    congr 1
    ring

theorem right_cyclic_length {h j : ℤ} {sw : ℤ → Bool} (hh : 1≤h)
    (ha : admissible h sw) (hj : 0≤j) (hu : j<2*h) :
    cyclicDist (2*h) (label h sw (2*j+1))
      (closeLabel (2*h) (label h sw) (2*j+2)) = slotInt h sw true j := by
  have hs := (signed_pair_steps hh ha hj hu).2
  have hx := label_range hh ha (q:=2*j+1) (by omega) (by omega)
  have hn := nextRank_bounds hh hj hu
  have hy := label_range hh ha (q:=2*nextRank h j) (by omega) (by omega)
  have hb := (slotInt_bounds sw true hh hj hu).2
  have habs := abs_signedStep sw true hh hj hu
  have hr : 2*|signedStep h sw true j| < 8*h+1 := by omega
  rw [close_eq_next]
  unfold cyclicDist
  rw [show 4*(2*h)+1=8*h+1 by ring]
  exact (stepRep_length (by omega) hx hy hr hs).trans habs

variable (h : ℕ) [Fact (4*(2*h)+1).Prime]

/-- The even family connection set, indexed by the actual pair rank, including
the shifted even lengths in the second block. -/
def prescribedEvenLengths (sw : ℤ → Bool) : Finset (ZMod (4*(2*h)+1)) :=
  slotLengthSet (intSlotDiff (2*h) (slotInt h sw) false)

/-- Actual 1-factorization of XP for every positive even parameter k=2h
with prime n=4k+1 and every allowed independent swap pattern. -/
theorem even_prime_prescribed_factors (sw : ℤ → Bool) (hh : 1≤h)
    (ha : admissible h sw) :
    HasFactors (extendedPetersen (prescribedEvenLengths h sw)) (2*(2*h)+1) := by
  have hh' : 1≤(h:ℤ) := by exact_mod_cast hh
  apply integer_rainbow_factors (2*h) (slotInt h sw) (label h sw)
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

/-- The literal even family graph is Class 1, including the exact lower
bound on the color count (not only a coloring certificate). -/
theorem even_prime_prescribed_chromaticIndex (sw : ℤ → Bool) (hh : 1≤h)
    (ha : admissible h sw) :
    HasChromaticIndex (extendedPetersen (prescribedEvenLengths h sw)) (2*(2*h)+1) := by
  classical
  exact hasFactors_chromaticIndex _ (even_prime_prescribed_factors h sw hh ha)

#print axioms left_cyclic_length
#print axioms close_eq_next
#print axioms right_cyclic_length
#print axioms even_prime_prescribed_factors
#print axioms even_prime_prescribed_chromaticIndex
end EvenEPG
