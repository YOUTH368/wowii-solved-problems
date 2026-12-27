/- SPDX-License-Identifier: MIT -/
import CompositeEPGBFMBridge
import CompositeCartesianGrid

namespace CompositeOddBFMActual
open CompositeColoredGrid CompositeConnectedOddPairs CompositeCartesianGrid CompositeEPGBFMBridge
open EPGGraph EPGOrbit EPGGeneral EPGHole CompositeWholeExponentialFamily CompositeParityMatchingEPG Finset
open CompositeDoubleLoop

/-- The final zero-twist component is provided by explicit Cartesian
3x3 base expansion in both dimensions. -/
theorem zero_grid_actual : ZeroGridAt := by
  intro A m hA hAo hm hmo c hc
  obtain ⟨P,_⟩ := cartesian_grid A m hA hm hAo hmo c hc
  exact ⟨P⟩

/-- The classical connected degree-four cyclic Cayley Hamilton pair
theorem at every odd order is now constructed without BFMAt. -/
theorem odd_connected_actual (k : ℕ) (hk : 2 ≤ k) (hodd : (k+1)%2=1)
    (a b : ZMod (k+1)) (ha : a≠0) (hb : b≠0) (hne : a≠b) (hopp : a≠ -b)
    (hc : (doubleLoop a b).Connected) :
    CompositeOddPairPrimitives.PairDecomp k a b :=
  actual_connected_pair k hk hodd a b ha hb hne hopp hc zero_grid_actual

theorem bfm_actual (k : ℕ) (hk : 0 < k) : CompositePairCycles.BFMAt k :=
  bfm_from_zero_grid k hk zero_grid_actual

/-- R100's whole-block connection-set family, now with all Hamilton
decomposition steps formalized and no external theorem hypothesis. -/
theorem whole_block_actual (k : ℕ) (hk : 32 ≤ k) :
    ∃ F : Finset (Finset (ZMod (4*k+1))),
      F.card=2^((4*k+1)/64) ∧
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) :=
  whole_block_exponential k hk (bfm_actual k (by omega))

theorem whole_default_actual (k : ℕ) (hk : 2 ≤ k) :
    HasChromaticIndex (extendedPetersen (oddFoldedLengths k)) (2*k+1) :=
  whole_default_chromaticIndex k hk (bfm_actual k (by omega))

#print axioms zero_grid_actual
#print axioms odd_connected_actual
#print axioms bfm_actual
#print axioms whole_block_actual
#print axioms whole_default_actual
end CompositeOddBFMActual
