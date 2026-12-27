/- SPDX-License-Identifier: MIT -/
import CompositeConnectedOddPairs
import CompositeWholeExponentialFamily

namespace CompositeEPGBFMBridge
open EPGGraph EPGOrbit EPGGeneral EPGHole CompositeDoubleLoop CompositeUnitNecessary CompositeConnectedOddPairs
open CompositeWholeExponentialFamily CompositeParityMatchingEPG Finset

/-- Actual BFMAt follows from the constructive tagged odd-grid
Hamilton pair theorem, leaving only the zero-twist base expansion. -/
theorem bfm_from_zero_grid (k : ℕ) (hk : 0 < k) (hzero : ZeroGridAt) :
    CompositePairCycles.BFMAt k := by
  intro a b hc hd
  obtain ⟨ha,hb,hne,hopp⟩ := degree_four_distinct a b (hd 0)
  obtain ⟨C,D,hC,hD,hdis,hcov⟩ := actual_connected_pair (4*k) (by omega) (by omega)
    a b ha hb hne hopp hc hzero
  refine ⟨C,D,hC,hD,hdis,?_⟩
  rw [hcov]
  ext e
  refine Sym2.ind ?_ e
  intro x y
  rw [SimpleGraph.mem_edgeSet]
  change s(x,y)∈edgeCover {a,b} ↔ (doubleLoop a b).Adj x y
  rw [edgeCover_mem_iff,doubleLoop_adj_iff a b x y ha hb]
  simp only [mem_insert,mem_singleton]
  tauto

theorem whole_block_from_zero_grid (k : ℕ) (hk : 32 ≤ k) (hzero : ZeroGridAt) :
    ∃ F : Finset (Finset (ZMod (4*k+1))),
      F.card=2^((4*k+1)/64) ∧
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) :=
  whole_block_exponential k hk (bfm_from_zero_grid k (by omega) hzero)

theorem whole_default_from_zero_grid (k : ℕ) (hk : 2 ≤ k) (hzero : ZeroGridAt) :
    HasChromaticIndex (extendedPetersen (oddFoldedLengths k)) (2*k+1) :=
  whole_default_chromaticIndex k hk (bfm_from_zero_grid k (by omega) hzero)

#print axioms bfm_from_zero_grid
#print axioms whole_block_from_zero_grid
#print axioms whole_default_from_zero_grid
end CompositeEPGBFMBridge
