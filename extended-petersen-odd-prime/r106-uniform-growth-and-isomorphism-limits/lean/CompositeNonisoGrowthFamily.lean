/- SPDX-License-Identifier: MIT -/
import CompositeUniformFamilyCount
import CompositeUniformIsoGrowth

namespace CompositeNonisoGrowthFamily
open Finset CompositeActualFamilyQuotient CompositeUniformFamilyCount CompositeUniformIsoGrowth
open CompositeEPGLayerPreservation

/-- For every sufficiently large order satisfying the explicit circulant
multiplier premise, the actual Class-1 family contains exponentially many
pairwise nonisomorphic members. This is not an unconditional theorem over
all nonsquarefree moduli. -/
theorem noniso_exponential_family (k : ℕ) (hk : 384≤k) (hm : CirculantMultiplierProperty k) :
    ∃ G : Finset (Finset (CompositeActualFamilyQuotient.V k)),
      2^(k/3)≤G.card ∧
      quotientLower k (2^(5*k/12-6))≤G.card ∧
      (∀ R∈G,AdmissibleClassOne k R) ∧ NonisoFamily k G := by
  obtain ⟨G,hceil,hprod,hC,hiso⟩ := uniform_noniso_family k (by omega) hm
  exact ⟨G,uniform_iso_at_least k G.card hk hprod,hceil,hC,hiso⟩

#print axioms noniso_exponential_family
end CompositeNonisoGrowthFamily
