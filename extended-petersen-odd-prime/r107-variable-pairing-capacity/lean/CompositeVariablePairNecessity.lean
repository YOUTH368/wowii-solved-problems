/- SPDX-License-Identifier: MIT -/
import CompositeVariablePairDefinitions
import PrimePackingObstruction
namespace CompositeVariablePairCapacity
open Finset PrimePackingObstruction

theorem grouping_capacity (n : ℕ) (X : Finset ℕ) (h : CoprimeGrouping n X) :
    PrimeCapacity n X := by
  obtain ⟨R,A,B,hR,_,hu,hAB,hdis,e,hg⟩ := h
  intro p hp
  have hprime := (Nat.mem_primeFactors.mp hp)
  exact prime_packing_capacity n p hprime.1.one_lt hprime.2.1 X R A B hR hAB hdis e hu hg

#print axioms grouping_capacity
end CompositeVariablePairCapacity
