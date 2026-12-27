/- SPDX-License-Identifier: MIT -/
import LayerSpecific21
import CompositeUnitCertificates21

namespace LayerSpecific21
open Finset EPGHole EPGGraph EPGGeneral OddEPG CompositeUnitCertificates21

/-- Unconditional kernel-verified finite illustration of the per-layer
criterion outside the universal totient and R86 modulus conditions. -/
theorem actual_graph21_unconditional :
    HasChromaticIndex (extendedPetersen ({1,3,5,7,10} : Finset (ZMod 21))) 11 :=
  actual_graph21 oneUnit21

#print axioms actual_graph21_unconditional
end LayerSpecific21
