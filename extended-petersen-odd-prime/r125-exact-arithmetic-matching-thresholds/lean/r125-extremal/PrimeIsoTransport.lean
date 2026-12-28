/- SPDX-License-Identifier: MIT -/
import PrimeIndex
import FoldedHostCounts
namespace PrimeIndex
open Finset BooleanMeasure
variable (P:Finset ℕ)
theorem family_encode_iso (T:Finset (Finset ℕ)) (hT:∀A∈T,A⊆P) :
    familyEncode P (FoldedHostCounts.iso T)=SupportFamily.isolated (familyEncode P T) := by
  ext S
  simp only [familyEncode,mem_image,SupportFamily.isolated_mem,FoldedHostCounts.iso,mem_filter]
  constructor
  · rintro ⟨A,⟨ha,hA⟩,rfl⟩
    refine ⟨⟨A,ha,rfl⟩,?_⟩
    rintro B ⟨C,hc,rfl⟩ hd
    exact hA C hc ((disjoint_encode P (hT A ha) (hT C hc)).mp hd)
  · rintro ⟨⟨A,ha,rfl⟩,h⟩
    refine ⟨A,⟨ha,?_⟩,rfl⟩
    intro B hb hd
    exact h (encode P B) ⟨B,hb,rfl⟩ ((disjoint_encode P (hT A ha) (hT B hb)).mpr hd)


#print axioms family_encode_iso
end PrimeIndex
