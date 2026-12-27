/- SPDX-License-Identifier: MIT -/
import CompositeThreeRowFirst
import CompositeThreeSemiprimeEPG

namespace CompositeThreeRowAssembly
open Finset EPGOrbit CompositeUnitNormalize CompositeReservedOrbitCover
open CompositeThreeRowFirst CompositeThreeSemiprimeEPG
abbrev G (k : ℕ) := ZMod (4*k+1)

/-- Assembly specialized to the explicit first cycle and the complementary
edge classifications, in arbitrary modulus n=3q. -/
theorem three_row_pair_assembly (k q c : ℕ) (hn : 4*k+1=3*q)
    (hc : 0<c) (hcq : 2*c<q)
    (D : G k → G k) (hD : Function.Bijective D)
    (he : ∀ z, ComplementClass ((3*c:ℕ):G k) (threeH k (3*c)) (threeR k (3*c))
      s(D z,D (z+1))) : PairDecomp k ((3*c:ℕ):G k) 1 := by
  have hA : 3≤3*c := by omega
  have hN : 2*(3*c)+2<4*k+1 := by omega
  have hval : (((3*c:ℕ):G k)).val=3*c := ZMod.val_natCast_of_lt (by omega)
  have hval1 : (1:G k).val=1 := ZMod.val_one'' (by omega)
  refine pair_from_reserved_classes k (by omega) ((3*c:ℕ):G k) ?_ ?_
    (threeH k (3*c)) (threeR k (3*c)) (threeC k (3*c)) D
    (threeC_bijective k (3*c) hN) hD (threeC_edge_class k (3*c) hA hN) he
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · apply (mem_positiveLengths_iff _).mpr
      rw [hval]
      omega
    · have hx' := mem_singleton.mp hx
      subst x
      apply (mem_positiveLengths_iff _).mpr
      rw [hval1]
      omega
  · intro h
    have hv := congrArg ZMod.val h
    rw [hval,hval1] at hv
    omega

#print axioms three_row_pair_assembly
end CompositeThreeRowAssembly
