/- SPDX-License-Identifier: MIT -/
import HoleFactorsAssembly
import SpokeComplement
import SlotCycleCover
import ExtendedPetersen
set_option warningAsError true
namespace EPGHole
open EPGOrbit EPGGraph
variable {m k : ℕ} [Fact (m+1).Prime]

/-- Reduce the actual prime cyclic extended Petersen factorization to the
key and exact reindexing on each side. The graph has its literal edge set,
not merely an abstract decomposition of directed lists. -/
theorem prime_slots_factors (u d : Bool → Fin k → R m)
    (K : Bool → List (Edge (R m))) (N : Bool → R m → List (Edge (R m)))
    (H : List (R m)) (hH : H.Nodup) (hlen : H.length=2*k)
    (hi : ∀ b, Function.Injective (d b))
    (hsub : slotLengthSet (d false) ⊆ positiveLengths (m+1))
    (hcomp : slotLengthSet (d true)=otherLengths (slotLengthSet (d false)))
    (hk : ∀ b v, deg (K b) v=if v∈H then 1 else 0)
    (hn : ∀ b x, x∈H → Near (N b x) x)
    (hp : ∀ b, (K b ++ H.flatMap (N b)).Perm (slotCycles (u b) (d b))) :
    HasFactors (extendedPetersen (slotLengthSet (d false))) (2*k+1) := by
  have hNoL : NoOpposite (slotLengthSet (d false)) := sideLengths_noOpposite hsub false
  have hNoR : NoOpposite (slotLengthSet (d true)) := by
    rw [hcomp]
    exact sideLengths_noOpposite hsub true
  have hL := slotCycles_exact (u false) (d false) (hi false) hNoL
  have hR := slotCycles_exact (u true) (d true) (hi true) hNoR
  let S := allSpokes (R m)
  have hS : S.toFinset = Finset.univ := by simp [S,allSpokes]
  have hnd : (unord (joined (slotCycles (u false) (d false)) (slotCycles (u true) (d true)) S)).Nodup :=
    EPGLayer.joined_unordered_nodup _ _ _ hL.1 hR.1 allSpokes_nodup
  have hcover₀ := joined_cover_is_edgeSet hsub (slotCycles (u false) (d false))
    (slotCycles (u true) (d true)) S hL.2 (hR.2.trans (congrArg edgeCover hcomp)) hS
  have hcover : ∀ e : Sym2 (Bool×R m), e∈unord
        (joined (slotCycles (u false) (d false)) (slotCycles (u true) (d true)) S)
      ↔ e∈(extendedPetersen (slotLengthSet (d false))).edgeSet := by
    intro e
    change e∈unorderedList (EPGLayer.joinedDir _ _ S) ↔ _
    rw [←List.mem_toFinset]
    exact Set.ext_iff.mp hcover₀ e
  rw [←hlen]
  exact concrete_hole_assembly _ K N H (complementSpokes H) S _ _
    (fun b => key_with_complement_degree (K b) H (hk b)) hn (hp false) (hp true)
    (spoke_complement_perm H hH) hnd hcover

#print axioms prime_slots_factors
end EPGHole
