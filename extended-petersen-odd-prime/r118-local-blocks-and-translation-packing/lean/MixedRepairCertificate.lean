/- SPDX-License-Identifier: MIT -/
import MixedRepairInventory

namespace MixedRepairCertificate
open MixedRepairInventory MixedPairRepair AdjacentPairBlock FourDirectionBlock EPGOrbit
abbrev V (k : ℕ) := ZMod (4*k+1)

def repairMatch {k : ℕ} (a : Fin 4→Fin k) (c : Fin 4→Bool) (t : Fin 2→V k) (g : Fin 2)
    (b : Bool) (p : Fin 2×Bool) : V k :=
  block4 (signedDirections k
    (2*(a (repairRole (sorting a) g 0)).val+1)
    (2*(a (repairRole (sorting a) g 1)).val+1)
    (length2 (a (repairRole (sorting a) g 0)) (a (repairRole (sorting a) g 1))
      (fun i=>c (repairRole (sorting a) g i)))) (t g) b p

/-- Two C4 templates for an invalid C8 group, with independently supplied
translations. Each block separately has equal-support rainbow matchings,
and their combined direction inventory is the original C8's. Separate
translated supports must still be made mutually disjoint by packing. -/
theorem repaired_matchings {k : ℕ} (a : Fin 4→Fin k) (ha : Function.Injective a)
    (c : Fin 4→Bool) (t : Fin 2→V k) (g : Fin 2) :
    (∀ b,Function.Injective (repairMatch a c t g b)) ∧
    Set.range (repairMatch a c t g false)=Set.range (repairMatch a c t g true) ∧
    ∀ b i,s(repairMatch a c t g b (i,false),repairMatch a c t g b (i,true))∈
      edgeOrbit (((repairedLabel a c (g,(b,i))).val+1:ℕ):V k) := by
  obtain ⟨hi,hr,he⟩ := repair_two k
    (a (repairRole (sorting a) g 0))
    (a (repairRole (sorting a) g 1))
    (sorted_roles a ha g) (fun i=>c (repairRole (sorting a) g i)) (t g)
  refine ⟨hi,hr,?_⟩
  intro b i
  rw [repaired_label2]
  exact he b i

#print axioms repaired_matchings
end MixedRepairCertificate
