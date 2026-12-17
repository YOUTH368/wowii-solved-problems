
import AlwaysCap38Numeric

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem AlwaysRanked.sumHighAt {G : SimpleGraph V} (r : AlwaysRanked G) (k : ℕ) :
    let t := (countSet G).card
    let h := (highVertices G).card
    let p := alwaysP t h r.mask
    (∑ v ∈ r.pool, nominalNumerator p (r.nominal v) k) +
      (∑ v ∈ r.centers, alwaysCenterNumerator p (cutNbrs G v).card k) =
        alwaysHighAt t h r.mask k := by
  classical
  dsimp only
  unfold alwaysHighAt
  dsimp only
  let t := (countSet G).card
  let h := (highVertices G).card
  let p := alwaysP t h r.mask
  have hC : (∑ v ∈ r.centers, alwaysCenterNumerator p (cutNbrs G v).card k) =
      ∑ j ∈ alwaysIndices t r.mask, alwaysCenterNumerator p (j.val+3) k := by
    rw [AlwaysRanked.centers,Finset.sum_image (fun _ hj _ hl h => r.centerInjective hj hl h)]
    apply sum_congr rfl
    intro j hj
    rw [(r.cap j hj).1]
  have hP : (∑ v ∈ r.pool, nominalNumerator p (r.nominal v) k) =
      ∑ i : Fin h, if i.val ∈ alwaysSlots t r.mask then 0
        else nominalNumerator p (alwaysDegree t r.mask i.val) k := by
    let H := highVertices G
    let F v := if v ∈ r.centers then 0 else nominalNumerator p (r.nominal v) k
    have hF v : (if v ∉ r.centers then nominalNumerator p (r.nominal v) k else 0) = F v := by
      by_cases h : v∈r.centers <;> simp [F,h]
    have hp : r.pool = H.filter (fun v => v ∉ r.centers) := by
      ext v; simp [AlwaysRanked.pool,H]
    rw [hp,sum_filter]
    simp only [hF]
    rw [← Finset.sum_coe_sort]
    apply Fintype.sum_equiv r.e.symm
    intro v
    have hEq : (r.e (r.e.symm v)).val = v.val := congrArg Subtype.val (r.e.apply_symm_apply v)
    have hiff := (r.centerAtRank (r.e.symm v)).symm
    rw [hEq] at hiff
    change (r.e.symm v).val ∈ alwaysSlots t r.mask ↔ v.val ∈ r.centers at hiff
    simp only [F,hiff,r.nominal_eq v.val v.prop]
    rfl
  rw [hP,hC]



theorem AlwaysRanked.largestCapSponsors {G : SimpleGraph V} (r : AlwaysRanked G) :
    ∃ S : Finset V, S ⊆ r.pool ∧
      S.card = caps39High (alwaysMask (countSet G).card r.mask) ∧
      ∀ v ∈ S, ∃ a ∈ cutNbrs G v, a ∉ r.pool := by
  classical
  rcases caps39_largest_center (alwaysMask (countSet G).card r.mask) with h0 | ⟨j,hj,hEq⟩
  · exact ⟨∅,empty_subset _,card_empty.trans h0.symm,by simp⟩
  · have hc : r.center j ∈ r.centers := mem_image.mpr ⟨j,hj,rfl⟩
    refine ⟨cutNbrs G (r.center j),r.centerNeighbors _ hc,(r.cap j hj).1.trans hEq.symm,?_⟩
    intro v hv
    exact ⟨r.center j,mem_cutNbrs.mpr (mem_cutNbrs.mp hv).symm,fun h => (mem_sdiff.mp h).2 hc⟩

end Wowii384b.Kernel
