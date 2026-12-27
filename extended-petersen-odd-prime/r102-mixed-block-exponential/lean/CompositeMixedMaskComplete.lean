/- SPDX-License-Identifier: MIT -/
import CompositeMixedMaskCount

namespace CompositeMixedMaskComplete
open Finset CompositeMixedBlockBits CompositeMixedMaskCount CompositeWholeBlockRanks

/-- The finite family includes every high-rank mask satisfying the
prescribed fixed-block compatibility, not just an embedded subfamily. -/
theorem mixedMasks_complete (k : ℕ) (T : Finset ℕ) (hT : AllowedMixed k T) :
    T∈mixedMasks k := by
  let X := (range (k/16)).filter (fun j=>lower k j∈T)
  let Y := (goodBlocks k).filter (fun j=>upper k j∈T)
  have hX : X⊆range (k/16) := filter_subset _ _
  have hY : Y⊆goodBlocks k := filter_subset _ _
  let P := (X,Y)
  have hP : P∈(range (k/16)).powerset ×ˢ (goodBlocks k).powerset :=
    mem_product.mpr ⟨mem_powerset.mpr hX,mem_powerset.mpr hY⟩
  refine mem_image.mpr ⟨P,hP,?_⟩
  have hsub : maskSwitch k P⊆highRankSet k := maskSwitch_highSet k P hX hY
  have hL (j : ℕ) (hj : j < k/16) : lower k j∈maskSwitch k P ↔ lower k j∈T := by
    rw [maskSwitch_lower k P hX hY j hj]
    simp [P,X,hj]
  have hU (j : ℕ) (hj : j < k/16) : upper k j∈maskSwitch k P ↔ upper k j∈T := by
    rw [maskSwitch_upper k P hX hY j hj]
    by_cases hg : j∈goodBlocks k
    · simp [P,X,Y,hg]
    · have hb : badBlock k j := by
        by_contra hn
        exact hg ((goodBlocks_mem k j).mpr ⟨hj,hn⟩)
      have h := hT.2 j hj hb
      change lower k j∈T ↔ upper k j∈T at h
      simpa [P,X,Y,hg,hj] using h
  ext a
  by_cases ha : a∈highRankSet k
  · obtain ⟨j,hj,he⟩ := mem_biUnion.mp ha
    have hj' := mem_range.mp hj
    change a∈rankBlock k j at he
    have he' : a=lower k j ∨ a=upper k j := by simpa [rankBlock,lower,upper] using he
    rcases he' with rfl|rfl
    · exact hL j hj'
    · exact hU j hj'
  · exact iff_of_false (fun hm=>ha (hsub hm)) (fun hm=>ha (hT.1 hm))

theorem mixedMasks_mem_iff (k : ℕ) (T : Finset ℕ) :
    T∈mixedMasks k ↔ AllowedMixed k T :=
  ⟨mixedMasks_sound k T,mixedMasks_complete k T⟩

#print axioms mixedMasks_complete
#print axioms mixedMasks_mem_iff
end CompositeMixedMaskComplete
