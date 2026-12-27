/- SPDX-License-Identifier: MIT -/
import CompositeMixedBlockBits

namespace CompositeMixedMaskCount
open Finset CompositeWholeBlockRanks CompositeMixedBlockBits

def highRankSet (k : ℕ) : Finset ℕ := (range (k/16)).biUnion (rankBlock k)
def goodBlocks (k : ℕ) : Finset ℕ := (range (k/16)).filter (fun j=>¬badBlock k j)
def AllowedMixed (k : ℕ) (T : Finset ℕ) : Prop :=
  T⊆highRankSet k ∧ ∀ j < k/16,badBlock k j→(k-2*j-1∈T ↔ k-2*j∈T)

def lower (k j : ℕ) : ℕ := k-2*j-1
def upper (k j : ℕ) : ℕ := k-2*j

def maskSwitch (k : ℕ) (P : Finset ℕ×Finset ℕ) : Finset ℕ :=
  P.1.image (lower k) ∪ ((P.1\goodBlocks k)∪P.2).image (upper k)

def mixedMasks (k : ℕ) : Finset (Finset ℕ) :=
  ((range (k/16)).powerset ×ˢ (goodBlocks k).powerset).image (maskSwitch k)

theorem goodBlocks_subset (k : ℕ) : goodBlocks k⊆range (k/16) := filter_subset _ _

theorem goodBlocks_mem (k j : ℕ) :
    j∈goodBlocks k ↔ j < k/16 ∧ ¬badBlock k j := by simp [goodBlocks]

theorem lower_mem_block (k j : ℕ) : lower k j∈rankBlock k j := by simp [lower,rankBlock]
theorem upper_mem_block (k j : ℕ) : upper k j∈rankBlock k j := by simp [upper,rankBlock]

theorem lower_ne_upper (k j : ℕ) (hj : j < k/16) : lower k j ≠ upper k j := by
  unfold lower upper
  omega

theorem block_index_eq (k j l : ℕ) (hj : j < k/16) (hl : l < k/16) {a : ℕ}
    (ha : a∈rankBlock k j) (hb : a∈rankBlock k l) : j=l :=
  (rankBlock_sound k j a (by omega) ha).2.2.symm.trans
    (rankBlock_sound k l a (by omega) hb).2.2

theorem maskSwitch_highSet (k : ℕ) (P : Finset ℕ×Finset ℕ)
    (hX : P.1⊆range (k/16)) (hY : P.2⊆goodBlocks k) :
    maskSwitch k P⊆highRankSet k := by
  intro a ha
  rw [maskSwitch,mem_union] at ha
  rcases ha with ha|ha
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    exact mem_biUnion.mpr ⟨j,hX hj,lower_mem_block k j⟩
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    have hj' : j∈range (k/16) := by
      rcases mem_union.mp hj with hj|hj
      · exact hX (mem_sdiff.mp hj).1
      · exact goodBlocks_subset k (hY hj)
    exact mem_biUnion.mpr ⟨j,hj',upper_mem_block k j⟩

theorem maskSwitch_lower (k : ℕ) (P : Finset ℕ×Finset ℕ)
    (hX : P.1⊆range (k/16)) (hY : P.2⊆goodBlocks k) (j : ℕ) (hj : j < k/16) :
    lower k j∈maskSwitch k P ↔ j∈P.1 := by
  constructor
  · intro ha
    rw [maskSwitch,mem_union] at ha
    rcases ha with ha|ha
    · obtain ⟨l,hl,he⟩ := mem_image.mp ha
      have hlj := block_index_eq k l j (mem_range.mp (hX hl)) hj
        (lower_mem_block k l) (he.symm ▸ lower_mem_block k j)
      exact hlj ▸ hl
    · obtain ⟨l,hl,he⟩ := mem_image.mp ha
      have hl' : l∈range (k/16) := by
        rcases mem_union.mp hl with h|h
        · exact hX (mem_sdiff.mp h).1
        · exact goodBlocks_subset k (hY h)
      have hlj := block_index_eq k l j (mem_range.mp hl') hj
        (upper_mem_block k l) (he.symm ▸ lower_mem_block k j)
      subst l
      exact False.elim ((lower_ne_upper k j hj) he.symm)
  · intro h
    exact mem_union_left _ (mem_image.mpr ⟨j,h,rfl⟩)

theorem maskSwitch_upper (k : ℕ) (P : Finset ℕ×Finset ℕ)
    (hX : P.1⊆range (k/16)) (hY : P.2⊆goodBlocks k) (j : ℕ) (hj : j < k/16) :
    upper k j∈maskSwitch k P ↔ j∈((P.1\goodBlocks k)∪P.2) := by
  constructor
  · intro ha
    rw [maskSwitch,mem_union] at ha
    rcases ha with ha|ha
    · obtain ⟨l,hl,he⟩ := mem_image.mp ha
      have hlj := block_index_eq k l j (mem_range.mp (hX hl)) hj
        (lower_mem_block k l) (he.symm ▸ upper_mem_block k j)
      subst l
      exact False.elim ((lower_ne_upper k j hj) he)
    · obtain ⟨l,hl,he⟩ := mem_image.mp ha
      have hl' : l∈range (k/16) := by
        rcases mem_union.mp hl with h|h
        · exact hX (mem_sdiff.mp h).1
        · exact goodBlocks_subset k (hY h)
      have hlj := block_index_eq k l j (mem_range.mp hl') hj
        (upper_mem_block k l) (he.symm ▸ upper_mem_block k j)
      exact hlj ▸ hl
  · intro h
    exact mem_union_right _ (mem_image.mpr ⟨j,h,rfl⟩)

theorem maskSwitch_allowed (k : ℕ) (P : Finset ℕ×Finset ℕ)
    (hX : P.1⊆range (k/16)) (hY : P.2⊆goodBlocks k) :
    AllowedMixed k (maskSwitch k P) := by
  refine ⟨maskSwitch_highSet k P hX hY,?_⟩
  intro j hj hb
  have hng : j∉goodBlocks k := by simp [goodBlocks_mem,hb]
  have hny : j∉P.2 := fun h=>hng (hY h)
  change lower k j∈maskSwitch k P ↔ upper k j∈maskSwitch k P
  rw [maskSwitch_lower k P hX hY j hj,maskSwitch_upper k P hX hY j hj]
  simp [hng,hny]

theorem mixedMasks_sound (k : ℕ) (T : Finset ℕ) (hT : T∈mixedMasks k) : AllowedMixed k T := by
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hT
  obtain ⟨hX,hY⟩ := mem_product.mp hP
  exact maskSwitch_allowed k P (mem_powerset.mp hX) (mem_powerset.mp hY)

theorem mixedMask_high (k : ℕ) (T : Finset ℕ) (hT : AllowedMixed k T) (i : ℕ) (hi : i∈T) :
    1 ≤ i ∧ i ≤ k ∧ 7*k < 8*i := by
  obtain ⟨j,hj,hi'⟩ := mem_biUnion.mp (hT.1 hi)
  exact rankBlock_high k j i (mem_range.mp hj) hi'

theorem mixedMask_pair (k : ℕ) (T : Finset ℕ) (hT : AllowedMixed k T) (j : ℕ)
    (hj : j < k/2) :
    badBlock k j→(k-2*j-1∈T ↔ k-2*j∈T) := by
  intro hb
  by_cases h : j < k/16
  · exact hT.2 j h hb
  · have ha : lower k j∉T := by
      intro hm
      obtain ⟨l,hl,he⟩ := mem_biUnion.mp (hT.1 hm)
      have hjl := (rankBlock_sound k j _ hj (lower_mem_block k j)).2.2.symm.trans
        (rankBlock_sound k l _ (by have := mem_range.mp hl; omega) he).2.2
      have hl' := mem_range.mp hl
      omega
    have hc : upper k j∉T := by
      intro hm
      obtain ⟨l,hl,he⟩ := mem_biUnion.mp (hT.1 hm)
      have hjl := (rankBlock_sound k j _ hj (upper_mem_block k j)).2.2.symm.trans
        (rankBlock_sound k l _ (by have := mem_range.mp hl; omega) he).2.2
      have hl' := mem_range.mp hl
      omega
    exact iff_of_false ha hc

theorem maskSwitch_injective (k : ℕ) :
    Set.InjOn (maskSwitch k) ↑((range (k/16)).powerset ×ˢ (goodBlocks k).powerset) := by
  intro P hP Q hQ he
  obtain ⟨hPX,hPY⟩ := mem_product.mp hP
  obtain ⟨hQX,hQY⟩ := mem_product.mp hQ
  have hp := mem_powerset.mp hPX
  have hp' := mem_powerset.mp hPY
  have hq := mem_powerset.mp hQX
  have hq' := mem_powerset.mp hQY
  apply Prod.ext
  · ext j
    by_cases hj : j < k/16
    · rw [←maskSwitch_lower k P hp hp' j hj,←maskSwitch_lower k Q hq hq' j hj,he]
    · exact iff_of_false (fun hm=>hj (mem_range.mp (hp hm))) (fun hm=>hj (mem_range.mp (hq hm)))
  · ext j
    by_cases hj : j∈goodBlocks k
    · have hj' := mem_range.mp (goodBlocks_subset k hj)
      have hP' := maskSwitch_upper k P hp hp' j hj'
      have hQ' := maskSwitch_upper k Q hq hq' j hj'
      simp only [mem_union,mem_sdiff,hj,not_true_eq_false,and_false,false_or] at hP' hQ'
      rw [←hP',←hQ',he]
    · exact iff_of_false (fun h=>hj (hp' h)) (fun h=>hj (hq' h))

theorem mixedMasks_card (k : ℕ) :
    (mixedMasks k).card=2^(k/16+(goodBlocks k).card) := by
  rw [mixedMasks,card_image_of_injOn (maskSwitch_injective k),card_product,card_powerset,card_powerset,card_range,pow_add]

#print axioms goodBlocks_subset
#print axioms goodBlocks_mem
#print axioms lower_mem_block
#print axioms upper_mem_block
#print axioms lower_ne_upper
#print axioms block_index_eq
#print axioms maskSwitch_highSet
#print axioms maskSwitch_lower
#print axioms maskSwitch_upper
#print axioms maskSwitch_allowed
#print axioms mixedMasks_sound
#print axioms mixedMask_high
#print axioms mixedMask_pair
#print axioms maskSwitch_injective
#print axioms mixedMasks_card
end CompositeMixedMaskCount
