/- SPDX-License-Identifier: MIT -/
import CompositeWideRankMasks

namespace CompositeWideMaskBounds
open Finset CompositeWideRankMasks CompositeWholeBlockRanks CompositeMixedBlockBits CompositeMixedMaskCount

def topRanks (k B : ℕ) : Finset ℕ := (range B).biUnion (rankBlock k)
def topBad (k B : ℕ) : Finset ℕ := (range B).filter (badBlock k)
def topGood (k B : ℕ) : Finset ℕ := (range B).filter (fun j=>¬badBlock k j)
def topGoodRanks (k B : ℕ) : Finset ℕ := (topGood k B).biUnion (rankBlock k)
def badQuota (k B : ℕ) : ℕ := if 3∣(4*k+1) then (B+1)/3 else 0

theorem badBlock_mod_general (k j : ℕ) (hj : j < k/2) :
    badBlock k j ↔ 3∣(4*k+1) ∧ j%3=1 := by
  unfold badBlock
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨h1,by have h3:=Nat.mod_eq_zero_of_dvd h1; omega⟩
  · rintro ⟨h1,h2⟩
    exact ⟨h1,by have h3:=Nat.mod_eq_zero_of_dvd h1; omega⟩

theorem topBad_card (k B : ℕ) (hB : B ≤ k/2) :
    (topBad k B).card=badQuota k B := by
  unfold badQuota
  by_cases hd : 3∣(4*k+1)
  · rw [if_pos hd]
    have he : topBad k B=((range ((B+1)/3)).image (fun j=>3*j+1)) := by
      ext j
      unfold topBad
      simp only [mem_filter,mem_range,mem_image]
      constructor
      · rintro ⟨hj,hb⟩
        have h := (badBlock_mod_general k j (by omega)).mp hb
        exact ⟨j/3,by omega,by omega⟩
      · rintro ⟨l,hl,rfl⟩
        have hj : 3*l+1 < B := by omega
        exact ⟨hj,(badBlock_mod_general k _ (by omega)).mpr ⟨hd,by omega⟩⟩
    rw [he,card_image_of_injective,card_range]
    intro a b h
    change 3*a+1=3*b+1 at h
    omega
  · rw [if_neg hd]
    have he : topBad k B=∅ := by ext j; simp [topBad,badBlock,hd]
    simp [he]

theorem topGood_add_bad (k B : ℕ) :
    (topGood k B).card+(topBad k B).card=B := by
  unfold topGood topBad
  simpa [add_comm] using card_filter_add_card_filter_not (s:=range B) (p:=badBlock k)

theorem topGoodRanks_card (k B : ℕ) (hB : B ≤ k/2) :
    (topGoodRanks k B).card=2*(topGood k B).card := by
  unfold topGoodRanks
  rw [card_biUnion]
  · calc
      _ = ∑ _j∈topGood k B, (2:ℕ) := by
        apply sum_congr rfl
        intro j hj
        exact rankBlock_card k j (by have := mem_range.mp (mem_filter.mp hj).1; omega)
      _ = _ := by simp [mul_comm]
  · intro i hi j hj hij
    exact rankBlock_disjoint k i j
      (by have := mem_range.mp (mem_filter.mp hi).1; omega)
      (by have := mem_range.mp (mem_filter.mp hj).1; omega) hij

theorem goodRank_lower (k B : ℕ) (hB : B ≤ k/2) (U E : Finset ℕ)
    (hU : ∀ i∈topRanks k B,i∉E→i∈U) :
    2*(topGood k B).card ≤ (goodRanks k U).card+E.card := by
  have hs : topGoodRanks k B\E⊆goodRanks k U := by
    intro i hi
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hi
    obtain ⟨j,hj,hij⟩ := mem_biUnion.mp ht
    obtain ⟨hjr,hjg⟩ := mem_filter.mp hj
    have hji := mem_range.mp hjr
    have hidx := rankBlock_sound k j i (by omega) hij
    exact (goodRanks_mem k U i).mpr ⟨hU i (mem_biUnion.mpr ⟨j,hjr,hij⟩) hn,
      hidx.1,hidx.2.1,by rw [hidx.2.2]; exact hjg⟩
  have hle := card_le_card hs
  have ha := card_le_card_sdiff_add_card (s:=topGoodRanks k B) (t:=E)
  rw [topGoodRanks_card k B hB] at ha
  omega

theorem badBlock_lower (k B : ℕ) (hB : B ≤ k/2) (U E : Finset ℕ)
    (hU : ∀ i∈topRanks k B,i∉E→i∈U) :
    (topBad k B).card ≤ (fullBadBlocks k U).card+E.card := by
  let I := E.image (fun i=>(k-i)/2)
  have hI : I.card ≤ E.card := card_image_le
  have hs : topBad k B\I⊆fullBadBlocks k U := by
    intro j hj
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hj
    obtain ⟨hjr,hjb⟩ := mem_filter.mp ht
    have hjs := mem_range.mp hjr
    have h2 : j < k/2 := by omega
    have hk (i : ℕ) (hi : i∈rankBlock k j) : i∈U := by
      apply hU i (mem_biUnion.mpr ⟨j,hjr,hi⟩)
      intro he
      exact hn (mem_image.mpr ⟨i,he,(rankBlock_sound k j i h2 hi).2.2⟩)
    exact (fullBadBlocks_mem k U j).mpr ⟨h2,hjb,hk _ (lower_mem_block k j),hk _ (upper_mem_block k j)⟩
  have hle := card_le_card hs
  have ha := card_le_card_sdiff_add_card (s:=topBad k B) (t:=I)
  omega

/-- A top-block interval with at most E forbidden ranks gives a
uniformly quantified lower exponent. No global optimality claim. -/
theorem wideMask_exponent_lower (k B : ℕ) (hB : B ≤ k/2) (U E : Finset ℕ)
    (hU : ∀ i∈topRanks k B,i∉E→i∈U) :
    2*B-badQuota k B-2*E.card ≤ (goodRanks k U).card+(fullBadBlocks k U).card := by
  have hg := goodRank_lower k B hB U E hU
  have hb := badBlock_lower k B hB U E hU
  have hsum := topGood_add_bad k B
  rw [topBad_card k B hB] at hb hsum
  omega

#print axioms badBlock_mod_general
#print axioms topBad_card
#print axioms topGood_add_bad
#print axioms topGoodRanks_card
#print axioms goodRank_lower
#print axioms badBlock_lower
#print axioms wideMask_exponent_lower
end CompositeWideMaskBounds
