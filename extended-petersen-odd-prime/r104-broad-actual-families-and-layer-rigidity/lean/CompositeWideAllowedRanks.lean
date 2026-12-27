/- SPDX-License-Identifier: MIT -/
import CompositeWideMaskBounds
import CompositeCompatibleSignedFamily

namespace CompositeWideAllowedRanks
open Finset OddEPG EvenEPG CompositeWideRankMasks CompositeWideMaskBounds CompositeWholeBlockRanks

noncomputable def oddAllowedRanks (k : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 k).filter (fun i=>oddAllowed k (i:ℤ))

def evenAllowedRanks (h : ℕ) : Finset ℕ :=
  (Icc (h+1) (2*h)).filter (fun i=>4*h+1 ≤ 3*i)

def oddSpecial (k : ℕ) : ℕ := if k%4=3 then 3*(k+1)/4 else (3*k+1)/4

def collisionTarget (k : ℕ) : ℕ := k+2*oddSpecial k+(if k%4=3 then 0 else 3)

def collisionRanks (k : ℕ) : Finset ℕ := (range (k+1)).filter (fun i=>3*i=collisionTarget k)
def oddExceptions (k : ℕ) : Finset ℕ := insert (oddSpecial k) (collisionRanks k)

theorem oddExceptions_card (k : ℕ) : (oddExceptions k).card ≤ 2 := by
  have he : (collisionRanks k).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have h1 := (mem_filter.mp hi).2
    have h2 := (mem_filter.mp hj).2
    omega
  exact (card_insert_le _ _).trans (by omega)

theorem odd_rank_allowed_of_not_exception (k i : ℕ) (hk : 3 ≤ k) (hodd : k%2=1)
    (hi : i ≤ k) (hbound : k+5 ≤ 3*i) (hne : i∉oddExceptions k) :
    i∈oddAllowedRanks k := by
  classical
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨by omega,hi⟩,?_⟩
  have hs : i ≠ oddSpecial k := fun he=>hne (mem_insert.mpr (Or.inl he))
  have hcoll : 3*i ≠ collisionTarget k := fun he=>hne
    (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩))
  by_cases h3 : k%4=3
  · let r : ℤ:=3*((k:ℤ)+1)/4
    have hmod : (k:ℤ)%4=3 := by exact_mod_cast h3
    have hr : 4*r=3*((k:ℤ)+1) := by dsimp [r]; omega
    have hrs : (oddSpecial k:ℤ)=r := by unfold oddSpecial; rw [if_pos h3]; omega
    have hs' : (i:ℤ) ≠ r := by intro he; apply hs; omega
    rw [oddAllowed,if_pos h3]
    change aAllowed k r i
    refine ⟨⟨by omega,by omega⟩,hs',by omega,?_⟩
    unfold aRank
    split
    · omega
    · intro he
      apply hcoll
      unfold collisionTarget
      rw [if_pos h3]
      omega
  · have h1 : k%4=1 := by omega
    let r : ℤ:=(3*(k:ℤ)+1)/4
    have hmod : (k:ℤ)%4=1 := by exact_mod_cast h1
    have hr : 4*r=3*(k:ℤ)+1 := by dsimp [r]; omega
    have hrs : (oddSpecial k:ℤ)=r := by unfold oddSpecial; rw [if_neg h3]; omega
    have hs' : (i:ℤ) ≠ r := by intro he; apply hs; omega
    rw [oddAllowed,if_neg h3]
    change bAllowed k r i
    refine ⟨⟨by omega,by omega⟩,hs',by omega,?_⟩
    unfold bRank
    split
    · omega
    · intro he
      apply hcoll
      unfold collisionTarget
      rw [if_neg h3]
      omega

theorem odd_top_allowed (k i : ℕ) (hk : 3 ≤ k) (hodd : k%2=1)
    (hi : i∈topRanks k ((k-1)/3)) (hne : i∉oddExceptions k) : i∈oddAllowedRanks k := by
  obtain ⟨j,hj,he⟩ := mem_biUnion.mp hi
  have hj' := mem_range.mp hj
  have hs := rankBlock_sound k j i (by omega) he
  apply odd_rank_allowed_of_not_exception k i hk hodd hs.2.1 _ hne
  simp only [rankBlock,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl <;> omega

theorem even_top_allowed (h i : ℕ) (hh : 1 ≤ h)
    (hi : i∈topRanks (2*h) (h/3)) : i∈evenAllowedRanks h := by
  obtain ⟨j,hj,he⟩ := mem_biUnion.mp hi
  have hj' := mem_range.mp hj
  have hs := rankBlock_sound (2*h) j i (by omega) he
  apply mem_filter.mpr
  simp only [rankBlock,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl <;> exact ⟨mem_Icc.mpr ⟨by omega,hs.2.1⟩,by omega⟩

theorem odd_exponent_lower (k : ℕ) (hk : 3 ≤ k) (hodd : k%2=1) :
    2*((k-1)/3)-badQuota k ((k-1)/3)-4 ≤ (goodRanks k (oddAllowedRanks k)).card+(fullBadBlocks k (oddAllowedRanks k)).card := by
  have h := wideMask_exponent_lower k ((k-1)/3) (by omega) (oddAllowedRanks k) (oddExceptions k)
    (fun i hi he=>odd_top_allowed k i hk hodd hi he)
  have hc := oddExceptions_card k
  omega

theorem even_exponent_lower (h : ℕ) (hh : 1 ≤ h) :
    2*(h/3)-badQuota (2*h) (h/3) ≤ (goodRanks (2*h) (evenAllowedRanks h)).card+(fullBadBlocks (2*h) (evenAllowedRanks h)).card := by
  have h := wideMask_exponent_lower (2*h) (h/3) (by omega) (evenAllowedRanks h) ∅
    (fun i hi _=>even_top_allowed h i hh hi)
  simpa using h

#print axioms oddExceptions_card
#print axioms odd_rank_allowed_of_not_exception
#print axioms odd_top_allowed
#print axioms even_top_allowed
#print axioms odd_exponent_lower
#print axioms even_exponent_lower
end CompositeWideAllowedRanks
