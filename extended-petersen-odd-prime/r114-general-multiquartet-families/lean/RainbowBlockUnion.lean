/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Set.Function

namespace RainbowBlockUnion

variable {B W : Type*} {I : B→Type*}

/-- Each block lists both endpoints of one key edge per indexed slot in
each color. A disjoint union simply retains the block tag. -/
def blockMatch (m : ∀ b : B,Bool→I b×Bool→W) (c : Bool) :
    ((Σ b,I b)×Bool)→W :=
  fun p=>m p.1.1 c (p.1.2,p.2)

theorem block_range (m : ∀ b : B,Bool→I b×Bool→W) (c : Bool) (v : W) : v∈Set.range (blockMatch m c) ↔ ∃ b, v∈Set.range (m b c) := by
  constructor
  · rintro ⟨⟨⟨b,i⟩,t⟩,rfl⟩
    exact ⟨b,⟨(i,t),rfl⟩⟩
  · intro hv
    obtain ⟨b,⟨⟨i,t⟩,he⟩⟩:=hv
    exact ⟨(⟨b,i⟩,t),he⟩

/-- The aggregate support equality follows from blockwise equality,
without identifying the order of edges within either color. -/
theorem block_equal_support (m : ∀ b : B,Bool→I b×Bool→W)
    (he : ∀ b,Set.range (m b false)=Set.range (m b true)) :
    Set.range (blockMatch m false)=Set.range (blockMatch m true) := by
  ext v
  rw [block_range,block_range]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,he b ▸ hb⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,(he b).symm ▸ hb⟩

/-- Disjoint block supports and injective block endpoints imply injective
aggregate endpoints in both colors. -/
theorem block_injective (m : ∀ b : B,Bool→I b×Bool→W)
    (hi : ∀ b c,Function.Injective (m b c))
    (he : ∀ b,Set.range (m b false)=Set.range (m b true))
    (hd : ∀ b d,b≠d→Disjoint (Set.range (m b false)) (Set.range (m d false)))
    (c : Bool) : Function.Injective (blockMatch m c) := by
  rintro ⟨⟨b,i⟩,t⟩ ⟨⟨d,j⟩,u⟩ h
  by_cases hbd : b=d
  · subst d
    have h' : (i,t)=(j,u) := hi b c h
    cases h'
    rfl
  · have hc (b : B) : Set.range (m b c)=Set.range (m b false) := by
      cases c
      · rfl
      · exact (he b).symm
    have h' : m b c (i,t)=m d c (j,u) := h
    have hb : m b c (i,t)∈Set.range (m b false) := by
      rw [←hc b]
      exact ⟨(i,t),rfl⟩
    have hd' : m b c (i,t)∈Set.range (m d false) := by
      rw [←hc d,h']
      exact ⟨(j,u),rfl⟩
    exact False.elim (Set.disjoint_left.mp (hd b d hbd) hb hd')

#print axioms block_range
#print axioms block_equal_support
#print axioms block_injective
end RainbowBlockUnion
