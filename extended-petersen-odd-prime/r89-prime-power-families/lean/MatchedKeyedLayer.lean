/- SPDX-License-Identifier: MIT -/
import SquareKeyedLayer

namespace MatchedKeyedLayer
open Finset EPGOrbit EPGGeneral CompositePairCycles CompositeKeyedLayer CompositeUnitNormalize CompositeOneUnitKeyed CompositeDivisorPair SquareKeyedLayer
abbrev V (k : ℕ) := ZMod (4*k+1)

/-- A same-layer injective matching from nonunits to units, with an actual pair decomposition for every matched pair, yields the prescribed keyed Hamilton cycles. -/
theorem keyed_layer_matching (k : ℕ) (hk : 0<k)
    (X : Finset ℕ) (hX : X⊆Icc 1 (2*k)) (P : ℕ → ℕ)
    (hclosed : ∀ a∈X, ¬(4*k+1).Coprime a → P a∈X)
    (hunit : ∀ a∈X, ¬(4*k+1).Coprime a → (4*k+1).Coprime (P a))
    (hinj : ∀ a∈X, ∀ b∈X, ¬(4*k+1).Coprime a → ¬(4*k+1).Coprime b → P a=P b → a=b)
    (hpair : ∀ a∈X, ¬(4*k+1).Coprime a → PairDecomp k (a:V k) (P a:V k))
    (key : ℕ → V k) : KeyedLayer k X key := by
  classical
  let N := X.filter (fun a => ¬(4*k+1).Coprime a)
  let D := fun a : ℕ => ({a,P a}:Finset ℕ)
  have hnX : N⊆X := filter_subset _ _
  have hnunit (a : ℕ) (ha : a∈N) : ¬(4*k+1).Coprime a := (mem_filter.mp ha).2
  have hq (a : ℕ) (ha : a∈N) : P a∈X := hclosed a (hnX ha) (hnunit a ha)
  have hF (a : ℕ) (ha : a∈N) : (4*k+1).Coprime (P a) := hunit a (hnX ha) (hnunit a ha)
  have hDx : ∀ a∈N, D a⊆X := by
    intro a ha z hz
    simp only [D,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hnX ha
    · exact hq a ha
  have hdd : ∀ a∈N, ∀ b∈N, a≠b → Disjoint (D a) (D b) := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro z hz hz'
    simp only [D,mem_insert,mem_singleton] at hz hz'
    rcases hz with hz|hz <;> rcases hz' with hz'|hz'
    · exact hab (hz.symm.trans hz')
    · exact hnunit a ha ((hz.symm.trans hz') ▸ (hF b hb))
    · exact hnunit b hb ((hz'.symm.trans hz) ▸ (hF a ha))
    · apply hab
      exact hinj a (hnX ha) b (hnX hb) (hnunit a ha) (hnunit b hb) (hz.symm.trans hz')
  have hY := keyed_biUnion N D key
    (fun a ha => (hDx a ha).trans hX) hdd
    (fun a ha => keyed_pair_from_decomposition hk key (hX (hnX ha)) (hX (hq a ha))
      (fun h => hnunit a ha (h ▸ hF a ha)) (hpair a (hnX ha) (hnunit a ha)))
  let Y := N.biUnion D
  have hYX : Y⊆X := by
    intro a ha
    obtain ⟨b,hb,ha⟩ := mem_biUnion.mp ha
    exact hDx b hb ha
  let Z := X\Y
  have hZunit (a : ℕ) (ha : a∈Z) : (4*k+1).Coprime a := by
    by_contra h
    obtain ⟨haX,haY⟩ := mem_sdiff.mp ha
    have haN : a∈N := mem_filter.mpr ⟨haX,h⟩
    exact haY (mem_biUnion.mpr ⟨a,haN,mem_insert_self _ _⟩)
  have hz := keyed_biUnion Z (fun a => {a}) key
    (fun a ha=>singleton_subset_iff.mpr (hX (mem_sdiff.mp ha).1))
    (fun a _ b _ hne=>by simp [hne])
    (fun a ha=>keyed_singleton key (hX (mem_sdiff.mp ha).1) (hZunit a ha))
  have hZcover : Z.biUnion (fun a => {a})=Z := by ext a; simp
  rw [hZcover] at hz
  have hdis : Disjoint Y Z := disjoint_sdiff
  have hU := keyed_union key (hYX.trans hX) (sdiff_subset.trans hX) hdis hY hz
  have hcover : Y∪Z=X := by rw [union_comm,show Z=X\Y from rfl,sdiff_union_of_subset hYX]
  rwa [hcover] at hU

#print axioms keyed_layer_matching
end MatchedKeyedLayer
