/- SPDX-License-Identifier: MIT -/
import ThreeRectangleGeneral
import CompositeVariablePairGraph

namespace KeyedTripleMerge
open Finset EPGOrbit EPGGeneral CompositeKeyedLayer
open CompositeVariablePairCapacity CompositeVariablePairGraph ThreeRectangleGeneral
abbrev V (k : ℕ) := ZMod (4*k+1)

/-- Equal disjoint buckets of units and two gcd-three directions may be
allocated to disjoint keyed triple blocks, then assembled exactly. -/
theorem keyed_triple_buckets (k : ℕ) (hk : 1≤k) (U A D : Finset ℕ)
    (hU : U⊆Icc 1 (2*k)) (hA : A⊆Icc 1 (2*k)) (hD : D⊆Icc 1 (2*k))
    (hUA : Disjoint U A) (hUD : Disjoint U D) (hAD : Disjoint A D)
    (hcardA : U.card=A.card) (hcardD : U.card=D.card)
    (hunit : ∀ a∈U,(4*k+1).Coprime a)
    (hgA : ∀ a∈A,(4*k+1).gcd a=3)
    (hgD : ∀ a∈D,(4*k+1).gcd a=3) (key : ℕ→V k) :
    KeyedLayer k (U∪A∪D) key := by
  classical
  let e : U≃A := Finset.equivOfCardEq hcardA
  let f : U≃D := Finset.equivOfCardEq hcardD
  let B : U→Finset ℕ := fun a=>{a.val,(e a).val,(f a).val}
  have hsub (a : U) : B a⊆Icc 1 (2*k) := by
    intro x hx
    simp only [B,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact hU a.property
    · exact hA (e a).property
    · exact hD (f a).property
  have hdis (a b : U) (hne : a≠b) : Disjoint (B a) (B b) := by
    apply disjoint_left.mpr
    intro x hx hy
    simp only [B,mem_insert,mem_singleton] at hx hy
    rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy
    · exact hne (Subtype.ext (hx.symm.trans hy))
    · exact disjoint_left.mp hUA (hx ▸ a.property) (hy ▸ (e b).property)
    · exact disjoint_left.mp hUD (hx ▸ a.property) (hy ▸ (f b).property)
    · exact disjoint_left.mp hUA (hy ▸ b.property) (hx ▸ (e a).property)
    · exact hne (e.injective (Subtype.ext (hx.symm.trans hy)))
    · exact disjoint_left.mp hAD (hx ▸ (e a).property) (hy ▸ (f b).property)
    · exact disjoint_left.mp hUD (hy ▸ b.property) (hx ▸ (f a).property)
    · exact disjoint_left.mp hAD (hy ▸ (e b).property) (hx ▸ (f a).property)
    · exact hne (f.injective (Subtype.ext (hx.symm.trans hy)))
  have hloc (a : U) : KeyedLayer k (B a) key := by
    exact keyed_three_block k a.val (e a).val (f a).val hk
      (hU a.property) (hA (e a).property) (hD (f a).property)
      (fun hh=>disjoint_left.mp hUA a.property (hh ▸ (e a).property))
      (fun hh=>disjoint_left.mp hUD a.property (hh ▸ (f a).property))
      (fun hh=>disjoint_left.mp hAD (e a).property (hh ▸ (f a).property))
      (hunit _ a.property) (hgA _ (e a).property) (hgD _ (f a).property) key
  have hmerge := keyed_biUnion (univ : Finset U) B key (fun a _=>hsub a)
    (fun a _ b _ hne=>hdis a b hne) (fun a _=>hloc a)
  have hcover : (univ : Finset U).biUnion B=U∪A∪D := by
    ext x
    simp only [mem_biUnion,mem_univ,true_and,B,mem_insert,mem_singleton,mem_union]
    constructor
    · rintro ⟨a,h|h|h⟩
      · exact Or.inl (Or.inl (h ▸ a.property))
      · exact Or.inl (Or.inr (h ▸ (e a).property))
      · exact Or.inr (h ▸ (f a).property)
    · rintro ((hu|ha)|hd)
      · exact ⟨⟨x,hu⟩,Or.inl rfl⟩
      · obtain ⟨a,ha⟩ := e.surjective ⟨x,ha⟩
        exact ⟨a,Or.inr (Or.inl (congrArg Subtype.val ha).symm)⟩
      · obtain ⟨a,ha⟩ := f.surjective ⟨x,hd⟩
        exact ⟨a,Or.inr (Or.inr (congrArg Subtype.val ha).symm)⟩
  rwa [hcover] at hmerge

/-- Equal disjoint buckets with compatible cross gcd admit a genuine
keyed layer of pairs (no reserve required). -/
theorem keyed_pair_buckets (k : ℕ) (hk : 1≤k) (L R : Finset ℕ)
    (hL : L⊆Icc 1 (2*k)) (hR : R⊆Icc 1 (2*k))
    (hLR : Disjoint L R) (hcard : L.card=R.card)
    (hcop : ∀ a∈L,∀ b∈R,(4*k+1).Coprime (a.gcd b)) (key : ℕ→V k) :
    KeyedLayer k (L∪R) key := by
  classical
  apply keyed_layer_of_grouping k (by omega) _ (union_subset hL hR) _ key
  have he : (L∪R).card%2=0 := by rw [card_union_of_disjoint hLR,hcard]; omega
  refine ⟨∅,L,R,empty_subset _,by simp [he],by simp,by simp,hLR,
      Finset.equivOfCardEq hcard,?_⟩
  intro a
  exact (hcop _ a.property _ (Finset.equivOfCardEq hcard a).property).gcd_eq_one

#print axioms keyed_triple_buckets
#print axioms keyed_pair_buckets
end KeyedTripleMerge
