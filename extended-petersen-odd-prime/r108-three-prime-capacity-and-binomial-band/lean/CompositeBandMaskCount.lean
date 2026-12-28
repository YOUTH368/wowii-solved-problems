/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

namespace CompositeBandMaskCount
open Finset
open scoped BigOperators

def active (A B T : Finset ℕ) : Finset ℕ := (A∩T)∪(B\T)
def reconstruct (A B Y Z : Finset ℕ) : Finset ℕ := (A∩Y)∪(B\Y)∪Z

theorem active_subset (A B T : Finset ℕ) : active A B T⊆A∪B := by
  exact union_subset (inter_subset_left.trans subset_union_left) (sdiff_subset.trans subset_union_right)

theorem reconstruct_subset (A B C Y Z : Finset ℕ) (hz : Z⊆C) :
    reconstruct A B Y Z⊆A∪B∪C := by
  exact union_subset ((active_subset A B Y).trans subset_union_left) (hz.trans subset_union_right)

theorem active_reconstruct (A B C Y Z : Finset ℕ)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hy : Y⊆A∪B) (hz : Z⊆C) : active A B (reconstruct A B Y Z)=Y := by
  ext i
  simp only [active,reconstruct,mem_union,mem_inter,mem_sdiff]
  have h1 : i∈Y → i∈A∨i∈B := fun h=>mem_union.mp (hy h)
  have h2 : i∈Z → i∈C := fun h=>hz h
  have h3 : i∈A → i∈B → False := fun ha hb => disjoint_left.mp hab ha hb
  have h4 : i∈A → i∈C → False := fun ha hc => disjoint_left.mp hac ha hc
  have h5 : i∈B → i∈C → False := fun hb hc => disjoint_left.mp hbc hb hc
  tauto

theorem reconstruct_neutral (A B C Y Z : Finset ℕ)
    (hac : Disjoint A C) (hbc : Disjoint B C) (hz : Z⊆C) :
    reconstruct A B Y Z∩C=Z := by
  ext i
  simp only [reconstruct,mem_union,mem_inter,mem_sdiff]
  have h2 : i∈Z → i∈C := fun h=>hz h
  have h4 : i∈A → i∈C → False := fun ha hc => disjoint_left.mp hac ha hc
  have h5 : i∈B → i∈C → False := fun hb hc => disjoint_left.mp hbc hb hc
  tauto

theorem reconstruct_active (A B C T : Finset ℕ)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (ht : T⊆A∪B∪C) : reconstruct A B (active A B T) (T∩C)=T := by
  ext i
  simp only [active,reconstruct,mem_union,mem_inter,mem_sdiff]
  have h1 : i∈T → (i∈A∨i∈B)∨i∈C := fun h=> (mem_union.mp (ht h)).imp_left mem_union.mp
  have h3 : i∈A → i∈B → False := fun ha hb => disjoint_left.mp hab ha hb
  have h4 : i∈A → i∈C → False := fun ha hc => disjoint_left.mp hac ha hc
  have h5 : i∈B → i∈C → False := fun hb hc => disjoint_left.mp hbc hb hc
  tauto

def activeBand (D : Finset ℕ) (P : ℕ→Prop) [DecidablePred P] : Finset (Finset ℕ) :=
  D.powerset.filter (fun Y=>P Y.card)

def bandMasks (A B C : Finset ℕ) (P : ℕ→Prop) [DecidablePred P] : Finset (Finset ℕ) :=
  ((A∪B∪C).powerset).filter (fun T=>P (active A B T).card)

theorem activeBand_card (D : Finset ℕ) (P : ℕ→Prop) [DecidablePred P] :
    (activeBand D P).card=∑ s∈(range (D.card+1)).filter P,D.card.choose s := by
  let S := (range (D.card+1)).filter P
  have he : activeBand D P=S.biUnion (fun s=>D.powersetCard s) := by
    ext T
    simp only [activeBand,S,mem_filter,mem_powerset,mem_biUnion,mem_range,mem_powersetCard]
    constructor
    · intro h
      exact ⟨T.card,⟨by have := card_le_card h.1; omega,h.2⟩,h.1,rfl⟩
    · rintro ⟨s,hs,ht,hc⟩
      exact ⟨ht,hc.symm ▸ hs.2⟩
  rw [he,card_biUnion]
  · exact sum_congr rfl (fun s _=>card_powersetCard s D)
  · intro i hi j hj hne
    apply disjoint_left.mpr
    intro T ht hu
    exact hne ((mem_powersetCard.mp ht).2.symm.trans (mem_powersetCard.mp hu).2)

theorem bandMasks_image (A B C : Finset ℕ) (P : ℕ→Prop) [DecidablePred P]
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) :
    bandMasks A B C P=
      (activeBand (A∪B) P ×ˢ C.powerset).image (fun p=>reconstruct A B p.1 p.2) := by
  ext T
  simp only [bandMasks,mem_filter,mem_powerset,mem_image,mem_product,activeBand]
  constructor
  · intro h
    refine ⟨(active A B T,T∩C),⟨⟨active_subset A B T,h.2⟩,inter_subset_right⟩,?_⟩
    exact reconstruct_active A B C T hab hac hbc h.1
  · rintro ⟨⟨Y,Z⟩,⟨⟨hy,hp⟩,hz⟩,rfl⟩
    exact ⟨reconstruct_subset A B C Y Z hz, by rw [active_reconstruct A B C Y Z hab hac hbc hy hz]; exact hp⟩

theorem reconstruct_inj (A B C : Finset ℕ) (P : ℕ→Prop) [DecidablePred P]
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) :
    Set.InjOn (fun p : Finset ℕ×Finset ℕ=>reconstruct A B p.1 p.2)
      ↑(activeBand (A∪B) P ×ˢ C.powerset) := by
  intro p hp q hq he
  obtain ⟨hp1,hp2⟩ := mem_product.mp hp
  obtain ⟨hq1,hq2⟩ := mem_product.mp hq
  have py := mem_powerset.mp (mem_filter.mp hp1).1
  have qy := mem_powerset.mp (mem_filter.mp hq1).1
  have pz := mem_powerset.mp hp2
  have qz := mem_powerset.mp hq2
  apply Prod.ext
  · have h := congrArg (active A B) he
    simpa only [active_reconstruct A B C _ _ hab hac hbc py pz,
      active_reconstruct A B C _ _ hab hac hbc qy qz] using h
  · have h := congrArg (fun T=>T∩C) he
    simpa only [reconstruct_neutral A B C _ _ hac hbc pz,
      reconstruct_neutral A B C _ _ hac hbc qz] using h

theorem bandMasks_card (A B C : Finset ℕ) (P : ℕ→Prop) [DecidablePred P]
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) :
    (bandMasks A B C P).card=2^C.card * (∑ s∈(range ((A∪B).card+1)).filter P,(A.card+B.card).choose s) := by
  rw [bandMasks_image A B C P hab hac hbc,
    card_image_of_injOn (reconstruct_inj A B C P hab hac hbc),
    card_product,card_powerset,activeBand_card,mul_comm,card_union_of_disjoint hab]

#print axioms active_subset
#print axioms reconstruct_subset
#print axioms active_reconstruct
#print axioms reconstruct_neutral
#print axioms reconstruct_active
#print axioms activeBand_card
#print axioms bandMasks_image
#print axioms reconstruct_inj
#print axioms bandMasks_card
end CompositeBandMaskCount
