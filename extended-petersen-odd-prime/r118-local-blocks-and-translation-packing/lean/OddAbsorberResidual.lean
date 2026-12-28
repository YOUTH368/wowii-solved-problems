/- SPDX-License-Identifier: MIT -/
import OddAbsorberMatching
import Mathlib.Data.Finset.Card

namespace OddAbsorberResidual
open Finset AdjPairPartition OddAbsorberActual OddAbsorberMatching EPGOrbit

def removedPairs {k : ℕ} (top x y : Fin k) : Finset (Fin k) := {top,x,y}

def removedLabels {k : ℕ} (top x y : Fin k) : Finset (Fin (2*k)) :=
  univ.image (localLabel top x y)

def remainingPairs {k : ℕ} (top x y : Fin k) : Finset (Fin k) :=
  (removedPairs top x y)ᶜ

theorem removedPairs_card {k : ℕ} (top x y : Fin k) (hxy : x < y) (hyt : y < top) :
    (removedPairs top x y).card=3 := by
  have htX : top≠x := ne_of_gt (hxy.trans hyt)
  have htY : top≠y := ne_of_gt hyt
  have hxY : x≠y := ne_of_lt hxy
  simp [removedPairs,htX,htY,hxY]

theorem removedLabels_card {k : ℕ} (top x y : Fin k) (hxy : x < y) (hyt : y < top) :
    (removedLabels top x y).card=6 := by
  unfold removedLabels
  rw [card_image_of_injective _ (localLabel_inj top x y hxy hyt),card_univ,Fintype.card_fin]

theorem remainingPairs_card {k : ℕ} (top x y : Fin k) (hxy : x < y) (hyt : y < top) :
    (remainingPairs top x y).card=k-3 := by
  simp [remainingPairs,card_compl,removedPairs_card top x y hxy hyt]

theorem removedLabel_iff {k : ℕ} (top x y z : Fin k) (b : Bool) :
    label z b∈removedLabels top x y ↔ z∈removedPairs top x y := by
  constructor
  · intro h
    obtain ⟨i,_,he⟩:=mem_image.mp h
    rw [removedPairs,mem_insert,mem_insert,mem_singleton]
    fin_cases i
    · have he' : label top false=label z b := he
      exact Or.inl (label_inj _ _ _ _ he').1.symm
    · have he' : label top true=label z b := he
      exact Or.inl (label_inj _ _ _ _ he').1.symm
    · have he' : label x false=label z b := he
      exact Or.inr (Or.inl (label_inj _ _ _ _ he').1.symm)
    · have he' : label x true=label z b := he
      exact Or.inr (Or.inl (label_inj _ _ _ _ he').1.symm)
    · have he' : label y false=label z b := he
      exact Or.inr (Or.inr (label_inj _ _ _ _ he').1.symm)
    · have he' : label y true=label z b := he
      exact Or.inr (Or.inr (label_inj _ _ _ _ he').1.symm)
  · intro hz
    simp only [removedPairs,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · cases b
      · exact mem_image.mpr ⟨0,mem_univ _,rfl⟩
      · exact mem_image.mpr ⟨1,mem_univ _,rfl⟩
    · cases b
      · exact mem_image.mpr ⟨2,mem_univ _,rfl⟩
      · exact mem_image.mpr ⟨3,mem_univ _,rfl⟩
    · cases b
      · exact mem_image.mpr ⟨4,mem_univ _,rfl⟩
      · exact mem_image.mpr ⟨5,mem_univ _,rfl⟩

/-- Remaining adjacent pairs retain their original indices; the new
indexing is only an enumeration of the untouched pool. -/
noncomputable def residualDir {k l : ℕ} (r : Fin l→Fin k) (a : Fin (2*l)) : Fin (2*k) :=
  label (r ((labelEquiv l).symm a).1) ((labelEquiv l).symm a).2

theorem residualDir_label {k l : ℕ} (r : Fin l→Fin k) (i : Fin l) (b : Bool) :
    residualDir r (label i b)=label (r i) b := by
  unfold residualDir
  have he : label i b=labelEquiv l (i,b) := rfl
  rw [he,Equiv.symm_apply_apply]

theorem residualDir_inj {k l : ℕ} (r : Fin l→Fin k) (hr : Function.Injective r) :
    Function.Injective (residualDir r) := by
  intro a b he
  obtain ⟨i,c,rfl⟩:=label_onto a
  obtain ⟨j,d,rfl⟩:=label_onto b
  rw [residualDir_label,residualDir_label] at he
  obtain ⟨hi,hc⟩:=label_inj _ _ _ _ he
  rw [hr hi,hc]

theorem pair_indexing {k : ℕ} (top x y : Fin k) (hxy : x < y) (hyt : y < top) :
    ∃ r : Fin (k-3)→Fin k, Function.Injective r ∧
      ∀ z, (∃ i,r i=z) ↔ z∈remainingPairs top x y := by
  let e : remainingPairs top x y ≃ Fin (k-3) :=
    (remainingPairs top x y).equivFinOfCardEq (remainingPairs_card top x y hxy hyt)
  let r : Fin (k-3)→Fin k := fun i=>(e.symm i).val
  refine ⟨r,fun i j he=>e.symm.injective (Subtype.ext he),?_⟩
  intro z
  constructor
  · rintro ⟨i,rfl⟩
    exact (e.symm i).property
  · intro hz
    exact ⟨e ⟨z,hz⟩,by simp [r]⟩

theorem residualDir_image {k : ℕ} (top x y : Fin k) (r : Fin (k-3)→Fin k)
    (hr : ∀ z,(∃ i,r i=z) ↔ z∈remainingPairs top x y) :
    univ.image (residualDir r)=(removedLabels top x y)ᶜ := by
  ext a
  obtain ⟨z,b,rfl⟩:=label_onto a
  constructor
  · intro ha
    obtain ⟨u,_,he⟩:=mem_image.mp ha
    obtain ⟨i,c,rfl⟩:=label_onto u
    rw [residualDir_label] at he
    have hz:= (hr z).mp ⟨i,(label_inj _ _ _ _ he).1⟩
    exact mem_compl.mpr (fun h=>mem_compl.mp hz ((removedLabel_iff top x y z b).mp h))
  · intro ha
    have hz : z∈remainingPairs top x y :=
      mem_compl.mpr (fun h=>mem_compl.mp ha ((removedLabel_iff top x y z b).mpr h))
    obtain ⟨i,hi⟩:=(hr z).mpr hz
    exact mem_image.mpr ⟨label i b,mem_univ _,by rw [residualDir_label,hi]⟩

noncomputable def residualSet {k l : ℕ} (r : Fin l→Fin k) (S : Finset (Fin (2*k))) : Finset (Fin (2*l)) :=
  univ.filter (fun a=>residualDir r a∈S)

theorem residualSet_label {k l : ℕ} (r : Fin l→Fin k) (S : Finset (Fin (2*k))) (i : Fin l) (b : Bool) :
    label i b∈residualSet r S ↔ label (r i) b∈S := by
  simp [residualSet,residualDir_label]

theorem residualSet_image {k : ℕ} (top x y : Fin k) (r : Fin (k-3)→Fin k)
    (hr : ∀ z,(∃ i,r i=z) ↔ z∈remainingPairs top x y) (S : Finset (Fin (2*k))) :
    (residualSet r S).image (residualDir r)=S\removedLabels top x y := by
  ext a
  constructor
  · intro ha
    obtain ⟨u,hu,rfl⟩:=mem_image.mp ha
    have hS:=(mem_filter.mp hu).2
    have hR : residualDir r u∈univ.image (residualDir r) := mem_image.mpr ⟨u,mem_univ _,rfl⟩
    rw [residualDir_image top x y r hr] at hR
    exact mem_sdiff.mpr ⟨hS,mem_compl.mp hR⟩
  · intro ha
    obtain ⟨hS,hR⟩:=mem_sdiff.mp ha
    have ha' : a∈univ.image (residualDir r) := by
      rw [residualDir_image top x y r hr]
      exact mem_compl.mpr hR
    obtain ⟨u,_,he⟩:=mem_image.mp ha'
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,he.symm ▸ hS⟩,he⟩

theorem evenPos_card : (univ.filter (fun i : Fin 6=>i.val%2=0)).card=3 := by decide

theorem removed_color_card {k : ℕ} (top x y : Fin k) (hxy : x < y) (hyt : y < top)
    (p : Fin 6→Fin 6) (hp : Function.Bijective p) (S : Finset (Fin (2*k)))
    (hc : ∀ i,localLabel top x y (p i)∈S ↔ i.val%2=0) :
    (S∩removedLabels top x y).card=3 := by
  let E : Finset (Fin 6):=univ.filter (fun i=>i.val%2=0)
  let f := localLabel top x y ∘ p
  have hf : Function.Injective f := (localLabel_inj top x y hxy hyt).comp hp.injective
  have he : E.image f=S∩removedLabels top x y := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,hi,rfl⟩:=mem_image.mp ha
      exact mem_inter.mpr ⟨(hc i).mpr (mem_filter.mp hi).2,mem_image.mpr ⟨p i,mem_univ _,rfl⟩⟩
    · intro ha
      obtain ⟨hs,hr⟩:=mem_inter.mp ha
      obtain ⟨i,_,rfl⟩:=mem_image.mp hr
      obtain ⟨j,hj⟩:=hp.surjective i
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(hc j).mp (hj.symm ▸ hs)⟩,by simp [f,hj]⟩
  rw [←he,card_image_of_injective _ hf,evenPos_card]

theorem residualSet_card {k : ℕ} (top x y : Fin k) (hxy : x < y) (hyt : y < top)
    (p : Fin 6→Fin 6) (hp : Function.Bijective p) (S : Finset (Fin (2*k))) (hS : S.card=k)
    (hc : ∀ i,localLabel top x y (p i)∈S ↔ i.val%2=0)
    (r : Fin (k-3)→Fin k) (hrI : Function.Injective r)
    (hr : ∀ z,(∃ i,r i=z) ↔ z∈remainingPairs top x y) : (residualSet r S).card=k-3 := by
  have hC:=removed_color_card top x y hxy hyt p hp S hc
  have hEq := card_sdiff_add_card_inter S (removedLabels top x y)
  rw [hC,hS] at hEq
  have hIm := congrArg Finset.card (residualSet_image top x y r hr S)
  rw [card_image_of_injective _ (residualDir_inj r hrI)] at hIm
  omega

#print axioms removedPairs_card
#print axioms removedLabels_card
#print axioms remainingPairs_card
#print axioms removedLabel_iff
#print axioms residualDir_label
#print axioms residualDir_inj
#print axioms pair_indexing
#print axioms residualDir_image
#print axioms residualSet_label
#print axioms residualSet_image
#print axioms removed_color_card
#print axioms residualSet_card
end OddAbsorberResidual
