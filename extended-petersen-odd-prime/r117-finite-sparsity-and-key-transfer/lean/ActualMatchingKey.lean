/- SPDX-License-Identifier: MIT -/
import EqualSupportMatching

namespace ActualMatchingKey
open Finset EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG
open CompositeKeyedLayer CompositeVariablePairGraph AllKeyedLayerTransfer
abbrev V (k : ℕ) := ZMod (4*k+1)

/-- Actual duplicate-free rainbow matchings on a common support for the
two complementary reduced direction layers. No cyclic-order assumption. -/
structure Key (k : ℕ) (R : Finset (V k)) where
  d : Bool → Fin k → V k
  m : Bool → Fin k × Bool → V k
  d_inj : Function.Injective (fun p : Bool×Fin k=>d p.1 p.2)
  d_mem : ∀ b i,d b i∈positiveLengths (4*k+1)
  d_onto : ∀ x∈positiveLengths (4*k+1),∃ b i,d b i=x
  m_inj : ∀ b,Function.Injective (m b)
  same_support : Set.range (m false)=Set.range (m true)
  edge_ok : ∀ b i,s(m b (i,false),m b (i,true))∈edgeOrbit (d b i)
  left_eq : slotLengthSet (d false)=R

def layerNat {k : ℕ} {R : Finset (V k)} (K : Key k R) (b : Bool) : Finset ℕ :=
  univ.image (fun i=>(K.d b i).val)

theorem layerNat_subset {k : ℕ} {R : Finset (V k)} (K : Key k R) (b : Bool) :
    layerNat K b⊆Icc 1 (2*k) :=
  layerLengths_subset k K.d K.d_mem b

theorem layerNat_card {k : ℕ} {R : Finset (V k)} (K : Key k R) (b : Bool) :
    (layerNat K b).card=k :=
  layerLengths_card k K.d K.d_inj b

theorem layer_eq {k : ℕ} {R : Finset (V k)} (K : Key k R) (b : Bool) :
    slotLengthSet (K.d b)=sideLengths R b := by
  cases b
  · exact K.left_eq
  · change slotLengthSet (K.d true)=positiveLengths (4*k+1)\R
    have heq : slotLengthSet (K.d true)=positiveLengths (4*k+1)\slotLengthSet (K.d false) := by
      ext a
      simp only [slotLengthSet,mem_sdiff,mem_image,mem_univ,true_and]
      constructor
      · rintro ⟨i,rfl⟩
        refine ⟨K.d_mem true i,?_⟩
        rintro ⟨j,hj⟩
        exact Bool.false_ne_true (congrArg Prod.fst (K.d_inj (a₁:=(false,j)) (a₂:=(true,i)) hj))
      · rintro ⟨ha,hn⟩
        obtain ⟨b,i,he⟩:=K.d_onto a ha
        cases b
        · exact False.elim (hn ⟨i,he⟩)
        · exact ⟨i,he⟩

    exact heq.trans (congrArg (fun S=>positiveLengths (4*k+1)\S) K.left_eq)

theorem layerNat_eq {k : ℕ} {R : Finset (V k)} (K : Key k R) (b : Bool) :
    layerNat K b=(sideLengths R b).image ZMod.val := by
  rw [←layer_eq K b]
  unfold layerNat slotLengthSet
  rw [image_image]
  rfl

/-- Relate the natural-number population cap to the intrinsic layer
of the graph, not to the enumeration of a supplied key. -/
theorem layerNat_threes {k : ℕ} {R : Finset (V k)} (K : Key k R) (b : Bool) :
    ((layerNat K b).filter (fun a=>3∣a)).card=
    ((sideLengths R b).filter (fun a=>3∣a.val)).card := by
  rw [layerNat_eq K b]
  have he : (((sideLengths R b).image ZMod.val).filter (fun a=>3∣a))=
      (((sideLengths R b).filter (fun a=>3∣a.val)).image ZMod.val) := by
    ext a
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,h3⟩
      exact ⟨z,⟨hz,h3⟩,rfl⟩
    · rintro ⟨z,⟨hz,h3⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,h3⟩
  rw [he,card_image_of_injective _ (ZMod.val_injective _)]

/-- Actual graph transfer for any supplied common-support key whenever
both layers admit the keyed Hamilton decompositions. -/
theorem factors_of_local {k : ℕ} {R : Finset (V k)} (hk : 0<k) (K : Key k R)
    (hL : ∀ b key,KeyedLayer k (layerNat K b) key) :
    HasFactors (extendedPetersen R) (2*k+1) := by
  obtain ⟨f,hf,e,he⟩:=EqualSupportMatching.represent_equal_support K.m K.m_inj K.same_support
  rw [←K.left_eq]
  apply EqualSupportKeyTransfer.equal_support_rainbow_factors k hk K.d hL K.d_inj K.d_mem K.d_onto f hf e
  intro b i
  change s(f (e b (i,false)),f (e b (i,true)))∈edgeOrbit (K.d b i)
  rw [he,he]
  exact K.edge_ok b i

theorem factors_of_allKeyed {k : ℕ} {R : Finset (V k)} (hk : 0<k) (K : Key k R)
    (hL : AllKeyed k) : HasFactors (extendedPetersen R) (2*k+1) :=
  factors_of_local hk K (fun b key=>hL (layerNat K b) (layerNat_subset K b) (layerNat_card K b) key)

theorem class1_of_local {k : ℕ} {R : Finset (V k)} (hk : 0<k) (K : Key k R)
    (hL : ∀ b key,KeyedLayer k (layerNat K b) key) :
    HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  classical
  exact hasFactors_chromaticIndex _ (factors_of_local hk K hL)

theorem class1_of_allKeyed {k : ℕ} {R : Finset (V k)} (hk : 0<k) (K : Key k R)
    (hL : AllKeyed k) : HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  classical
  exact hasFactors_chromaticIndex _ (factors_of_allKeyed hk K hL)

#print axioms layerNat_subset
#print axioms layerNat_card
#print axioms layer_eq
#print axioms layerNat_eq
#print axioms layerNat_threes
#print axioms factors_of_local
#print axioms factors_of_allKeyed
#print axioms class1_of_local
#print axioms class1_of_allKeyed
end ActualMatchingKey
