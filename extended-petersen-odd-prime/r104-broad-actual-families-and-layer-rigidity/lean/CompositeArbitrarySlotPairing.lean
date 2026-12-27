/- SPDX-License-Identifier: MIT -/
import CompositeCompatibleKeyedLayer

namespace CompositeArbitrarySlotPairing
open Finset EPGGraph EPGOrbit EPGHole EPGGeneral OddEPG
open CompositeWholeBlockRanks CompositeKeyedLayer CompositePairCycles CompositeAbstractKeyedEPG
abbrev V (k : ℕ) := ZMod (4*k+1)

def slotBlock (k j : ℕ) : Finset (Fin k) :=
  (univ : Finset (Fin k)).filter (fun i=>i.val/2=j)

theorem slotBlock_pair (k j : ℕ) (hj : j<k/2) :
    slotBlock k j={⟨2*j,by omega⟩,⟨2*j+1,by omega⟩} := by
  ext i
  simp only [slotBlock,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,Fin.ext_iff]
  omega

theorem slotBlock_cover (k : ℕ) (he : k%2=0) :
    (range (k/2)).biUnion (slotBlock k) = univ := by
  ext i
  simp only [mem_biUnion,mem_range,slotBlock,mem_filter,mem_univ,true_and,iff_true]
  exact ⟨i.val/2,by have := i.isLt; omega,rfl⟩

theorem slotBlock_disjoint (k i j : ℕ) (hn : i≠j) :
    Disjoint (slotBlock k i) (slotBlock k j) := by
  apply disjoint_left.mpr
  intro a ha hb
  simp only [slotBlock,mem_filter,mem_univ,true_and] at ha hb
  omega

def SlotsCompatible (k : ℕ) (d : Bool→Fin k→V k) : Prop :=
  ∀ j (hj : j<k/2) (b : Bool),
    (4*k+1).gcd ((d b ⟨2*j,by omega⟩).val.gcd (d b ⟨2*j+1,by omega⟩).val)=1

theorem slot_keyed_layer (k : ℕ) (hk : 0<k) (he : k%2=0)
    (d : Bool→Fin k→V k) (hg : SlotsCompatible k d)
    (hi : Function.Injective (fun p : Bool×Fin k=>d p.1 p.2))
    (hmem : ∀ b i,d b i∈positiveLengths (4*k+1)) (b : Bool) (key : ℕ→V k) :
    KeyedLayer k ((univ : Finset (Fin k)).image (fun i=>(d b i).val)) key := by
  let B := fun j=> (slotBlock k j).image (fun i=>(d b i).val)
  have hpos (i : Fin k) : (d b i).val∈Icc 1 (2*k) := by
    have hh := (mem_positiveLengths_iff _).mp (hmem b i)
    exact mem_Icc.mpr ⟨hh.1,by omega⟩
  have hInj : Function.Injective (fun i : Fin k=>(d b i).val) := by
    intro i j hh
    have hh' := hi (a₁:=(b,i)) (a₂:=(b,j)) (ZMod.val_injective _ hh)
    exact congrArg Prod.snd hh'
  have hB (j : ℕ) : B j⊆Icc 1 (2*k) := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact hpos i
  have hD (i j : ℕ) (hn : i≠j) : Disjoint (B i) (B j) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨r,hr,he⟩ := mem_image.mp ha
    obtain ⟨s,hs,hf⟩ := mem_image.mp hb
    have hrs := hInj (he.trans hf.symm)
    subst s
    exact disjoint_left.mp (slotBlock_disjoint k i j hn) hr hs
  have hK (j : ℕ) (hj : j∈range (k/2)) : KeyedLayer k (B j) key := by
    have hj' := mem_range.mp hj
    let i : Fin k:=⟨2*j,by omega⟩
    let l : Fin k:=⟨2*j+1,by omega⟩
    have hne : i≠l := by intro hc; have hh:=congrArg Fin.val hc; dsimp [i,l] at hh; omega
    change KeyedLayer k ((slotBlock k j).image (fun i=>(d b i).val)) key
    rw [slotBlock_pair k j hj']
    change KeyedLayer k (({i,l}:Finset (Fin k)).image (fun i=>(d b i).val)) key
    simp only [image_insert,image_singleton]
    exact keyed_pair hk (CompositeOddBFMActual.bfm_actual k hk) key (hpos i) (hpos l)
      (fun hh=>hne (hInj hh)) (hg j hj' b)
  have hmain := keyed_biUnion (range (k/2)) B key
    (fun j _=>hB j) (fun i _ j _ hn=>hD i j hn) hK
  have hcover : (range (k/2)).biUnion B=(univ : Finset (Fin k)).image (fun i=>(d b i).val) := by
    ext a
    constructor
    · intro ha
      obtain ⟨j,_,ha⟩ := mem_biUnion.mp ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    · intro ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      have hj : i.val/2∈range (k/2) := mem_range.mpr (by have := i.isLt; omega)
      exact mem_biUnion.mpr ⟨i.val/2,hj,mem_image.mpr ⟨i,by simp [slotBlock],rfl⟩⟩
  rwa [hcover] at hmain

theorem slot_paired_rainbow (k : ℕ) (hk : 0<k) (he : k%2=0)
    (d : Bool→Fin k→V k) (hg : SlotsCompatible k d)
    (hi : Function.Injective (fun p : Bool × Fin k => d p.1 p.2))
    (hmem : ∀ b i, d b i∈positiveLengths (4*k+1))
    (honto : ∀ x∈positiveLengths (4*k+1), ∃ b i,d b i=x)
    (f : Fin (2*k) → V k) (hf : Function.Injective f)
    (hkey : ∀ b i, s((pairForSide f b i).1,(pairForSide f b i).2)∈edgeOrbit (d b i)) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (d false))) (2*k+1) := by
  apply keyed_rainbow_chromaticIndex k hk d _ hi hmem honto f hf hkey
  intro b key
  exact slot_keyed_layer k hk he d hg hi hmem b key

#print axioms slotBlock_pair
#print axioms slotBlock_cover
#print axioms slotBlock_disjoint
#print axioms slot_keyed_layer
#print axioms slot_paired_rainbow
end CompositeArbitrarySlotPairing
