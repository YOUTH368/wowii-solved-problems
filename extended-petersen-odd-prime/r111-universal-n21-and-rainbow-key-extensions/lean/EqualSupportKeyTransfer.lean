/- SPDX-License-Identifier: MIT -/
import EqualSupportKeyCyclic

namespace EqualSupportKeyTransfer
open Finset EPGOrbit EPGGeneral EPGHole EPGGraph OddEPG
open CompositeKeyedLayer CompositeAbstractKeyedEPG CompositeVariablePairGraph AllKeyedLayerTransfer SemiprimeKeyedGraph
open EqualSupportKeyPaths
abbrev V (k : ℕ) := ZMod (4*k+1)

theorem equal_support_rainbow_factors (k : ℕ) (hk : 0<k)
    (d : Bool → Fin k → V k)
    (hL : ∀ b key, KeyedLayer k ((univ : Finset (Fin k)).image (fun i=>(d b i).val)) key)
    (hi : Function.Injective (fun p : Bool × Fin k => d p.1 p.2))
    (hmem : ∀ b i, d b i∈positiveLengths (4*k+1))
    (honto : ∀ x∈positiveLengths (4*k+1), ∃ b i,d b i=x)
    (f : Fin (2*k) → V k) (hf : Function.Injective f)
    (e : Bool → Fin k × Bool ≃ Fin (2*k))
    (hkey : ∀ b i, s((keyPair k f e b i).1,(keyPair k f e b i).2) ∈ edgeOrbit (d b i)) :
    HasFactors (extendedPetersen (slotLengthSet (d false))) (2*k+1) := by
  classical
  let R := slotLengthSet (d false)
  have hR : R⊆positiveLengths (4*k+1) := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact hmem false i
  have hComplement : slotLengthSet (d true)=positiveLengths (4*k+1)\R := by
    ext a
    simp only [R,slotLengthSet,mem_sdiff,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      refine ⟨hmem true i,?_⟩
      rintro ⟨j,hj⟩
      exact Bool.false_ne_true (congrArg Prod.fst (hi (a₁:=(false,j)) (a₂:=(true,i)) hj))
    · rintro ⟨ha,hn⟩
      obtain ⟨b,i,he⟩ := honto a ha
      cases b
      · exact False.elim (hn ⟨i,he⟩)
      · exact ⟨i,he⟩
  have hSide (b : Bool) : slotLengthSet (d b)=sideLengths R b := by cases b; rfl; exact hComplement
  let x := fun b i => (orientPair (d b i) (keyPair k f e b i)).1
  have allLayers (b : Bool) := keyed_slot_layer_of k hk (d b) (x b)
    (fun i j he => congrArg Prod.snd (hi (a₁:=(b,i)) (a₂:=(b,j)) he))
    (hmem b) (hL b)
  choose c hc hkMem hnd hcov using allLayers
  have hkey' (b i) : s((orientPair (d b i) (keyPair k f e b i)).1,
      (orientPair (d b i) (keyPair k f e b i)).2)∈cyclicOrderCover (c b i) := by
    rw [orientPair_difference _ _ (hkey b i)]
    exact hkMem b i
  have hraw (b i) : s((keyPair k f e b i).1,(keyPair k f e b i).2)∈cyclicOrderCover (c b i) := by
    have h := hkey' b i
    unfold orientPair at h
    split at h
    · exact h
    · rw [Sym2.eq_swap] at h
      exact h
  exact equal_support_cyclicHamilton_factors k (by omega) R hR e f hf c hc hraw
    (fun b => hnd b) (fun b => (hcov b).trans (congrArg edgeCover (hSide b)))

theorem semiprime_equal_support_factors (k q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*k+1=3*q) (d : Bool→Fin k→V k)
    (hi : Function.Injective (fun p : Bool×Fin k=>d p.1 p.2))
    (hmem : ∀ b i,d b i∈positiveLengths (4*k+1))
    (honto : ∀ x∈positiveLengths (4*k+1),∃ b i,d b i=x)
    (f : Fin (2*k)→V k) (hf : Function.Injective f)
    (e : Bool → Fin k × Bool ≃ Fin (2*k))
    (hkey : ∀ b i,s((keyPair k f e b i).1,(keyPair k f e b i).2)∈edgeOrbit (d b i)) :
    HasFactors (extendedPetersen (slotLengthSet (d false))) (2*k+1) := by
  apply equal_support_rainbow_factors k (by omega) d _ hi hmem honto f hf e hkey
  intro b key
  exact semiprime_all_keyed k q hq hq7 hn _ (layerLengths_subset k d hmem b)
    (layerLengths_card k d hi b) key

#print axioms equal_support_rainbow_factors
#print axioms semiprime_equal_support_factors
end EqualSupportKeyTransfer
