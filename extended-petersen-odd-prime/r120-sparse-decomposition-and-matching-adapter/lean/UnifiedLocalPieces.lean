/- SPDX-License-Identifier: MIT -/
import UnifiedBlockData
import MonoPoolSparse
import MixedFamilyBudget

namespace UnifiedLocalPieces
open Finset EPGOrbit TranslationDegrees ActivePairPools AdjPairPartition
open UnifiedBlockData OddAbsorberActual OddAbsorberMatching
abbrev V (k:ℕ) := ZMod (4*k+1)

noncomputable def monoData {k:ℕ} (P:Finset (Fin k)) (S:Finset (Fin (2*k)))
    (e:bucket P (colorOf S) 2 ≃ bucket P (colorOf S) 0) :
    Data k S (poolDir (bucket P (colorOf S) 2 ∪ bucket P (colorOf S) 0))
      (bucket P (colorOf S) 2) (fun _=>Fin 2) := by
  classical
  let A:=bucket P (colorOf S) 2
  let B:=bucket P (colorOf S) 0
  have hAB : Disjoint A B := bucket_disjoint P _ 2 0 (by decide)
  refine {
    label := fun b i=>MonoPoolInventory.poolLabel e (i.1,b,i.2)
    m := fun i=>MonoActualBlock.matching i.val (e i).val
    U := MonoPoolSparse.support e
    label_inj := ?_
    label_cover := ?_
    color := fun b i=>MonoPoolInventory.pool_color P S e i.1 b i.2
    m_inj := ?_
    support_range := fun i b=>(MonoActualBlock.matching_support i.val (e i).val b).symm
    edge_ok := fun t b i=>MonoActualBlock.matching_edge t.val (e t).val b i
    size := fun t=>by rw [MonoPoolSparse.support_card hAB]; decide
    size_pos := fun t=>by rw [MonoPoolSparse.support_card hAB]; decide }
  · intro p q h
    have hh := MonoPoolInventory.poolLabel_inj hAB e h
    rcases p with ⟨b,⟨t,i⟩⟩
    rcases q with ⟨c,⟨u,j⟩⟩
    change (t,b,i)=(u,c,j) at hh
    cases hh
    rfl
  · intro x
    rw [←MonoPoolInventory.poolLabel_image e]
    constructor
    · intro hx
      obtain ⟨⟨t,b,i⟩,_,rfl⟩:=mem_image.mp hx
      exact ⟨b,⟨t,i⟩,rfl⟩
    · rintro ⟨b,⟨t,i⟩,rfl⟩
      exact mem_image.mpr ⟨(t,b,i),mem_univ _,rfl⟩
  · intro i b
    apply MonoActualBlock.matching_inj
    intro he
    apply disjoint_left.mp hAB i.property
    rw [he]
    exact (e i).property

noncomputable def mixedData {k:ℕ} (P:Finset (Fin k)) (S:Finset (Fin (2*k)))
    (M:Finset (Fin k)) (hM:M=bucket P (colorOf S) 1)
    (σ:Equiv.Perm M) (keep:Fin (M.card/4)→Bool) (hEven:Even M.card)
    (hkeep:MixedFamilyMatching.ValidKeep M σ (fun i=>colorOf S i false) keep) :
    Data k S (poolDir M) (MixedFamilyIndex.Tag M keep) (MixedFamilyIndex.Slot) := by
  classical
  let χ:=fun i:Fin k=>colorOf S i false
  obtain ⟨hi,hC,hcol,hcard,hm,he,hEdge⟩:=MixedFamilyMatching.local_family P S M hM σ keep hEven hkeep
  exact {
    label := MixedFamilyLabels.familyLabel M σ keep χ
    m := MixedFamilyMatching.familyMatch M σ keep χ
    U := MixedFamilyMatching.support M σ keep χ
    label_inj := hi
    label_cover := hC
    color := hcol
    m_inj := hm
    support_range := MixedFamilyMatching.support_range M σ keep χ
    edge_ok := hEdge
    size := fun t=>MixedFamilyBudget.support_size M σ keep χ hkeep t
    size_pos := fun t=>card_pos.mpr (MixedFamilyMatching.support_nonempty M σ keep χ hkeep t) }

noncomputable def oddData {k:ℕ} (S:Finset (Fin (2*k))) (top x y:Fin k)
    (hxy:x<y) (hyt:y<top) (p:Fin 6→Fin 6) (hp:Function.Bijective p)
    (m:Bool→Fin 3×Bool→V k) (hm:∀ b,Function.Injective (m b))
    (he:Set.range (m false)=Set.range (m true))
    (hc:∀ i,localLabel top x y (p i)∈S ↔ i.val%2=0)
    (hEdge:∀ b i,s(m b (i,false),m b (i,true))∈edgeOrbit
        ((((localLabel top x y (p (start6 b i))).val+1:ℕ)):V k)) :
    Data k S (OddLocalDecomposition.dirSet6 top x y p) Unit (fun _=>Fin 3) := by
  classical
  refine {
    label := fun b i=>localLabel top x y (p (start6 b i.2))
    m := fun _=>m
    U := fun _=>univ.image (m false)
    label_inj := ?_
    label_cover := ?_
    color := fun b i=>(hc (start6 b i.2)).trans (match6_color b i.2)
    m_inj := fun _=>hm
    support_range := ?_
    edge_ok := fun _=>hEdge
    size := fun _=>by rw [card_image_of_injective _ (hm false),card_univ];decide
    size_pos := fun _=>by rw [card_image_of_injective _ (hm false),card_univ];decide }
  · intro a b h
    rcases a with ⟨c,⟨⟨⟩,i⟩⟩
    rcases b with ⟨d,⟨⟨⟩,j⟩⟩
    have hh:=hp.injective (localLabel_inj top x y hxy hyt h)
    have hh':i=j ∧ c=d := label_inj i j c d hh
    obtain ⟨rfl,rfl⟩:=hh'
    rfl
  · intro z
    constructor
    · intro hz
      obtain ⟨i,_,rfl⟩:=mem_image.mp hz
      obtain ⟨j,b,hj⟩:=label_onto (k:=3) i
      exact ⟨b,⟨(),j⟩,by rw [show start6 b j=i from hj];rfl⟩
    · rintro ⟨b,i,rfl⟩
      exact mem_image.mpr ⟨start6 b i.2,mem_univ _,rfl⟩
  · intro _ b
    have hRange : (univ.image (m false):Set (V k))=Set.range (m false) := by
      ext z
      simp
    cases b
    · exact hRange
    · exact hRange.trans he

#print axioms monoData
#print axioms mixedData
#print axioms oddData
end UnifiedLocalPieces
