/- SPDX-License-Identifier: MIT -/
import OddResidualBlocks

namespace OddLocalDecomposition
open Finset AdjPairPartition AdjPairGrouping OddAbsorberActual OddAbsorberMatching OddAbsorberResidual OddResidualActual OddResidualBlocks EPGOrbit

def dirSet6 {k : ℕ} (top x y : Fin k) (p : Fin 6→Fin 6) : Finset (Fin (2*k)) :=
  univ.image (localLabel top x y ∘ p)

def dirSet4 {k : ℕ} (D : Bool→Fin 2→Fin (2*k)) : Finset (Fin (2*k)) :=
  univ.image (fun p : Bool×Fin 2=>D p.1 p.2)

theorem dirSet6_eq {k : ℕ} (top x y : Fin k) (p : Fin 6→Fin 6) (hp : Function.Surjective p) :
    dirSet6 top x y p=removedLabels top x y := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,_,rfl⟩:=mem_image.mp hz
    exact mem_image.mpr ⟨p i,mem_univ _,rfl⟩
  · intro hz
    obtain ⟨i,_,rfl⟩:=mem_image.mp hz
    obtain ⟨j,hj⟩:=hp i
    exact mem_image.mpr ⟨j,mem_univ _,by simp [Function.comp_apply,hj]⟩

theorem residual_union_image {k l : ℕ} (r : Fin l→Fin k) (π : Fin l→Fin l)
    (hπ : Function.Involutive π) (hn : ∀ i,π i≠i) :
    (univ : Finset (reps π)).biUnion (fun i=>pairLabels (r i.val) (r (π i.val)))=
      univ.image (residualDir r) := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hz
    rw [pairLabels_image] at hi
    obtain ⟨a,_,rfl⟩:=mem_image.mp hi
    exact mem_image.mpr ⟨a,mem_univ _,rfl⟩
  · intro hz
    obtain ⟨a,_,rfl⟩:=mem_image.mp hz
    obtain ⟨i,hi,ha⟩:=rep_cover π hπ hn a
    exact mem_biUnion.mpr ⟨⟨i,hi⟩,mem_univ _,by rw [pairLabels_image];exact mem_image.mpr ⟨a,ha,rfl⟩⟩

/-- Complete local direction decomposition for odd k: one winding C6 and
a collection of actual C4 blocks. Their direction sets partition all folded
lengths and the two matching layers agree on support within each block.
Pairwise *vertex* disjoint translated supports remain a separate problem. -/
theorem odd_local_decomposition {k : ℕ} (hk : Odd k) (hk3 : 3≤k)
    (S : Finset (Fin (2*k))) (hS : S.card=k) :
    let top : Fin k := ⟨k-1,by omega⟩
    ∃ (x y : Fin k) (p : Fin 6→Fin 6) (M6 : Bool→Fin 3×Bool→OddAbsorberCycle.V k)
      (r : Fin (k-3)→Fin k) (π : Fin (k-3)→Fin (k-3))
      (D : (reps π)→Bool→Fin 2→Fin (2*k))
      (M : (reps π)→Bool→Fin 2×Bool→OddAbsorberCycle.V k),
      x < y ∧ y < top ∧ Function.Bijective p ∧
      (∀ b,Function.Injective (M6 b)) ∧ Set.range (M6 false)=Set.range (M6 true) ∧
      (∀ i,localLabel top x y (p i)∈S ↔ i.val%2=0) ∧
      (∀ b i,s(M6 b (i,false),M6 b (i,true))∈edgeOrbit
        ((((localLabel top x y (p (start6 b i))).val+1:ℕ)):OddAbsorberCycle.V k)) ∧
      (∀ i,Function.Injective (fun q : Bool×Fin 2=>D i q.1 q.2)) ∧
      (∀ i b j,D i b j∈S ↔ b=false) ∧
      (∀ i b,Function.Injective (M i b)) ∧
      (∀ i,Set.range (M i false)=Set.range (M i true)) ∧
      (∀ i b j,s(M i b (j,false),M i b (j,true))∈edgeOrbit (((D i b j).val+1:ℕ):OddAbsorberCycle.V k)) ∧
      (∀ i,Disjoint (dirSet6 top x y p) (dirSet4 (D i))) ∧
      (∀ i j,i≠j→Disjoint (dirSet4 (D i)) (dirSet4 (D j))) ∧
      dirSet6 top x y p ∪ (univ : Finset (reps π)).biUnion (fun i=>dirSet4 (D i))=univ := by
  let top : Fin k := ⟨k-1,by omega⟩
  obtain ⟨x,y,p,M6,r,π,hxy,hyt,hp,hM6,hR6,hc6,he6,hrI,hD,hDIm,hπ,hfix,hbal⟩:=
    residual_partition_grouping hk hk3 S hS
  have hex (i : reps π) := local_pair_block (r i.val) (r (π i.val))
    (fun he=>hfix i.val (hrI he).symm) S (hbal i.val)
  choose D M hI hCover hColor hM hRange hEdge using hex
  have hEq (i : reps π) : dirSet4 (D i)=pairLabels (r i.val) (r (π i.val)) := hCover i
  refine ⟨x,y,p,M6,r,π,D,M,hxy,hyt,hp,hM6,hR6,hc6,he6,hI,hColor,hM,hRange,hEdge,?_,?_,?_⟩
  · intro i
    rw [dirSet6_eq top x y p hp.surjective,hEq,pairLabels_image]
    rw [disjoint_left]
    intro a ha hb
    have hR : a∈univ.image (residualDir r) := by
      obtain ⟨z,_,rfl⟩:=mem_image.mp hb
      exact mem_image.mpr ⟨z,mem_univ _,rfl⟩
    rw [hDIm] at hR
    exact (mem_compl.mp hR) ha
  · intro i j hne
    rw [hEq,hEq]
    exact residual_blocks_disjoint r hrI π hπ i.val j.val i.property j.property
      (fun he=>hne (Subtype.ext he))
  · have hU : (univ : Finset (reps π)).biUnion (fun i=>dirSet4 (D i))=
        (univ : Finset (reps π)).biUnion (fun i=>pairLabels (r i.val) (r (π i.val))) :=
      biUnion_congr rfl (fun i _=>hEq i)
    rw [dirSet6_eq top x y p hp.surjective,hU,residual_union_image r π hπ hfix,hDIm]
    exact union_compl _

#print axioms dirSet6_eq
#print axioms residual_union_image
#print axioms odd_local_decomposition
end OddLocalDecomposition
