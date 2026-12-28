/- SPDX-License-Identifier: MIT -/
import OddResidualActual
import AdjacentPairBlock

namespace OddResidualBlocks
open Finset AdjPairPartition AdjPairGrouping OddAbsorberActual OddAbsorberMatching OddAbsorberResidual OddResidualActual EPGOrbit

def pairLabels {k : ℕ} (a b : Fin k) : Finset (Fin (2*k)) := block (fun _=>b) a

theorem pairLabels_comm {k : ℕ} (a b : Fin k) : pairLabels a b=pairLabels b a := by
  ext z
  obtain ⟨j,t,rfl⟩:=label_onto z
  simp only [pairLabels,mem_block]
  exact or_comm

theorem block_order {k : ℕ} (T S : Finset (Fin (2*k))) (hT : T.card=4)
    (hS : (T.filter (·∈S)).card=2) :
    ∃ d : Bool → Fin 2 → Fin (2*k),
      Function.Injective (fun p : Bool×Fin 2=>d p.1 p.2) ∧
      (∀ b i,d b i∈T ∧ (d b i∈S ↔ b=false)) ∧
      ∀ a∈T,∃ b i,d b i=a := by
  classical
  let A:=T.filter (·∈S)
  let C:=T.filter (·∉S)
  have hAC : A.card+C.card=T.card := card_filter_add_card_filter_not _
  have hA : A.card=2 := hS
  have hC : C.card=2 := by omega
  let e : A ≃ Fin 2 := A.equivFinOfCardEq hS
  let f : C ≃ Fin 2 := C.equivFinOfCardEq hC
  let d : Bool → Fin 2 → Fin (2*k) := fun b i => if b then (f.symm i).val else (e.symm i).val
  have hmem (b : Bool) (i : Fin 2) : d b i∈T ∧ (d b i∈S ↔ b=false) := by
    cases b
    · have hx:=mem_filter.mp (e.symm i).property
      simpa [d] using hx
    · have hx:=mem_filter.mp (f.symm i).property
      simpa [d] using hx
  refine ⟨d,?_,hmem,?_⟩
  · rintro ⟨b,i⟩ ⟨c,j⟩ he
    change d b i=d c j at he
    have hb : b=c := by
      have hx:=(hmem b i).2
      have hy:=(hmem c j).2
      rw [he] at hx
      cases b <;> cases c <;> simp_all
    subst c
    cases b
    · have h : (e.symm i).val=(e.symm j).val := he
      exact Prod.ext rfl (e.symm.injective (Subtype.ext h))
    · have h : (f.symm i).val=(f.symm j).val := he
      exact Prod.ext rfl (f.symm.injective (Subtype.ext h))
  · intro a ha
    by_cases hs : a∈S
    · exact ⟨false,e ⟨a,mem_filter.mpr ⟨ha,hs⟩⟩,by simp [d]⟩
    · exact ⟨true,f ⟨a,mem_filter.mpr ⟨ha,hs⟩⟩,by simp [d]⟩

theorem block_nat_labels {k : ℕ} (p : Fin k→Fin k) (r : Fin k)
    (d : Bool → Fin 2 → Fin (2*k))
    (hmem : ∀ b i,d b i∈block p r) (honto : ∀ a∈block p r,∃ b i,d b i=a) :
    (univ.image (fun q : Bool×Fin 2 => (d q.1 q.2).val+1)) =
      AdjacentPairBlock.pairSet (2*r.val+1) (2*(p r).val+1) := by
  ext a
  constructor
  · intro h
    obtain ⟨⟨b,i⟩,_,rfl⟩:=mem_image.mp h
    obtain ⟨j,t,he⟩:=label_onto (d b i)
    have hj:label j t∈block p r := he ▸ hmem b i
    obtain hj|hj := (mem_block p r j t).mp hj
    · subst j
      rw [←he]
      cases t <;> simp [label,AdjacentPairBlock.pairSet]
    · subst j
      rw [←he]
      cases t <;> simp [label,AdjacentPairBlock.pairSet]
  · intro ha
    simp only [AdjacentPairBlock.pairSet,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · obtain ⟨b,i,he⟩:=honto (label r false) ((mem_block p r r false).mpr (Or.inl rfl))
      exact mem_image.mpr ⟨(b,i),mem_univ _,by rw [he]; rfl⟩
    · obtain ⟨b,i,he⟩:=honto (label r true) ((mem_block p r r true).mpr (Or.inl rfl))
      exact mem_image.mpr ⟨(b,i),mem_univ _,by rw [he]; simp [label]⟩
    · obtain ⟨b,i,he⟩:=honto (label (p r) false) ((mem_block p r (p r) false).mpr (Or.inr rfl))
      exact mem_image.mpr ⟨(b,i),mem_univ _,by rw [he]; rfl⟩
    · obtain ⟨b,i,he⟩:=honto (label (p r) true) ((mem_block p r (p r) true).mpr (Or.inr rfl))
      exact mem_image.mpr ⟨(b,i),mem_univ _,by rw [he]; simp [label]⟩


theorem local_pair_block_sorted {k : ℕ} (a b : Fin k) (hab : a < b) (S : Finset (Fin (2*k)))
    (hbal : score (colorOf S) a+score (colorOf S) b=2) :
    ∃ (D : Bool→Fin 2→Fin (2*k)) (M : Bool→Fin 2×Bool→OddAbsorberCycle.V k),
      Function.Injective (fun p : Bool×Fin 2=>D p.1 p.2) ∧
      (univ.image (fun p : Bool×Fin 2=>D p.1 p.2))=pairLabels a b ∧
      (∀ c i,D c i∈S ↔ c=false) ∧
      (∀ c,Function.Injective (M c)) ∧ Set.range (M false)=Set.range (M true) ∧
      ∀ c i,s(M c (i,false),M c (i,true))∈edgeOrbit (((D c i).val+1:ℕ):OddAbsorberCycle.V k) := by
  have hT : (pairLabels a b).card=4 := block_card (fun _=>b) a (ne_of_gt hab)
  have hC : ((pairLabels a b).filter (·∈S)).card=2 :=
    block_balance (fun _=>b) a (ne_of_gt hab) S hbal
  obtain ⟨D,hI,hmem,hO⟩:=block_order (pairLabels a b) S hT hC
  have hCover : univ.image (fun p : Bool×Fin 2=>D p.1 p.2)=pairLabels a b := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨c,i⟩,_,rfl⟩:=mem_image.mp hz
      exact (hmem c i).1
    · intro hz
      obtain ⟨c,i,he⟩:=hO z hz
      exact mem_image.mpr ⟨(c,i),mem_univ _,he⟩
  let d : Bool→Fin 2→ℕ := fun c i=>(D c i).val+1
  have hdI : Function.Injective (fun p : Bool×Fin 2=>d p.1 p.2) := by
    intro p q he
    apply hI
    change D p.1 p.2=D q.1 q.2
    apply Fin.ext
    change (D p.1 p.2).val+1=(D q.1 q.2).val+1 at he
    omega
  have hRange := block_nat_labels (fun _=>b) a D (fun c i=>(hmem c i).1) hO
  have hlt : a.val < b.val := hab
  have hba : 2*a.val+1+1 < 2*b.val+1 := by omega
  let M := FourDirectionBlock.block4 (AdjacentPairBlock.signedDirections k (2*a.val+1) (2*b.val+1) d) 0
  have hM := AdjacentPairBlock.adjacent_block k (2*a.val+1) (2*b.val+1) (by omega) hba
    (by have := b.isLt; omega) d hRange hdI 0
  exact ⟨D,M,hI,hCover,fun c i=>(hmem c i).2,hM.1,hM.2.1,hM.2.2⟩

theorem local_pair_block {k : ℕ} (a b : Fin k) (hab : a≠b) (S : Finset (Fin (2*k)))
    (hbal : score (colorOf S) a+score (colorOf S) b=2) :
    ∃ (D : Bool→Fin 2→Fin (2*k)) (M : Bool→Fin 2×Bool→OddAbsorberCycle.V k),
      Function.Injective (fun p : Bool×Fin 2=>D p.1 p.2) ∧
      (univ.image (fun p : Bool×Fin 2=>D p.1 p.2))=pairLabels a b ∧
      (∀ c i,D c i∈S ↔ c=false) ∧
      (∀ c,Function.Injective (M c)) ∧ Set.range (M false)=Set.range (M true) ∧
      ∀ c i,s(M c (i,false),M c (i,true))∈edgeOrbit (((D c i).val+1:ℕ):OddAbsorberCycle.V k) := by
  rcases lt_or_gt_of_ne hab with h|h
  · exact local_pair_block_sorted a b h S hbal
  · rw [pairLabels_comm a b]
    exact local_pair_block_sorted b a h S (by omega)

theorem pairLabels_image {k l : ℕ} (r : Fin l→Fin k) (π : Fin l→Fin l) (i : Fin l) :
    pairLabels (r i) (r (π i))=(block π i).image (residualDir r) := by
  ext z
  constructor
  · intro hz
    obtain ⟨a,b,rfl⟩:=label_onto z
    have h : a=r i ∨ a=r (π i) := (mem_block _ _ _ _).mp hz
    rcases h with h|h
    · exact mem_image.mpr ⟨label i b,(mem_block π i i b).mpr (Or.inl rfl),by rw [residualDir_label,h]⟩
    · exact mem_image.mpr ⟨label (π i) b,(mem_block π i (π i) b).mpr (Or.inr rfl),by rw [residualDir_label,h]⟩
  · intro hz
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hz
    obtain ⟨j,b,rfl⟩:=label_onto a
    rw [residualDir_label]
    apply (mem_block _ _ _ _).mpr
    rcases (mem_block π i j b).mp ha with h|h
    · exact Or.inl (congrArg r h)
    · exact Or.inr (congrArg r h)

theorem residual_blocks_disjoint {k l : ℕ} (r : Fin l→Fin k) (hr : Function.Injective r)
    (π : Fin l→Fin l) (hπ : Function.Involutive π)
    (i j : Fin l) (hi : i∈reps π) (hj : j∈reps π) (hne : i≠j) :
    Disjoint (pairLabels (r i) (r (π i))) (pairLabels (r j) (r (π j))) := by
  rw [pairLabels_image r π i,pairLabels_image r π j]
  exact (Finset.disjoint_image (residualDir_inj r hr)).mpr (block_disjoint π hπ i j hi hj hne)

theorem residual_blocks_union {k : ℕ} (top x y : Fin k) (r : Fin (k-3)→Fin k)
    (hr : ∀ z,(∃ i,r i=z) ↔ z∈remainingPairs top x y)
    (π : Fin (k-3)→Fin (k-3)) (hπ : Function.Involutive π) (hn : ∀ i,π i≠i) :
    (reps π).biUnion (fun i=>pairLabels (r i) (r (π i)))=(removedLabels top x y)ᶜ := by
  rw [←residualDir_image top x y r hr]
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
    exact mem_biUnion.mpr ⟨i,hi,by rw [pairLabels_image];exact mem_image.mpr ⟨a,ha,rfl⟩⟩

#print axioms pairLabels_comm
#print axioms block_order
#print axioms block_nat_labels
#print axioms local_pair_block_sorted
#print axioms local_pair_block
#print axioms pairLabels_image
#print axioms residual_blocks_disjoint
#print axioms residual_blocks_union
end OddResidualBlocks
