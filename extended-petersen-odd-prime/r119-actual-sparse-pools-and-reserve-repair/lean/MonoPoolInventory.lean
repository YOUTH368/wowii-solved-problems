/- SPDX-License-Identifier: MIT -/
import MonoActualBlock

namespace MonoPoolInventory
open Finset AdjPairPartition ActivePairPools MonoActualBlock MonoDifferenceInventory
open DifferenceBudget TranslationDegrees MonoPairExposure EPGOrbit
abbrev V (k:ℕ) := ZMod (4*k+1)

def poolLabel {k:ℕ} {A B:Finset (Fin k)} (e:A≃B)
    (p:A×(Bool×Fin 2)) : Fin (2*k) :=
  labels p.1.val (e p.1).val p.2.1 p.2.2

theorem poolLabel_inj {k:ℕ} {A B:Finset (Fin k)}
    (hAB:Disjoint A B) (e:A≃B) : Function.Injective (poolLabel e) := by
  intro p q hpq
  rcases p with ⟨i,c,a⟩
  rcases q with ⟨j,d,b⟩
  have h := label_inj _ _ _ _ hpq
  have hab : a=b := by
    apply Fin.ext
    have hh : decide (a.val=1)=decide (b.val=1) := h.2
    fin_cases a <;> fin_cases b <;> simp_all
  subst b
  cases c <;> cases d
  · have hij : i=j := Subtype.ext h.1
    subst j
    rfl
  · exfalso
    apply disjoint_left.mp hAB i.property
    have hx : i.val=(e j).val := h.1
    rw [hx]
    exact (e j).property
  · exfalso
    apply disjoint_left.mp hAB j.property
    have hx : (e i).val=j.val := h.1
    rw [←hx]
    exact (e i).property
  · have hij : i=j := e.injective (Subtype.ext h.1)
    subst j
    rfl

theorem poolLabel_image {k:ℕ} {A B:Finset (Fin k)} (e:A≃B) :
    univ.image (poolLabel e)=poolDir (A∪B) := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨i,c,a⟩,_,rfl⟩:=mem_image.mp hx
    cases c
    · exact (mem_poolDir_label _ _ _).mpr (mem_union_left _ i.property)
    · exact (mem_poolDir_label _ _ _).mpr (mem_union_right _ (e i).property)
  · intro hx
    obtain ⟨i,c,rfl⟩:=label_onto x
    have hi := (mem_poolDir_label _ _ _).mp hx
    let a : Fin 2 := if c then 1 else 0
    have ha : decide (a.val=1)=c := by cases c <;> rfl
    rcases mem_union.mp hi with hi|hi
    · exact mem_image.mpr ⟨(⟨i,hi⟩,false,a),mem_univ _,by simp [poolLabel,labels,ha]⟩
    · exact mem_image.mpr ⟨(e.symm ⟨i,hi⟩,true,a),mem_univ _,by simp [poolLabel,labels,ha]⟩

theorem pairLengths_eq {k:ℕ} (i j:Fin k) :
    pairLengths (lower i) (lower j)=
      (univ : Finset (Bool×Fin 2)).image (fun p=>(labels i j p.1 p.2).val+1) := by
  ext x
  simp only [pairLengths,mem_insert,mem_singleton,mem_image,mem_univ,true_and]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨(false,0),rfl⟩
    · exact ⟨(false,1),rfl⟩
    · exact ⟨(true,0),rfl⟩
    · exact ⟨(true,1),rfl⟩
  · rintro ⟨⟨b,a⟩,rfl⟩
    cases b <;> fin_cases a <;> simp [labels,label,lower]

theorem pairLengths_disjoint {k:ℕ} {A B:Finset (Fin k)} (hAB:Disjoint A B) (e:A≃B)
    (i j:A) (hij:i≠j) :
    Disjoint (pairLengths (lower i.val) (lower (e i).val))
      (pairLengths (lower j.val) (lower (e j).val)) := by
  rw [pairLengths_eq,pairLengths_eq]
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨p,_,hp⟩:=mem_image.mp hx
  obtain ⟨q,_,hq⟩:=mem_image.mp hy
  have he : poolLabel e (i,p)=poolLabel e (j,q) := Fin.ext (by
    have hh := hp.trans hq.symm
    change (poolLabel e (i,p)).val+1=(poolLabel e (j,q)).val+1 at hh
    omega)
  exact hij (congrArg Prod.fst (poolLabel_inj hAB e he))

theorem pool_color {k:ℕ} (P:Finset (Fin k)) (S:Finset (Fin (2*k)))
    (e:bucket P (AdjPairPartition.colorOf S) 2 ≃ bucket P (AdjPairPartition.colorOf S) 0)
    (i:bucket P (AdjPairPartition.colorOf S) 2) (b:Bool) (a:Fin 2) :
    poolLabel e (i,b,a)∈S ↔ b=false := by
  cases b
  · constructor
    · intro _
      rfl
    · intro _
      exact ActivePoolActual.bucket_two_labels P S _ i.property _
  · constructor
    · intro hx
      exact False.elim (ActivePoolActual.bucket_zero_labels P S _ (e i).property _ hx)
    · intro hx
      contradiction

#print axioms poolLabel_inj
#print axioms poolLabel_image
#print axioms pairLengths_eq
#print axioms pairLengths_disjoint
#print axioms pool_color
end MonoPoolInventory
