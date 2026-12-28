/- SPDX-License-Identifier: MIT -/
import LowBlockPacking
import AdjPairIndexed
import AdjacentPairInteger

namespace LowBlockInventory
open Finset AdjPairPartition AdjPairIndexed SmallQuartet
open LowBlockPacking

noncomputable def posEquiv : (Bool × Fin 2) ≃ Fin 4 :=
  Equiv.ofBijective (fun p => qPos p.1 p.2)
    ⟨fun p q he => Prod.ext (qPos_inj _ _ _ _ he).1 (qPos_inj _ _ _ _ he).2,
      fun a => by obtain ⟨b,i,hi⟩:=qPos_onto a; exact ⟨(b,i),hi⟩⟩

theorem posEquiv_val (b : Bool) (i : Fin 2) : posEquiv (b,i)=qPos b i := rfl

theorem start_eq (b : Bool) (i : Fin 2) : FourDirectionCycle.start b i=qPos b i := by
  apply Fin.ext
  rfl

/-- List the selected and unselected labels in a balanced four-element block. -/
theorem block_order {m : ℕ} (T S : Finset (Fin (2*(2*m)))) (hT : T.card=4)
    (hS : (T.filter (·∈S)).card=2) :
    ∃ d : Bool → Fin 2 → Fin (2*(2*m)),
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
  let d : Bool → Fin 2 → Fin (2*(2*m)) := fun b i => if b then (f.symm i).val else (e.symm i).val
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

theorem block_nat_labels {m : ℕ} (p : Fin (2*m)→Fin (2*m)) (r : Fin (2*m))
    (d : Bool → Fin 2 → Fin (2*(2*m)))
    (hmem : ∀ b i,d b i∈block p r) (honto : ∀ a∈block p r,∃ b i,d b i=a) :
    (univ.image (fun q : Bool×Fin 2 => (d q.1 q.2).val+2)) =
      AdjacentPairBlock.pairSet (2*r.val+2) (2*(p r).val+2) := by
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

theorem local_templates (m : ℕ) (S : Finset (Fin (2*(2*m)))) (hS : S.card=2*m) :
    ∃ (B : Fin m → Fin 4 → ℤ) (D : Fin m → Fin 4 → Fin (2*(2*m))),
      (∀ z,Function.Injective (B z)) ∧
      (∀ z i,0 ≤ B z i ∧ B z i ≤ 8*(m:ℤ)-1) ∧
      Function.Injective (fun p : Fin m×Fin 4=>D p.1 p.2) ∧
      Function.Surjective (fun p : Fin m×Fin 4=>D p.1 p.2) ∧
      (∀ z i, |B z (i+1)-B z i|=(D z i).val+2) ∧
      ∀ z b i, D z (qPos b i)∈S ↔ b=false := by
  obtain ⟨p,r,_,_,_,hr,hb,hd,hc⟩:=indexed_partition m S hS
  have hex (z : Fin m) := block_order (block p (r z)) S (hb z).1 (hb z).2
  choose d hi hm ho using hex
  let D : Fin m → Fin 4 → Fin (2*(2*m)) := fun z i => d z (posEquiv.symm i).1 (posEquiv.symm i).2
  have hD (z : Fin m) (b : Bool) (i : Fin 2) : D z (qPos b i)=d z b i := by
    unfold D
    rw [←posEquiv_val,Equiv.symm_apply_apply]
  have hexB (z : Fin m) : ∃ B : Fin 4→ℤ,Function.Injective B ∧
      (∀ i,0 ≤ B i ∧ B i ≤ 8*(m:ℤ)-1) ∧
      ∀ i, |B (i+1)-B i|=(D z i).val+2 := by
    have hlt : r z < p (r z) := (mem_filter.mp (hr z)).2
    have hv : (r z).val < (p (r z)).val := hlt
    have hab : 2*(r z).val+2+1 < 2*(p (r z)).val+2 := by omega
    have hC := block_nat_labels p (r z) (d z) (fun b i=>(hm z b i).1) (ho z)
    have hInj : Function.Injective (fun q : Bool×Fin 2 => (d z q.1 q.2).val+2) := by
      intro a b he
      apply hi z
      apply Fin.ext
      change (d z a.1 a.2).val+2=(d z b.1 b.2).val+2 at he
      change (d z a.1 a.2).val=(d z b.1 b.2).val
      omega
    obtain ⟨B,hB,hV,hA⟩:=AdjacentPairInteger.bounded_adjacent_cycle (2*(r z).val+2)
      (2*(p (r z)).val+2) (by omega) hab (fun b i=>(d z b i).val+2) hC hInj
    refine ⟨B,hB,?_,?_⟩
    · intro i
      have hV':=hV i
      have h1: (r z).val<2*m := (r z).isLt
      have h2: (p (r z)).val<2*m := (p (r z)).isLt
      push_cast at hV'
      omega
    · intro i
      obtain ⟨b,j,rfl⟩:=qPos_onto i
      rw [hD,←start_eq b j]
      have he:=hA b j
      push_cast at he
      exact he
  choose B hBi hV hAbs using hexB
  refine ⟨B,D,hBi,hV,?_,?_,hAbs,?_⟩
  · rintro ⟨z,i⟩ ⟨w,j⟩ he
    obtain ⟨b,l,rfl⟩:=qPos_onto i
    obtain ⟨c,t,rfl⟩:=qPos_onto j
    change D z (qPos b l)=D w (qPos c t) at he
    rw [hD,hD] at he
    have hz : z=w := by
      by_contra hn
      exact (disjoint_left.mp (hd z w hn)) (hm z b l).1 (he.symm ▸ (hm w c t).1)
    subst w
    have hp : (b,l)=(c,t) := hi z he
    exact Prod.ext rfl (congrArg posEquiv hp)
  · intro a
    obtain ⟨z,hz⟩:=hc a
    obtain ⟨b,i,he⟩:=ho z a hz
    exact ⟨(z,qPos b i),by change D z (qPos b i)=a; rw [hD]; exact he⟩
  · intro z b i
    rw [hD]
    exact (hm z b i).2

#print axioms block_order
#print axioms block_nat_labels
#print axioms local_templates
end LowBlockInventory
