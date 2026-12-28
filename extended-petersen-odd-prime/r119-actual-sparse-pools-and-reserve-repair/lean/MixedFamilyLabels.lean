/- SPDX-License-Identifier: MIT -/
import MixedFamilyIndex
import ActivePoolActual

namespace MixedFamilyLabels
open Finset AdjPairPartition ActivePairPools MixedFamilyIndex MixedPoolQuality
open MixedEightWindows MixedEightActualBlock MixedEightInventory MixedRepairInventory
variable {k : ℕ}

theorem roleStart_bij : ∀ b,Function.Bijective (fun i:Fin 4=>role (start8 b i)) := by decide
noncomputable def roleStartEquiv (b : Bool) : Fin 4≃Fin 4 :=
  Equiv.ofBijective _ (roleStart_bij b)
theorem roleStart_inverse (b : Bool) (i : Fin 4) : role (start8 b ((roleStartEquiv b).symm i))=i :=
  (roleStartEquiv b).apply_symm_apply i

theorem start8_red : ∀ b i,red (start8 b i)= !b := by decide

def colorBit (χ : Fin k→Bool) (b : Bool) (x : Fin k) : Bool :=
  if b then χ x else !(χ x)

theorem colorBit_inj (χ : Fin k→Bool) (x : Fin k) :
    Function.Injective (fun b=>colorBit χ b x) := by
  intro b d he
  cases b <;> cases d <;> cases h : χ x <;> simp [colorBit,h] at he ⊢

noncomputable def familyLabel (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (χ : Fin k→Bool) (b : Bool) (p : Σ t : Tag M keep,Slot t) : Fin (2*k) :=
  label (pairOfSlot M σ keep p) (colorBit χ b (pairOfSlot M σ keep p))

theorem good_label (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (χ : Fin k→Bool) (g : Good M keep) (b : Bool) (i : Fin 4) :
    familyLabel M σ keep χ b ⟨.inl g,i⟩=
      labelAt (groupLabel M σ g.val) (groupChoice M σ χ g.val)
        (start8 b ((roleStartEquiv b).symm i)) := by
  change label (groupLabel M σ g.val i) (colorBit χ b (groupLabel M σ g.val i))=_
  unfold labelAt lower
  rw [roleStart_inverse,start8_red]
  cases b <;> simp [colorBit,groupChoice,groupLabel]

theorem repair_label (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (χ : Fin k→Bool) (g : Bad M keep) (z : Fin 2) (b : Bool) (i : Fin 2) :
    familyLabel M σ keep χ b ⟨.inr (.inl (g,z)),i⟩=
      repairedLabel (groupLabel M σ g.val) (groupChoice M σ χ g.val) (z,(b,i)) := by
  rfl

theorem tail_label (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (χ : Fin k→Bool) (t : Fin (M.card%4/2)) (b : Bool) (i : Fin 2) :
    familyLabel M σ keep χ b ⟨.inr (.inr t),i⟩=
      MixedPairRepair.label2 (tailSorted M σ t 0) (tailSorted M σ t 1) (fun i=>χ (tailSorted M σ t i)) b i := by
  fin_cases i <;> rfl

theorem familyLabel_inj (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (χ : Fin k→Bool) : Function.Injective (fun p : Bool×(Σ t : Tag M keep,Slot t)=>familyLabel M σ keep χ p.1 p.2) := by
  intro p q h
  obtain ⟨hp,hb⟩:=label_inj _ _ _ _ h
  have hP : p.2=q.2 := pairOfSlot_inj M σ keep hp
  have hB : p.1=q.1 := colorBit_inj χ (pairOfSlot M σ keep q.2) (by simpa only [hp] using hb)
  exact Prod.ext hB hP

theorem familyLabel_range (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (χ : Fin k→Bool) (hM : Even M.card) (x : Fin (2*k)) :
    x∈poolDir M ↔ ∃ b p,familyLabel M σ keep χ b p=x := by
  obtain ⟨i,l,rfl⟩:=label_onto x
  rw [mem_poolDir_label]
  constructor
  · intro hi
    obtain ⟨p,hp⟩:=(pairOfSlot_onto M σ keep hM i).mp hi
    refine ⟨if l=χ i then true else false,p,?_⟩
    unfold familyLabel
    rw [hp]
    cases h : χ i <;> cases l <;> simp [colorBit,h]
  · rintro ⟨b,p,he⟩
    have hh := (label_inj _ _ _ _ he).1
    exact (pairOfSlot_onto M σ keep hM i).mpr ⟨p,hh⟩

theorem familySlot_card (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (hM : Even M.card) : Fintype.card (Σ t : Tag M keep,Slot t)=M.card := by
  classical
  let f : (Σ t : Tag M keep,Slot t)→M := fun p=>⟨pairOfSlot M σ keep p,(pairOfSlot_onto M σ keep hM _).mpr ⟨p,rfl⟩⟩
  have hi : Function.Injective f := fun p q he=>pairOfSlot_inj M σ keep (congrArg Subtype.val he)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨p,hp⟩:=(pairOfSlot_onto M σ keep hM x.val).mp x.property
    exact ⟨p,Subtype.ext hp⟩
  simpa using Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)

theorem familyLabel_color (P : Finset (Fin k)) (S : Finset (Fin (2*k)))
    (M : Finset (Fin k)) (hM : M=ActivePairPools.bucket P (colorOf S) 1)
    (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool) (hEven : Even M.card)
    (b : Bool) (p : Σ t : Tag M keep,Slot t) :
    familyLabel M σ keep (fun i=>colorOf S i false) b p∈S ↔ b=false := by
  let i := pairOfSlot M σ keep p
  have hi : i∈M := (pairOfSlot_onto M σ keep hEven i).mpr ⟨p,rfl⟩
  have hh := ActivePoolActual.bucket_one_labels P S i (hM ▸ hi)
  obtain ⟨l,hL,hN⟩:=hh
  change label i (colorBit (fun i=>colorOf S i false) b i)∈S ↔ b=false
  cases b <;> cases l <;> simp_all [colorBit,colorOf]

#print axioms roleStart_bij
#print axioms good_label
#print axioms repair_label
#print axioms tail_label
#print axioms familyLabel_inj
#print axioms familyLabel_range
#print axioms familySlot_card
#print axioms familyLabel_color
end MixedFamilyLabels
