/- SPDX-License-Identifier: MIT -/
import AdjPairPartition
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.VecNotation

namespace OddAbsorberOrder
open Finset AdjPairPartition

def rot (r : Fin 3) (i : Fin 6) : Fin 6 :=
  if i.val%2=0 then i else ⟨(i.val+2*r.val)%6,by omega⟩

theorem rot_injective : ∀ r : Fin 3, Function.Injective (rot r) := by decide

theorem rot_parity : ∀ (r : Fin 3) (i : Fin 6), (rot r i).val%2=i.val%2 := by decide

def window (r : Fin 3) (i : Fin 6) : Finset (Fin 6) :=
  {rot r i,rot r (i+1),rot r (i+2)}

/-- No triple window belongs to two rotations. This finite lemma concerns
only six symbolic slots; no graph orders or numerical lengths are searched. -/
theorem windows_distinct : ∀ (r s : Fin 3),r≠s → ∀ (i j : Fin 6),window r i≠window s j := by decide

theorem image_window_distinct (e : Fin 6 → Fin 6) (he : Function.Injective e)
    (r s : Fin 3) (hrs : r≠s) (i j : Fin 6) : (window r i).image e≠(window s j).image e := by
  intro h
  apply windows_distinct r s hrs i j
  exact Finset.image_injective he h

set_option maxHeartbeats 1000000 in
theorem avoid_two (e : Fin 6→Fin 6) (he : Function.Injective e) (A B : Finset (Fin 6)) :
    ∃ r : Fin 3,∀ j : Fin 6,(window r j).image e≠A ∧ (window r j).image e≠B := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨i,hi⟩:=hn 0
  obtain ⟨j,hj⟩:=hn 1
  obtain ⟨l,hl⟩:=hn 2
  have hi' : (window 0 i).image e=A ∨ (window 0 i).image e=B := by
    by_cases hh : (window 0 i).image e=A
    · exact Or.inl hh
    · exact Or.inr (hi hh)
  have hj' : (window 1 j).image e=A ∨ (window 1 j).image e=B := by
    by_cases hh : (window 1 j).image e=A
    · exact Or.inl hh
    · exact Or.inr (hj hh)
  have hl' : (window 2 l).image e=A ∨ (window 2 l).image e=B := by
    by_cases hh : (window 2 l).image e=A
    · exact Or.inl hh
    · exact Or.inr (hl hh)
  clear hi hj hl
  rcases hi' with hi|hi <;> rcases hj' with hj|hj <;> rcases hl' with hl|hl
  · exact image_window_distinct e he 0 1 (by decide) i j (hi.trans hj.symm)
  · exact image_window_distinct e he 0 1 (by decide) i j (hi.trans hj.symm)
  · exact image_window_distinct e he 0 2 (by decide) i l (hi.trans hl.symm)
  · exact image_window_distinct e he 1 2 (by decide) j l (hj.trans hl.symm)
  · exact image_window_distinct e he 1 2 (by decide) j l (hj.trans hl.symm)
  · exact image_window_distinct e he 0 2 (by decide) i l (hi.trans hl.symm)
  · exact image_window_distinct e he 0 1 (by decide) i j (hi.trans hj.symm)
  · exact image_window_distinct e he 0 1 (by decide) i j (hi.trans hj.symm)

/-- Any three-of-six coloring admits an alternating order avoiding two
specified unordered triple windows (and, automatically, their complements). -/
theorem alternating_avoid (S : Finset (Fin 6)) (hS : S.card=3) (A B : Finset (Fin 6)) :
    ∃ p : Fin 6→Fin 6, Function.Injective p ∧
      (∀ i,p i∈S ↔ i.val%2=0) ∧
      ∀ i,{p i,p (i+1),p (i+2)}≠A ∧ ({p i,p (i+1),p (i+2)} : Finset (Fin 6))≠B := by
  classical
  let C:=Sᶜ
  have hC : C.card=3 := by simp [C,card_compl,hS]
  let eS : S ≃ Fin 3 := S.equivFinOfCardEq hS
  let eC : C ≃ Fin 3 := C.equivFinOfCardEq hC
  let E : Fin 3×Bool→Fin 6 := fun q => if q.2 then (eC.symm q.1).val else (eS.symm q.1).val
  have hmem (i : Fin 3) (b : Bool) : E (i,b)∈S ↔ b=false := by
    cases b
    · simp [E,(eS.symm i).property]
    · have h : (eC.symm i).val∉S := Finset.mem_compl.mp (eC.symm i).property
      simp [E,h]
  have hE : Function.Injective E := by
    rintro ⟨i,b⟩ ⟨j,d⟩ he
    have hb : b=d := by
      have hi:=hmem i b
      have hj:=hmem j d
      rw [he] at hi
      cases b <;> cases d <;> simp_all
    subst d
    cases b
    · have hv : (eS.symm i).val=(eS.symm j).val := he
      exact Prod.ext (eS.symm.injective (Subtype.ext hv)) rfl
    · have hv : (eC.symm i).val=(eC.symm j).val := he
      exact Prod.ext (eC.symm.injective (Subtype.ext hv)) rfl
  let e : Fin 6→Fin 6 := E ∘ (labelEquiv 3).symm
  have he : Function.Injective e := hE.comp (labelEquiv 3).symm.injective
  have hc (i : Fin 6) : e i∈S ↔ i.val%2=0 := by
    obtain ⟨a,b,rfl⟩:=label_onto (k:=3) i
    have he' : labelEquiv 3 (a,b)=label a b := rfl
    unfold e
    rw [Function.comp_apply,←he',Equiv.symm_apply_apply,hmem]
    change b=false ↔ (label a b).val%2=0
    cases b <;> simp [label]
  obtain ⟨r,hr⟩:=avoid_two e he A B
  let p:=e ∘ rot r
  refine ⟨p,he.comp (rot_injective r),?_,?_⟩
  · intro i
    change e (rot r i)∈S ↔ _
    rw [hc,rot_parity]
  · intro i
    have h:=hr i
    simpa [window,p] using h

#print axioms rot_injective
#print axioms rot_parity
#print axioms windows_distinct
#print axioms image_window_distinct
#print axioms avoid_two
#print axioms alternating_avoid
end OddAbsorberOrder
