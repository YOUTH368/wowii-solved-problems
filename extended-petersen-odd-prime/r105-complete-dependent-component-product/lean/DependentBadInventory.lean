/- SPDX-License-Identifier: MIT -/
import EvenFreeSlotCount

namespace DependentBadInventory
open Finset
def left (q : ℕ) : ℕ := (6*q+4)/9
def depSlots (q : ℕ) : Finset ℕ := Ico (left q) q
def freeSlots (q : ℕ) : Finset ℕ := Icc q (4*q)
def target (q j : ℕ) : ℕ := 6*q-3*j-1
def goodDep (q : ℕ) : Finset ℕ := (depSlots q).filter (fun j=>j%6≠0 ∧ j%6≠1)
def doubleDep (q : ℕ) : Finset ℕ := (range q).filter (fun t=>6*t∈depSlots q ∧ 6*t+1∈depSlots q)
def mixedDep (q : ℕ) : Finset ℕ := (range q).filter (fun t=>6*t∈depSlots q ∧ 6*t+1∈freeSlots q)

theorem dep_interval (q j : ℕ) :
    j∈depSlots q ↔ j<3*q+1 ∧ 3*j+2<3*q+1 ∧ 2*(3*q+1)+2<9*j+9 := by
  simp [depSlots,left]
  omega

theorem dep_target_free (q j : ℕ) (hj : j∈depSlots q) :
    target q j∈freeSlots q ∧ target q j%3=2 := by
  simp only [depSlots,mem_Ico,left] at hj
  simp only [target,freeSlots,mem_Icc]
  omega

theorem dep_target_inj (q : ℕ) : Set.InjOn (target q) ↑(depSlots q) := by
  intro a ha b hb he
  simp only [mem_coe,depSlots,mem_Ico,left] at ha hb
  unfold target at he
  omega

theorem target_not_bad (q j : ℕ) (hj : j∈depSlots q) :
    target q j%6≠0 ∧ target q j%6≠1 := by
  have := (dep_target_free q j hj).2
  omega

theorem residue_image (a b r : ℕ) (hr : r<6) :
    (Ico a b).filter (fun j=>j%6=r) =
      (Ico ((a+5-r)/6) ((b+5-r)/6)).image (fun t=>6*t+r) := by
  ext j
  simp only [mem_filter,mem_Ico,mem_image]
  constructor
  · intro h
    exact ⟨j/6,by omega,by omega⟩
  · rintro ⟨t,ht,rfl⟩
    omega

theorem residue_card (a b r : ℕ) (hr : r<6) :
    ((Ico a b).filter (fun j=>j%6=r)).card=(b+5-r)/6-(a+5-r)/6 := by
  rw [residue_image a b r hr,card_image_of_injOn,Nat.card_Ico]
  intro x _ y _ he
  dsimp at he
  omega

theorem goodDep_count (q : ℕ) :
    (goodDep q).card = q-left q-((q+5)/6-(left q+5)/6)-((q+4)/6-(left q+4)/6) := by
  let A := (depSlots q).filter (fun j=>j%6=0)
  let B := (depSlots q).filter (fun j=>j%6=1)
  have hD : depSlots q = goodDep q ∪ (A∪B) := by
    ext j
    simp only [A,B,goodDep,mem_union,mem_filter]
    tauto
  have hAB : Disjoint A B := by
    apply disjoint_left.mpr
    intro j ha hb
    simp only [A,B,mem_filter] at ha hb
    omega
  have hg : Disjoint (goodDep q) (A∪B) := by
    apply disjoint_left.mpr
    intro j hj hx
    simp only [A,B,goodDep,mem_filter,mem_union] at hj hx
    tauto
  have he := congrArg card hD
  rw [card_union_of_disjoint hg,card_union_of_disjoint hAB] at he
  have h0 : (depSlots q).card=q-left q  := Nat.card_Ico (left q) q
  have h1 : A.card=(q+5)/6-(left q+5)/6 := by
    dsimp [A,depSlots]
    simpa using residue_card (left q) q 0 (by decide)
  have h2 : B.card=(q+4)/6-(left q+4)/6 := by
    dsimp [B,depSlots]
    simpa [show ∀ n : ℕ,n+5-1=n+4 by intro n; omega] using residue_card (left q) q 1 (by decide)
  rw [h0,h1,h2] at he
  omega

theorem doubleDep_eq (q : ℕ) :
    doubleDep q = Ico ((left q+5)/6) ((q+4)/6) := by
  ext t
  simp only [doubleDep,mem_filter,mem_range,depSlots,mem_Ico,left]
  omega

theorem doubleDep_count (q : ℕ) :
    (doubleDep q).card = (q+4)/6-(left q+5)/6 := by
  rw [doubleDep_eq,Nat.card_Ico]

theorem mixedDep_mem (q t : ℕ) :
    t∈mixedDep q ↔ 6*t+1=q ∧ left q<q := by
  simp only [mixedDep,mem_filter,mem_range,depSlots,freeSlots,mem_Ico,mem_Icc,left]
  omega

theorem mixedDep_count (q : ℕ) :
    (mixedDep q).card = if q%6=1 ∧ left q<q then 1 else 0 := by
  by_cases hh : q%6=1 ∧ left q<q
  · have he : mixedDep q={q/6} := by
      ext t
      rw [mixedDep_mem,mem_singleton]
      omega
    simp [hh,he]
  · have he : mixedDep q=∅ := by
      ext t
      rw [mixedDep_mem]
      simp only [notMem_empty,iff_false]
      omega
    simp [hh,he]

#print axioms dep_interval
#print axioms dep_target_free
#print axioms dep_target_inj
#print axioms target_not_bad
#print axioms residue_image
#print axioms residue_card
#print axioms goodDep_count
#print axioms doubleDep_eq
#print axioms doubleDep_count
#print axioms mixedDep_mem
#print axioms mixedDep_count
end DependentBadInventory
