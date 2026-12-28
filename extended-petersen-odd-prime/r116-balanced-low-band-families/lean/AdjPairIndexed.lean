/- SPDX-License-Identifier: MIT -/
import AdjPairPartition

namespace AdjPairIndexed
open Finset AdjPairGrouping AdjPairPartition

theorem reps_image_complement {k : ℕ} (p : Fin k→Fin k) (hinv : Function.Involutive p)
    (hn : ∀ i,p i≠i) : (reps p).image p = univ.filter (fun i=>¬i<p i) := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hj' : j<p j := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,by rw [hinv j];exact not_lt_of_ge hj'.le⟩
  · intro hi
    have hi' := (mem_filter.mp hi).2
    refine mem_image.mpr ⟨p i,mem_filter.mpr ⟨mem_univ _,?_⟩,hinv i⟩
    rw [hinv i]
    exact lt_of_le_of_ne (le_of_not_gt hi') (hn i)

theorem reps_card {m : ℕ} (p : Fin (2*m)→Fin (2*m)) (hinv : Function.Involutive p)
    (hn : ∀ i,p i≠i) : (reps p).card=m := by
  have hsum := card_filter_add_card_filter_not (s:=(univ : Finset (Fin (2*m)))) (fun i=>i<p i)
  change (reps p).card+(univ.filter (fun i=>¬i<p i)).card=(univ : Finset (Fin (2*m))).card at hsum
  rw [← reps_image_complement p hinv hn,card_image_of_injective _ hinv.injective,card_univ,Fintype.card_fin] at hsum
  omega

/-- Parameterize the quartet classes by exactly m indices with no overlap.
The low band of 4m directions is fully supported by the m blocks. -/
theorem indexed_partition (m : ℕ) (S : Finset (Fin (2*(2*m)))) (hS : S.card=2*m) :
    ∃ (p : Fin (2*m)→Fin (2*m)) (r : Fin m→Fin (2*m)),
      Function.Involutive p ∧ (∀ i,p i≠i) ∧ Function.Injective r ∧
      (∀ i,r i∈reps p) ∧
      (∀ i,(block p (r i)).card=4 ∧ ((block p (r i)).filter (·∈S)).card=2) ∧
      (∀ i j, i≠j → Disjoint (block p (r i)) (block p (r j))) ∧
      ∀ a,∃ i,a∈block p (r i) := by
  have he : Even (2*m) := ⟨m,by omega⟩
  obtain ⟨p,hi,hn,hb,hd,hc⟩:=balanced_partition he S hS
  let e : reps p ≃ Fin m := (reps p).equivFinOfCardEq (reps_card p hi hn)
  let r : Fin m→Fin (2*m) := fun i=>(e.symm i).val
  have hr : Function.Injective r := fun i j hij=>e.symm.injective (Subtype.ext hij)
  refine ⟨p,r,hi,hn,hr,fun i=>(e.symm i).property,?_,?_,?_⟩
  · intro i
    exact hb (r i) (e.symm i).property
  · intro i j hne
    exact hd (r i) (e.symm i).property (r j) (e.symm j).property (fun he=>hne (hr he))
  · intro a
    obtain ⟨j,hj,ha⟩:=hc a
    let i := e ⟨j,hj⟩
    refine ⟨i,?_⟩
    have hEq : r i=j := by dsimp [r,i];rw [e.symm_apply_apply]
    simpa only [hEq] using ha

/-- Every adjacent pair appears in exactly one indexed block. -/
theorem indexed_pair_coverage {k m : ℕ} (p : Fin k→Fin k) (r : Fin m→Fin k)
    (hc : ∀ a,∃ i,a∈block p (r i))
    (hd : ∀ i j,i≠j→Disjoint (block p (r i)) (block p (r j))) :
    ∀ a : Fin k, ∃! i : Fin m, a=r i ∨ a=p (r i) := by
  intro a
  obtain ⟨i,hi⟩:=hc (label a false)
  refine ⟨i,(mem_block p (r i) a false).mp hi,?_⟩
  intro j hj
  by_contra hne
  exact (disjoint_left.mp (hd i j (Ne.symm hne))) hi ((mem_block p (r j) a false).mpr hj)

#print axioms reps_image_complement
#print axioms reps_card
#print axioms indexed_partition
#print axioms indexed_pair_coverage
end AdjPairIndexed
