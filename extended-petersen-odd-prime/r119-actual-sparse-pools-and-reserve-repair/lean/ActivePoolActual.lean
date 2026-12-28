/- SPDX-License-Identifier: MIT -/
import ActivePairPools

namespace ActivePoolActual
open Finset AdjPairPartition AdjPairGrouping OddAbsorberActual OddAbsorberMatching OddAbsorberResidual ActivePairPools EPGOrbit

/-- A zero-score pair consists of two unselected labels. -/
theorem bucket_zero_labels {k : ℕ} (P : Finset (Fin k)) (S : Finset (Fin (2*k))) (i : Fin k)
    (hi : i∈ActivePairPools.bucket P (colorOf S) 0) :
    ∀ b,label i b∉S := by
  have hs:=(ActivePairPools.mem_bucket.mp hi).2
  intro b hh
  cases b
  · by_cases ht : label i true∈S <;> simp [score,colorOf,hh,ht] at hs
  · by_cases hf : label i false∈S <;> simp [score,colorOf,hh,hf] at hs

/-- A two-score pair consists of two selected labels. -/
theorem bucket_two_labels {k : ℕ} (P : Finset (Fin k)) (S : Finset (Fin (2*k))) (i : Fin k)
    (hi : i∈ActivePairPools.bucket P (colorOf S) 2) :
    ∀ b,label i b∈S := by
  have hs:=(ActivePairPools.mem_bucket.mp hi).2
  intro b
  by_contra hh
  cases b
  · by_cases ht : label i true∈S <;> simp [score,colorOf,hh,ht] at hs
  · by_cases hf : label i false∈S <;> simp [score,colorOf,hh,hf] at hs

/-- A mixed pair has exactly one selected label, with its companion
unselected. The bit is an original adjacent-pair bit. -/
theorem bucket_one_labels {k : ℕ} (P : Finset (Fin k)) (S : Finset (Fin (2*k))) (i : Fin k)
    (hi : i∈ActivePairPools.bucket P (colorOf S) 1) :
    ∃ b : Bool,label i b∈S ∧ label i (!b)∉S := by
  have hs:=(ActivePairPools.mem_bucket.mp hi).2
  by_cases hf : label i false∈S
  · have ht : label i true∉S := by intro ht; simp [score,colorOf,hf,ht] at hs
    exact ⟨false,hf,ht⟩
  · have ht : label i true∈S := by by_contra ht; simp [score,colorOf,hf,ht] at hs
    exact ⟨true,ht,hf⟩

theorem pool_color_partition {k : ℕ} (P : Finset (Fin k)) (S : Finset (Fin (2*k))) :
    let A:=ActivePairPools.bucket P (colorOf S) 0
    let C:=ActivePairPools.bucket P (colorOf S) 1
    let B:=ActivePairPools.bucket P (colorOf S) 2
    Disjoint (poolDir A) (poolDir C) ∧ Disjoint (poolDir A) (poolDir B) ∧
      Disjoint (poolDir C) (poolDir B) ∧ poolDir A∪poolDir C∪poolDir B=poolDir P := by
  dsimp
  refine ⟨poolDir_disjoint _ _ (ActivePairPools.bucket_disjoint _ _ 0 1 (by decide)),
    poolDir_disjoint _ _ (ActivePairPools.bucket_disjoint _ _ 0 2 (by decide)),
    poolDir_disjoint _ _ (ActivePairPools.bucket_disjoint _ _ 1 2 (by decide)),?_⟩
  rw [←poolDir_union,←poolDir_union,ActivePairPools.bucket_union]

/-- For the full, unreserved direction set the canonical monochromatic
pools have equal sizes and the mixed pool is even whenever k is even. -/
theorem even_active_pools {k : ℕ} (hk : Even k) (S : Finset (Fin (2*k))) (hS : S.card=k) :
    let P : Finset (Fin k) := univ
    (ActivePairPools.bucket P (colorOf S) 0).card=(ActivePairPools.bucket P (colorOf S) 2).card ∧
      Even (ActivePairPools.bucket P (colorOf S) 1).card ∧
      P.card=k ∧ poolDir P=univ := by
  have hb : ∑ i∈(univ : Finset (Fin k)),score (colorOf S) i=(univ : Finset (Fin k)).card := by
    simpa using score_balance S hS
  have he : Even (univ : Finset (Fin k)).card := by simpa using hk
  refine ⟨(ActivePairPools.bucket_counts _ _ hb).1,mixed_even _ _ hb he,by simp,?_⟩
  ext a
  obtain ⟨i,b,rfl⟩:=label_onto a
  simp [mem_poolDir_label]

/-- Odd k: the original (not compressed) active pools and an actual winding
C6 are obtained simultaneously. Its direction set is exactly the complement
of the remaining active direction pool. -/
theorem odd_active_pools {k : ℕ} (hk : Odd k) (hk3 : 3≤k)
    (S : Finset (Fin (2*k))) (hS : S.card=k) :
    let top : Fin k := ⟨k-1,by omega⟩
    ∃ (x y : Fin k) (p : Fin 6→Fin 6) (M6 : Bool→Fin 3×Bool→OddAbsorberCycle.V k),
      x < y ∧ y < top ∧ Function.Bijective p ∧
      (∀ b,Function.Injective (M6 b)) ∧ Set.range (M6 false)=Set.range (M6 true) ∧
      (∀ i,localLabel top x y (p i)∈S ↔ i.val%2=0) ∧
      (∀ b i,s(M6 b (i,false),M6 b (i,true))∈edgeOrbit
        ((((localLabel top x y (p (start6 b i))).val+1:ℕ)):OddAbsorberCycle.V k)) ∧
      let P:=remainingPairs top x y
      P.card=k-3 ∧ (∑ i∈P,score (colorOf S) i)=P.card ∧
      (ActivePairPools.bucket P (colorOf S) 0).card=(ActivePairPools.bucket P (colorOf S) 2).card ∧
      Even (ActivePairPools.bucket P (colorOf S) 1).card ∧
      poolDir P=(OddLocalDecomposition.dirSet6 top x y p)ᶜ := by
  let top : Fin k := ⟨k-1,by omega⟩
  obtain ⟨x,y,hxy,hyt,p,v,hp,hv,hc,he⟩:=selected_odd_absorber hk hk3 S hS
  have hb:=remaining_balance top x y hxy hyt p hp S hS hc
  have hcount:=remaining_pool_counts hk top x y hxy hyt p hp S hS hc
  refine ⟨x,y,p,match6 v,hxy,hyt,hp,match6_inj v hv,?_,hc,?_,remainingPairs_card top x y hxy hyt,hb,hcount.1,hcount.2.1,?_⟩
  · rw [match6_range,match6_range]
  · intro b i
    exact match6_edge v (fun j=>(((localLabel top x y (p j)).val+1:ℕ):OddAbsorberCycle.V k)) he b i
  · rw [OddLocalDecomposition.dirSet6_eq top x y p hp.surjective,remaining_pool]

#print axioms bucket_zero_labels
#print axioms bucket_two_labels
#print axioms bucket_one_labels
#print axioms pool_color_partition
#print axioms even_active_pools
#print axioms odd_active_pools
end ActivePoolActual
