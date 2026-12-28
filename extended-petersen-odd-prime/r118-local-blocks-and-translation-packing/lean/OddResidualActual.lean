/- SPDX-License-Identifier: MIT -/
import OddAbsorberResidual

namespace OddResidualActual
open Finset AdjPairPartition AdjPairGrouping OddAbsorberActual OddAbsorberMatching OddAbsorberResidual EPGOrbit

/-- The six-cycle reservation and the remaining even-sized adjacent-pair
pool are simultaneous. The remaining finite labels are reindexed only for
bookkeeping: their original pair lengths are unchanged by residualDir. -/
theorem residual_partition {k : ℕ} (hk : Odd k) (hk3 : 3≤k)
    (S : Finset (Fin (2*k))) (hS : S.card=k) :
    let top : Fin k := ⟨k-1,by omega⟩
    ∃ (x y : Fin k) (p : Fin 6→Fin 6) (m : Bool→Fin 3×Bool→OddAbsorberCycle.V k)
      (r : Fin (k-3)→Fin k),
      x < y ∧ y < top ∧ Function.Bijective p ∧
      (∀ b,Function.Injective (m b)) ∧ Set.range (m false)=Set.range (m true) ∧
      (∀ i,localLabel top x y (p i)∈S ↔ i.val%2=0) ∧
      (∀ b i,s(m b (i,false),m b (i,true))∈edgeOrbit
        ((((localLabel top x y (p (start6 b i))).val+1:ℕ)):OddAbsorberCycle.V k)) ∧
      Function.Injective r ∧ Even (k-3) ∧
      (∀ z,(∃ i,r i=z) ↔ z∈remainingPairs top x y) ∧
      Function.Injective (residualDir r) ∧
      (univ.image (residualDir r)=(removedLabels top x y)ᶜ) ∧
      (residualSet r S).card=k-3 ∧
      ((residualSet r S).image (residualDir r)=S\removedLabels top x y) ∧
      ∀ i b,label i b∈residualSet r S ↔ label (r i) b∈S := by
  let top : Fin k := ⟨k-1,by omega⟩
  obtain ⟨x,y,hxy,hyt,p,v,hp,hv,hc,he⟩:=selected_odd_absorber hk hk3 S hS
  obtain ⟨r,hrI,hr⟩:=pair_indexing top x y hxy hyt
  have hk' : Even (k-3) := by
    obtain ⟨n,hn⟩:=hk
    exact ⟨n-1,by omega⟩
  refine ⟨x,y,p,match6 v,r,hxy,hyt,hp,match6_inj v hv,?_,hc,?_,hrI,hk',hr,residualDir_inj r hrI,
    residualDir_image top x y r hr,residualSet_card top x y hxy hyt p hp S hS hc r hrI hr,
    residualSet_image top x y r hr S,residualSet_label r S⟩
  · rw [match6_range,match6_range]
  · intro b i
    exact match6_edge v (fun j=>(((localLabel top x y (p j)).val+1:ℕ):OddAbsorberCycle.V k)) he b i

theorem residual_partition_grouping {k : ℕ} (hk : Odd k) (hk3 : 3≤k)
    (S : Finset (Fin (2*k))) (hS : S.card=k) :
    let top : Fin k := ⟨k-1,by omega⟩
    ∃ (x y : Fin k) (p : Fin 6→Fin 6) (m : Bool→Fin 3×Bool→OddAbsorberCycle.V k)
      (r : Fin (k-3)→Fin k) (π : Fin (k-3)→Fin (k-3)),
      x < y ∧ y < top ∧ Function.Bijective p ∧
      (∀ b,Function.Injective (m b)) ∧ Set.range (m false)=Set.range (m true) ∧
      (∀ i,localLabel top x y (p i)∈S ↔ i.val%2=0) ∧
      (∀ b i,s(m b (i,false),m b (i,true))∈edgeOrbit
        ((((localLabel top x y (p (start6 b i))).val+1:ℕ)):OddAbsorberCycle.V k)) ∧
      Function.Injective r ∧ Function.Injective (residualDir r) ∧
      univ.image (residualDir r)=(removedLabels top x y)ᶜ ∧
      Function.Involutive π ∧ (∀ i,π i≠i) ∧
      ∀ i,score (colorOf S) (r i)+score (colorOf S) (r (π i))=2 := by
  obtain ⟨x,y,p,m,r,hxy,hyt,hp,hm,hR,hc,he,hrI,hEven,hr,hD,hDIm,hC,hIm,hcol⟩:=
    residual_partition hk hk3 S hS
  obtain ⟨π,hπ,hfix,hbal⟩:=pairing hEven (colorOf (residualSet r S)) (score_balance _ hC)
  have hc' (i : Fin (k-3)) (b : Bool) : colorOf (residualSet r S) i b=colorOf S (r i) b := by
    by_cases hh : label (r i) b∈S
    · have hh' := (hcol i b).mpr hh
      simp [colorOf,hh,hh']
    · have hh' : label i b∉residualSet r S := fun h=>(hh ((hcol i b).mp h))
      simp [colorOf,hh,hh']
  have hs' (i : Fin (k-3)) : score (colorOf (residualSet r S)) i=score (colorOf S) (r i) := by
    simp only [score,hc']
  refine ⟨x,y,p,m,r,π,hxy,hyt,hp,hm,hR,hc,he,hrI,hD,hDIm,hπ,hfix,?_⟩
  intro i
  simpa only [hs'] using hbal i

#print axioms residual_partition
#print axioms residual_partition_grouping
end OddResidualActual
