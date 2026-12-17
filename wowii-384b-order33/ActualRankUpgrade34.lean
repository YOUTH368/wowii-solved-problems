import CapRankCapacity34
import CapSaturatedBlockers34

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ranked_actual_cap_high (G : SimpleGraph V) (c : V) (h : 3≤(cutNbrs G c).card-(capMissingPairs G c).card) :
    cutNbrs G c⊆highVertices G := by
  intro w hw
  exact mem_highVertices.mpr (h.trans (capNeighbor_degree G c w hw))

/-- At ordinal 25, a degree-eight near-cap requires six later good
neighbors. At most 31 high slots cannot accommodate them. -/
theorem near_rank25_forced_degree9 (G : SimpleGraph V) {h t : ℕ}
    (e : Fin h ≃ (highVertices G:Set V)) (i : Fin h) (hi : i.val=25) (hh : h≤31) (ht : i.val<t)
    (hr : 27≤triangleCount G (e i).val)
    (hOrder : ∀ a b : Fin h, a<b → b.val<t → triangleCount G (e a).val<triangleCount G (e b).val) :
    9≤(cutNbrs G (e i).val).card := by
  let c := (e i).val
  let d := (cutNbrs G c).card
  have h3 : 3≤d := mem_highVertices.mp (e i).prop
  change 27≤triangleCount G c at hr
  have hL : 27≤d.choose 2 := hr.trans (triangleCount_le_choose_cutNbrs G c)
  have hd8 : 8≤d := rank_degree_lower 27 d (by decide) h3 hL
  change 9≤d
  by_contra hNo
  have he : d=8 := by omega
  have hq : (capMissingPairs G c).card≤1 := by
    rw [capMissingPairs_card]
    change d.choose 2-triangleCount G c≤1
    rw [he]
    change 28-triangleCount G c≤1
    omega
  have hHigh := ranked_actual_cap_high G c (by change 3≤d-_; omega)
  have hFit := cap_defect_degree_fits_later G _ e i ht hOrder hHigh
  change d-2*(capMissingPairs G c).card≤h-1-i.val at hFit
  omega

theorem near_rank30_forced_degree10 (G : SimpleGraph V) {h t : ℕ}
    (e : Fin h ≃ (highVertices G:Set V)) (i : Fin h) (hi : i.val=30) (hh : h≤31) (ht : i.val<t)
    (hr : 32≤triangleCount G (e i).val)
    (hOrder : ∀ a b : Fin h, a<b → b.val<t → triangleCount G (e a).val<triangleCount G (e b).val) :
    10≤(cutNbrs G (e i).val).card := by
  let c := (e i).val
  let d := (cutNbrs G c).card
  have h3 : 3≤d := mem_highVertices.mp (e i).prop
  change 32≤triangleCount G c at hr
  have hL : 32≤d.choose 2 := hr.trans (triangleCount_le_choose_cutNbrs G c)
  have hd9 : 9≤d := rank_degree_lower 32 d (by decide) h3 hL
  change 10≤d
  by_contra hNo
  have he : d=9 := by omega
  have hq : (capMissingPairs G c).card≤4 := by
    rw [capMissingPairs_card]
    change d.choose 2-triangleCount G c≤4
    rw [he]
    change 36-triangleCount G c≤4
    omega
  have hHigh := ranked_actual_cap_high G c (by change 3≤d-_; omega)
  have hFit := cap_defect_degree_fits_later G _ e i ht hOrder hHigh
  change d-2*(capMissingPairs G c).card≤h-1-i.val at hFit
  omega

/-- A degree-nine near-cap at the last representative of a high profile
with one extra slot must have a saturated defect matching. Its unique
good neighbor occupies the extra slot and has degree at least nine. -/
theorem near_rank30_degree9_saturated (G : SimpleGraph V)
    (e : Fin 32 ≃ (highVertices G:Set V)) (i j : Fin 32) (hi : i.val=30) (hj : j.val=31)
    (hr : 32≤triangleCount G (e i).val) (hd : (cutNbrs G (e i).val).card=9)
    (hOrder : ∀ a b : Fin 32, a<b → b.val<31 → triangleCount G (e a).val<triangleCount G (e b).val) :
    let c := (e i).val
    (capMissingPairs G c).card=4 ∧ (capBadVertices G c).card=8 ∧
      (e j).val∈cutNbrs G c\capBadVertices G c ∧ 9≤(cutNbrs G (e j).val).card ∧
      (∀ w∈capBadVertices G c, (capBlockers G c w).card=1) := by
  dsimp only
  let c := (e i).val
  change 32≤triangleCount G c at hr
  have hq : (capMissingPairs G c).card≤4 := by
    rw [capMissingPairs_card]
    rw [show (cutNbrs G c).card=9 from hd]
    change 36-triangleCount G c≤4
    omega
  have hHigh := ranked_actual_cap_high G c (by rw [hd]; omega)
  have hFit := capGood_neighbors_fit_later G _ e i (t:=31) (by omega) hOrder hHigh
  change (cutNbrs G c\capBadVertices G c).card≤32-1-i.val at hFit
  rw [card_sdiff_of_subset (capBadVertices_subset G c),hd] at hFit
  have hB := capBadVertices_card_le G c
  have hB8 : (capBadVertices G c).card=8 := by omega
  have hQ4 : (capMissingPairs G c).card=4 := by omega
  have hEx := cap_last_good_extra G _ e i j (by omega) (by omega)
    (fun a b hab hb => hOrder a b hab (by omega)) hHigh (by change 2*(capMissingPairs G c).card<(cutNbrs G c).card; rw [hd]; omega)
  refine ⟨hQ4,hB8,hEx.1,hd ▸ hEx.2,?_⟩
  intro w hw
  exact capBlockers_card_one_of_saturated G c w (by omega) hw

#print axioms near_rank25_forced_degree9
#print axioms near_rank30_forced_degree10
#print axioms near_rank30_degree9_saturated
end Wowii384b.Kernel

