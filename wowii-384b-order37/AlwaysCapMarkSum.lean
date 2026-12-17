
import AlwaysCapNumeric

namespace Wowii384b.Marking
open Finset
variable {V : Type*} [DecidableEq V]

def alwaysWeight (N : V → Finset V) (P C L1 S : Finset V) (d : V → ℕ)
    (k gain : ℕ) (v : V) : ℕ :=
  if v ∈ P then nominalNumerator P.card (d v) k + (if v∈S then gain else 0) else
  if v ∈ C then alwaysCenterNumerator P.card (N v).card k else
  (P.card-(if v∈L1 then 2 else 1)).choose k

theorem always_exists_of_score (P C L1 L2 S : Finset V) (N : V → Finset V) (d : V → ℕ)
    (k b gain : ℕ)
    (hPC : Disjoint P C) (hPL : Disjoint P (L1∪L2)) (hCL : Disjoint C (L1∪L2))
    (h12 : Disjoint L1 L2) (hSP : S ⊆ P)
    (hself : ∀ v ∈ P, v ∉ N v)
    (hD : ∀ v ∈ P, d v ≤ (N v).card)
    (hD1 : ∀ v ∈ P, 1 ≤ d v)
    (hDcap : ∀ v ∈ P, d v ≤ P.card-1)
    (hGain : ∀ v ∈ P, gain ≤ oneFixedNumerator P.card (d v) k - nominalNumerator P.card (d v) k)
    (hS : ∀ v ∈ S, ∃ a ∈ N v, a ∉ P)
    (hN : ∀ v ∈ C, N v ⊆ P)
    (hLink : ∀ w c, c ∈ C → c ∈ N w → N c ⊆ insert w (N w))
    (hL : ∀ v ∈ L1∪L2, Disjoint (N v) C ∧ 2 ≤ (N v).card)
    (hL1 : ∀ v ∈ L1, (P ∩ N v).card ≤ 2)
    (hL2 : ∀ v ∈ L2, (P ∩ N v).card ≤ 1)
    (hScore : P.card.choose k*b <
       (∑ v ∈ P, nominalNumerator P.card (d v) k) +
       (∑ v ∈ C, alwaysCenterNumerator P.card (N v).card k) +
         (L1.card*(P.card-2).choose k+L2.card*(P.card-1).choose k) + S.card*gain) :
    ∃ K ∈ P.powersetCard k, b < (alwaysOmit N (L1∪L2) C K).card := by
  classical
  let L := L1∪L2
  let h := P.card
  let O := alwaysOmit N L C
  let B := alwaysWeight N P C L1 S d k gain
  let XA (v : V) := if v ∈ S then gain else 0
  let H (v : V) := nominalNumerator h (d v) k
  let A (v : V) := oneFixedNumerator h (d v) k
  have hPCL : Disjoint (P∪C) L := Finset.disjoint_union_left.mpr ⟨hPL,hCL⟩
  have hSub (K : Finset V) (hK : K ∈ P.powersetCard k) : O K ⊆ P∪C∪L :=
    withCapOmissions_subset (P∪C) L C (K∪C) N
      (union_subset_union (mem_powersetCard.mp hK).1 (Subset.rfl))
  have hAug (K : Finset V) (hK : K ∈ P.powersetCard k) : augmentOmit N L K ⊆ O K :=
    augmentOmit_subset_alwaysOmit N L C K
      (Finset.disjoint_left.mpr fun _ hv hc => (Finset.disjoint_left.mp hPC) ((mem_powersetCard.mp hK).1 hv) hc)
      hLink (fun _ hv => (hL _ hv).1)
  have hIncl v : ((P.powersetCard k).filter (fun K => v ∈ omitMarked N K)).card ≤
      ((P.powersetCard k).filter (fun K => v ∈ O K)).card := by
    apply omission_incidence_mono _ _ _ (fun K hK => ?_) v
    intro _ hv
    exact hAug K hK (mem_union_left _ hv)
  have hLocal (v : V) (hv : v ∈ P∪C∪L) :
      B v ≤ ((P.powersetCard k).filter (fun K => v ∈ O K)).card := by
    rcases mem_union.mp hv with hp | hl
    · rcases mem_union.mp hp with hp | hc
      · rw [show B v = H v+XA v from if_pos hp]
        have hdBaseline : H v ≤ ((P.powersetCard k).filter (fun K => v ∈ O K)).card :=
          (actual_degree_baseline P N v _ k hp (hself v hp) (hD v hp) (hDcap v hp)).trans (hIncl v)
        by_cases hs : v ∈ S
        · rw [show XA v = gain from if_pos hs]
          by_cases hh : H v ≤ A v
          · have hg : gain ≤ A v-H v := hGain v hp
            have hc : H v+gain ≤ A v := by omega
            obtain ⟨x,hx,hxp⟩ := hS v hs
            have hdCap : d v ≤ P.card := (hDcap v hp).trans (by omega)
            exact hc.trans ((actual_degree_one_fixed P N v x (d v) k hp
              (hself v hp) hx hxp (hD1 v hp) (hD v hp) hdCap).trans (hIncl v))
          · have hg : gain ≤ A v-H v := hGain v hp
            have hz : gain=0 := by omega
            simpa only [hz,Nat.add_zero] using hdBaseline
        · simpa only [show XA v = 0 from if_neg hs,Nat.add_zero] using hdBaseline
      · have hp : v ∉ P := fun h => (Finset.disjoint_left.mp hPC) h hc
        rw [show B v = alwaysCenterNumerator h (N v).card k by simp only [B,alwaysWeight,h,hp,hc,if_false,if_true]]
        exact alwaysCenter_lower P L C N v k hc (hN v hc) hPC
    · have hp : v ∉ P := fun h => (Finset.disjoint_left.mp hPL) h hl
      have hc : v ∉ C := fun h => (Finset.disjoint_left.mp hCL) h hl
      let r := if v∈L1 then 2 else 1
      rw [show B v = (h-r).choose k by simp only [B,alwaysWeight,h,hp,hc,if_false,r]]
      have hr : (P∩N v).card ≤ r := by
        by_cases hv1 : v∈L1
        · simpa [r,hv1] using hL1 v hv1
        · simpa [r,hv1] using hL2 v ((mem_union.mp hl).resolve_left hv1)
      exact (low_nominal_lower P L N v k r hl (hL v hl).2 hr).trans
        (omission_incidence_mono _ _ _ hAug v)
  have hSumP : (∑ v ∈ P, B v) = (∑ v ∈ P, H v) + S.card*gain := by
    have he : (∑ v ∈ P, B v) = ∑ v ∈ P, (H v+XA v) :=
      sum_congr rfl (fun _ h => if_pos h)
    rw [he,sum_add_distrib]
    apply congrArg (fun z : ℕ => (∑ v ∈ P,H v)+z)
    change (∑ v ∈ P,if v∈S then gain else 0) = _
    rw [← Finset.sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hSP]
    simp
  have hSumC : (∑ v ∈ C, B v) = ∑ v ∈ C, alwaysCenterNumerator h (N v).card k := by
    apply sum_congr rfl
    intro v hc
    have hp : v ∉ P := fun h => (Finset.disjoint_left.mp hPC) h hc
    simp only [B,alwaysWeight,h,hp,hc,if_false,if_true]
  have hSumL : (∑ v ∈ L, B v) = L1.card*(h-2).choose k+L2.card*(h-1).choose k := by
    rw [Finset.sum_union h12]
    have h1 : (∑ v ∈ L1, B v) = L1.card*(h-2).choose k := by
      rw [show (∑ v ∈ L1,B v) = ∑ _v ∈ L1,(h-2).choose k from sum_congr rfl fun v hv => by
        have hl : v ∈ L := mem_union_left _ hv
        have hp : v ∉ P := fun h => (Finset.disjoint_left.mp hPL) h hl
        have hc : v ∉ C := fun h => (Finset.disjoint_left.mp hCL) h hl
        simp only [B,alwaysWeight,h,hp,hc,hv,if_false,if_true]]
      simp
    have h2 : (∑ v ∈ L2, B v) = L2.card*(h-1).choose k := by
      rw [show (∑ v ∈ L2,B v) = ∑ _v ∈ L2,(h-1).choose k from sum_congr rfl fun v hv => by
        have hl : v ∈ L := mem_union_right _ hv
        have hp : v ∉ P := fun h => (Finset.disjoint_left.mp hPL) h hl
        have hc : v ∉ C := fun h => (Finset.disjoint_left.mp hCL) h hl
        have hh : v ∉ L1 := fun h => (Finset.disjoint_left.mp h12) h hv
        simp only [B,alwaysWeight,h,hp,hc,hh,if_false]]
      simp
    rw [h1,h2]
  have hNum : (P.powersetCard k).card*b < ∑ v ∈ P∪C∪L,B v := by
    rw [card_powersetCard,Finset.sum_union hPCL,Finset.sum_union hPC,hSumP,hSumC,hSumL]
    change h.choose k*b < _
    change h.choose k*b < (∑ v ∈ P,H v) +
      (∑ v ∈ C,alwaysCenterNumerator h (N v).card k) +
      (L1.card*(h-2).choose k+L2.card*(h-1).choose k)+S.card*gain at hScore
    omega
  exact exists_omission_gt_of_lower_bounds (P∪C∪L) (P.powersetCard k) O hSub b B hLocal hNum

#print axioms always_exists_of_score
end Wowii384b.Marking
