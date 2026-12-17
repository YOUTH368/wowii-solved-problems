import H32LocalRoles
import H32LowDegreeActual
import H32ScoreBridge
import H32Floor

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : H32Profile G} {r : H31Case}
variable {u : H32Cone G d r.a} {v : H32Cone G d r.b}

namespace H32Frame

theorem bad_single (F : H32Frame u v) (w : V) (h : u.status w=2 ∨ v.status w=2) :
    ∃ c : V, unsafeMarked G F.C w={c} ∧ c∈F.C ∧ (capBlockers G c w).card=1 := by
  have hExc := u.bad_exclusive v F.compat w
  have hCard : (F.badMarks w).card=1 := by
    rw [F.badMarks_card w]
    rcases h with h | h
    · simp [h,show v.status w≠2 from fun hv=>hExc ⟨h,hv⟩]
    · simp [h,show u.status w≠2 from fun hu=>hExc ⟨hu,h⟩]
  have hQ : ∀ a : Fin 8, max35Defect a≤1 := by decide +kernel
  rcases h with h | h
  · have hw := (u.bad_iff _).mp h
    obtain ⟨ha,hN,hB⟩ := u.bad_neighbor hw
    have hcB : u.c∈F.badMarks w := F.badMarks_mem.mpr (Or.inl ⟨u.present ha,hw⟩)
    have hEq : F.badMarks w={u.c} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hcB) (by simp [hCard])).symm
    have hc := F.mem_C.mpr (Or.inl (u.present ha))
    have hpos := capBlockers_card_pos_of_bad G u.c w hB
    have hle : (capBlockers G u.c w).card≤(capMissingPairs G u.c).card := by
      rw [capBlockers_card G u.c w hN]
      exact card_le_card (filter_subset _ _)
    have hUpper := (hle.trans (u.defect ha)).trans (hQ r.a)
    exact ⟨u.c,by rw [F.unsafe_eq_badMarks]; exact hEq,hc,by omega⟩
  · have hw := (v.bad_iff _).mp h
    obtain ⟨hb,hN,hB⟩ := v.bad_neighbor hw
    have hcB : v.c∈F.badMarks w := F.badMarks_mem.mpr (Or.inr ⟨v.present hb,hw⟩)
    have hEq : F.badMarks w={v.c} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hcB) (by simp [hCard])).symm
    have hc := F.mem_C.mpr (Or.inr (v.present hb))
    have hpos := capBlockers_card_pos_of_bad G v.c w hB
    have hle : (capBlockers G v.c w).card≤(capMissingPairs G v.c).card := by
      rw [capBlockers_card G v.c w hN]
      exact card_le_card (filter_subset _ _)
    have hUpper := (hle.trans (v.defect hb)).trans (hQ r.b)
    exact ⟨v.c,by rw [F.unsafe_eq_badMarks]; exact hEq,hc,by omega⟩

noncomputable def marginal (F : H32Frame u v) (w : V) : ℕ :=
  ((F.P.powersetCard r.k).filter (fun K => w∈alwaysOmit (cutNbrs G) F.L F.C K)).card

theorem exact_rank (F : H32Frame u v)
    (hk : 18≤r.k ∧ r.k≤20)
    (i : Fin 32) (hw : (d.e i).val∈F.P) :
    let w := (d.e i).val
    h32Floor r (max35Mask d.m) d.near false i.val +
      h32Price r (u.status w) (v.status w) (F.low.lowSingleCount w) false (F.low.leafSupport w) ≤
      (F.marginal w : ℤ) := by
  classical
  dsimp only
  let w := (d.e i).val
  let X := F.low.lowSingleCount w
  let Y := false
  let Z := F.low.leafSupport w
  let D := h32Nom (max35Mask d.m) d.near i.val
  let E := h32Eff r i.val D (u.status w) (v.status w) X Y Z
  let B := decide (u.status w=2 ∨ v.status w=2)
  let R := h32Known (u.status w) (v.status w) X Y Z
  have hpEq := F.Pcard r rfl rfl
  have hp : 30≤F.P.card ∧ F.P.card≤32 := by
    rw [hpEq]; unfold h32P
    split <;> split <;> omega
  have hR := F.fixed_card w
  change (fixedNeighbors G F.P F.C w).card=R at hR
  have hA := u.role_degree w
  have hB' := v.role_degree w
  have hRank : (if i.val=31 then 1 else i.val+2)≤triangleCount G w := by
    by_cases h : i.val=31
    · rw [if_pos h]
      exact d.positive i
    · rw [if_neg h]
      exact d.lower i (by have := i.isLt; omega)
  have hLo : h32LowDegree (if i.val=31 then 1 else i.val+2) (h32X X Y) (if Z then 1 else 0)≤(cutNbrs G w).card :=
    F.low.low_rank_lower w _ hRank (by split <;> have := i.isLt <;> omega)
  have hD1 : E≤(usableNeighbors G F.C w).card := by
    rw [usableNeighbors_card,F.unsafe_eq_badMarks,F.badMarks_card]
    exact Nat.sub_le_sub_right (max_le (max_le (d.degree i) (max_le hA hB')) hLo) _
  have hXY : X=0 ∨ Y=false := Or.inr rfl
  have hBounds : 1≤E ∧ E≤12 := h32_eff_bounds r d.m d.near i (u.status w) (v.status w) X Y Z hXY
  have hd : 1≤E ∧ E≤F.P.card-1 ∧ E≤(usableNeighbors G F.C w).card :=
    ⟨hBounds.1,by omega,hD1⟩
  have hScore : h32Score (h32P r) r.k E R B≤F.marginal w := by
    rw [←hpEq,←hR]
    by_cases hBad : u.status w=2 ∨ v.status w=2
    · have hb : B=true := decide_eq_true hBad
      rw [hb,h32_score_true _ _ _ _ hp hk hBounds.2]
      obtain ⟨c,hc,hCc,hBc⟩ := F.bad_single w hBad
      have h := fixedNeighbors_rescue G F.P F.C F.L w c E r.k hw F.PC (F.center_neighbors hCc) hc hd
      rwa [hBc] at h
    · have hb : B=false := decide_eq_false hBad
      rw [hb,h32_score_false _ _ _ _ hp hk hBounds.2]
      exact fixedNeighbors_baseline G F.P F.C F.L w E r.k hw F.PC hd
  have hTag : h32ValidTag r false i.val (u.status w,v.status w,X,Y,Z)=true := by
    change (h32Status r.a i.val (u.status w) && h32Status r.b i.val (v.status w) &&
      (if false then decide (X=0) else (decide (X.val≤1) && !Y)))=true
    have hSu : h32Status r.a i.val (u.status w)=true := u.status_allowed i
    have hSv : h32Status r.b i.val (v.status w)=true := v.status_allowed i
    have hSx : decide (X.val≤1)=true := decide_eq_true (F.low.lowSingle_le w)
    simp only [hSu,hSv,hSx,Bool.false_eq_true,if_false,Y,Bool.not_false,Bool.and_self]

  apply (h32_floor_le r (max35Mask d.m) d.near false i.val (u.status w) (v.status w) X Y Z hTag).trans
  exact_mod_cast hScore

end H32Frame
end Wowii384b.Kernel

