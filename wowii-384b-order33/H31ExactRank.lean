import H31LocalRoles
import H31LowDegreeActual
import H31ScoreBridge
import H31Floor

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : H31Profile G} {r : H31Case}
variable {u : H31Cone G d r.a} {v : H31Cone G d r.b}

namespace H31Frame

theorem bad_single (F : H31Frame u v) (w : V) (h : u.status w=2 ∨ v.status w=2) :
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

noncomputable def marginal (F : H31Frame u v) (w : V) : ℕ :=
  ((F.P.powersetCard r.k).filter (fun K => w∈alwaysOmit (cutNbrs G) F.L F.C K)).card

theorem exact_rank (F : H31Frame u v) (hInj : Set.InjOn (triangleCount G) (highVertices G:Set V))
    (hk : 17≤r.k ∧ r.k≤19)
    (i : Fin 31) (hw : (d.e i).val∈F.P) :
    let w := (d.e i).val
    h31Floor r (max35Mask d.m) d.near F.low.pair i.val +
      h31Price r (u.status w) (v.status w) (F.low.lowSingleCount w) (F.low.lowPairSupport w) (F.low.leafSupport w) ≤
      (F.marginal w : ℤ) := by
  classical
  dsimp only
  let w := (d.e i).val
  let X := F.low.lowSingleCount w
  let Y := F.low.lowPairSupport w
  let Z := F.low.leafSupport w
  let D := h31Nom (max35Mask d.m) d.near i.val
  let E := h31Eff r i.val D (u.status w) (v.status w) X Y Z
  let B := decide (u.status w=2 ∨ v.status w=2)
  let R := h31Known (u.status w) (v.status w) X Y Z
  have hpEq := F.Pcard r rfl rfl
  have hp : 29≤F.P.card ∧ F.P.card≤31 := by
    rw [hpEq]; unfold h31P
    split <;> split <;> omega
  have hR := F.fixed_card w hw
  change (fixedNeighbors G F.P F.C w).card=R at hR
  have hAdj (c z : V) (hc : c∈F.C) (hz : z∈insert c (cutNbrs G c)) : z∈highVertices G := by
    rcases mem_insert.mp hz with e | h
    · exact e.symm ▸ F.C_high hc
    · exact (mem_sdiff.mp (F.center_neighbors hc h)).1
  have hRole (J : Fin 8) (s : H31Cone G d J) (hMark : s.marks⊆F.C) :
      max35RoleDeg J (s.status w)≤(cutNbrs G w).card := by
    unfold max35RoleDeg
    split
    · rename_i he
      have hGood := (s.good_iff w).mp he
      have ha := (s.good_neighbor hGood).1
      refine s.good_high_degree ?_ w hGood
      exact hInj.mono (fun _ hz=>hAdj _ _ (hMark (s.present ha)) hz)
    · split
      · exact s.bad_degree w ((s.bad_iff w).mp ‹_›)
      · exact Nat.zero_le _
  have hA := hRole r.a u (fun _ h=>F.mem_C.mpr (Or.inl h))
  have hB' := hRole r.b v (fun _ h=>F.mem_C.mpr (Or.inr h))
  have hLo : h31LowDegree (i.val+2) (h31X X Y) (if Z then 1 else 0)≤(cutNbrs G w).card :=
    F.low.low_rank_lower w (mem_sdiff.mp hw).1 _ (d.lower i) (by have := i.isLt; omega)
  have hD1 : E≤(usableNeighbors G F.C w).card := by
    rw [usableNeighbors_card,F.unsafe_eq_badMarks,F.badMarks_card]
    exact Nat.sub_le_sub_right (max_le (max_le (d.degree i) (max_le hA hB')) hLo) _
  have hLowTag := F.low.low_tag_valid w
  have hXY : X=0 ∨ Y=false := by
    cases hp : F.low.pair
    · exact Or.inr (by
        have h : (!F.low.lowPairSupport w)=true := by simpa only [hp,Bool.false_eq_true,if_false] using hLowTag
        change F.low.lowPairSupport w=false
        cases he : F.low.lowPairSupport w
        · rfl
        · simp [he] at h)
    · exact Or.inl (by
        have h : decide (X=0)=true := by simpa only [hp,if_true] using hLowTag
        exact of_decide_eq_true h)
  have hBounds : 1≤E ∧ E≤12 := h31_eff_bounds r d.m d.near i (u.status w) (v.status w) X Y Z hXY
  have hd : 1≤E ∧ E≤F.P.card-1 ∧ E≤(usableNeighbors G F.C w).card :=
    ⟨hBounds.1,by omega,hD1⟩
  have hScore : h31Score (h31P r) r.k E R B≤F.marginal w := by
    rw [←hpEq,←hR]
    by_cases hBad : u.status w=2 ∨ v.status w=2
    · have hb : B=true := decide_eq_true hBad
      rw [hb,h31_score_true _ _ _ _ hp hk hBounds.2]
      obtain ⟨c,hc,hCc,hBc⟩ := F.bad_single w hBad
      have h := fixedNeighbors_rescue G F.P F.C F.L w c E r.k hw F.PC (F.center_neighbors hCc) hc hd
      rwa [hBc] at h
    · have hb : B=false := decide_eq_false hBad
      rw [hb,h31_score_false _ _ _ _ hp hk hBounds.2]
      exact fixedNeighbors_baseline G F.P F.C F.L w E r.k hw F.PC hd
  have hTag : h31ValidTag r F.low.pair i.val (u.status w,v.status w,X,Y,Z)=true := by
    change (h31Status r.a i.val (u.status w) && h31Status r.b i.val (v.status w) &&
      (if F.low.pair then decide (X=0) else !Y))=true
    rw [u.status_allowed i,v.status_allowed i,hLowTag]
    rfl
  apply (h31_floor_le r (max35Mask d.m) d.near F.low.pair i.val (u.status w) (v.status w) X Y Z hTag).trans
  exact_mod_cast hScore

end H31Frame
end Wowii384b.Kernel

