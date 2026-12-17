import T31Local
import T31Bridge
import MultiLowRank34

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {extra : Bool} {d : T31Profile G extra} {r : H31Case}
variable {u : T31Cone G d r.a}

namespace T31Frame

theorem low_rank_lower (F : T31Frame u) (w : V) (q : ℕ) (hr : 0<q)
    (hQ : q≤triangleCount G w) (hq : q<52) :
    h31LowDegree q 0 (if F.leaf w then 1 else 0)≤(cutNbrs G w).card := by
  let L : Finset V := if F.leaf w then {F.z} else ∅
  let z : ℕ := if F.leaf w then 1 else 0
  have hL : L⊆cutNbrs G w := by
    by_cases h : F.leaf w=true
    · rw [show L={F.z} by simp [L,h],singleton_subset_iff]
      exact mem_cutNbrs.mpr (mem_cutNbrs.mp (show w∈cutNbrs G F.z from of_decide_eq_true h)).symm
    · simp [L,h]
  have hD (v : V) (hv : v∈L) : (cutNbrs G v).card≤2 := by
    by_cases h : F.leaf w=true
    · have he : v=F.z := by simpa [L,h] using hv
      simp [he,F.zNbrs]
    · simp [L,h] at hv
  have hLF : (L.filter (fun v=>(cutNbrs G v).card=2))=∅ := by
    by_cases h : F.leaf w=true <;> simp [L,h,F.zNbrs]
  have hC : L.card=z := by
    by_cases h : F.leaf w=true <;> simp [L,z,h]
  have h := low_neighbors_rank_degree G w L q hL hD hQ hq
  rw [hLF,card_empty,hC] at h
  by_cases he : q=1
  · simpa [h31LowDegree,z,hr.ne',he] using h.1 (by omega)
  · simpa [h31LowDegree,z,hr.ne',he] using h.2 (by omega)

noncomputable def marginal (F : T31Frame u) (w : V) : ℕ :=
  ((F.P.powersetCard r.k).filter (fun K => w∈alwaysOmit (cutNbrs G) F.L F.C K)).card

theorem exact_rank (F : T31Frame u)
    (hTrue : r.a=0 ∨ max35Defect r.a≠0 ∨ extra=false)
    (hInject : extra=false → Set.InjOn (triangleCount G) (highVertices G:Set V))
    (hk : 16≤r.k ∧ r.k≤18) (i : Fin (t31H extra)) (hw : (d.e i).val∈F.P) :
    let w := (d.e i).val
    t31Floor extra d.upper r d.near i.val + t31Price r (u.status w) (F.leaf w) ≤
      (F.marginal w : ℤ) := by
  classical
  dsimp only
  let w := (d.e i).val
  let Z := F.leaf w
  let q := if i.val=29 then 1 else i.val+2
  let E := t31Eff r i.val (t31Nom d.upper d.near i.val) (u.status w) Z
  let B := decide (u.status w=2)
  let R := t31Known (u.status w) Z
  let g := (fixedNeighbors G F.P F.C w).card
  have hp : 28≤F.P.card ∧ F.P.card≤30 := by
    rw [F.Pcard]
    unfold t31P t31H
    split <;> split <;> omega
  have hi : i.val<30 := i.isLt.trans_le (by cases extra <;> decide)
  have hRank : q≤triangleCount G w := by
    by_cases h : i.val=29
    · simp only [q,if_pos h]; exact d.positive i
    · simp only [q,if_neg h]; exact d.lower i (by omega)
  have hLo : h31LowDegree q 0 (if Z then 1 else 0)≤(cutNbrs G w).card :=
    F.low_rank_lower w q (by unfold q; split <;> omega) hRank (by unfold q; split <;> omega)
  have hD1 : E≤(usableNeighbors G F.C w).card := by
    rw [usableNeighbors_card,F.unsafe_card]
    exact Nat.sub_le_sub_right (max_le (max_le (d.degree i) (u.role_degree w hTrue hInject)) hLo) _
  have hBounds : 1≤E ∧ E≤12 :=
    t31_eff_bounds r d.upper d.near ⟨i.val,hi⟩ (u.status w) Z
  have hd : 1≤E ∧ E≤F.P.card-1 ∧ E≤(usableNeighbors G F.C w).card :=
    ⟨hBounds.1,by omega,hD1⟩
  have hScore : t31Score F.P.card r.k E g B≤F.marginal w := by
    by_cases hBad : u.status w=2
    · have hb : B=true := decide_eq_true hBad
      rw [hb,t31_score_true _ _ _ _ hp hk hBounds.2]
      obtain ⟨hc,hCc,hBc⟩ := F.bad_single w hBad
      have h := fixedNeighbors_rescue G F.P F.C F.L w u.c E r.k hw F.PC (F.center_neighbors hCc) hc hd
      rwa [hBc] at h
    · have hb : B=false := decide_eq_false hBad
      rw [hb,t31_score_false _ _ _ _ hp hk hBounds.2]
      exact fixedNeighbors_baseline G F.P F.C F.L w E r.k hw F.PC hd
  have hMono := t31_known_mono F.P.card r.k E R g B hp hk hBounds (F.known_bound w)
  apply (t31_floor_le r extra d.upper d.near i.val (u.status w) Z (u.status_allowed i)).trans
  rw [←F.Pcard]
  exact_mod_cast hMono.trans hScore

end T31Frame
end Wowii384b.Kernel

