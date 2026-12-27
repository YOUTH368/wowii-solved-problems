/- SPDX-License-Identifier: MIT -/
import LabelChargePartition
import ArithmeticQuota
namespace AssignmentPrices
variable {V L C : Type} [DecidableEq V] [DecidableEq L] [DecidableEq C]

/-- All classwise affine inequalities are jointly equivalent to a single
physical assignment with prescribed per-label quotas and bounds.
Distinct labels are disjoint, so independently attaining class
assignments do not interfere. -/
theorem labelPartition_epigraph
    (lab : V→L) (cost : V→C→Int) (default : V→C)
    (vs : List V) (ls : List L) (cs : List C) (q : L→C→Nat) (z : L→Int)
    (hn : vs.Nodup) (hc : cs.Nodup) (hall : ∀ c,c∈cs)
    (hsum : ∀ l∈ls,(cs.map (q l)).sum=(labelClass lab vs l).length) :
    (∃ a : V→C, ∀ l∈ls, (∀ c,quota a (labelClass lab vs l) c=q l c) ∧
        charge cost a (labelClass lab vs l)≤z l) ↔
    ∀ l∈ls,∀ price∈universalPriceCandidates cost (labelClass lab vs l) cs,
        affinePrice cost price cs (labelClass lab vs l) (q l)≤z l := by
  constructor
  · rintro ⟨a,ha⟩ l hl price _
    have he : q l=quota a (labelClass lab vs l) := funext (fun c=>((ha l hl).1 c).symm)
    rw [he]
    exact Int.le_trans (affinePrice_lower cost price cs (labelClass lab vs l) a hc
      (fun v _=>hall (a v))) (ha l hl).2
  · intro h
    have hclass (l : L) (hl : l∈ls) :
        ∃ b : V→C,(∀ c,quota b (labelClass lab vs l) c=q l c) ∧
          charge cost b (labelClass lab vs l)≤z l := by
      have hn' : (labelClass lab vs l).Nodup := List.filter_sublist.nodup hn
      obtain ⟨a,ha⟩:=quota_feasible default (labelClass lab vs l) cs (q l) hn' hc hall (hsum l hl)
      have he : quota a (labelClass lab vs l)=q l:=funext ha
      obtain ⟨b,hq,hb⟩:=(finite_price_epigraph cost a (labelClass lab vs l) cs hn' hc hall (z l)).mpr
        (by intro price hp;rw [he];exact h l hl price hp)
      exact ⟨b,fun c=>(hq c).symm.trans (ha c),hb⟩
    let chosen : L→V→C := fun l=>if hl : l∈ls then Classical.choose (hclass l hl) else default
    let a : V→C := fun v=>chosen (lab v) v
    refine ⟨a,?_⟩
    intro l hl
    let b := Classical.choose (hclass l hl)
    have hb := Classical.choose_spec (hclass l hl)
    have he : ∀ v∈labelClass lab vs l,a v=b v := by
      intro v hv
      have hh := (labelClass_mem lab vs l v).mp hv
      simp only [a,hh.2,chosen,dif_pos hl,b]
    constructor
    · intro c
      rw [assignment_agree_quota a b _ he]
      exact hb.1 c
    · rw [assignment_agree_charge cost a b _ he]
      exact hb.2

#print axioms labelPartition_epigraph
end AssignmentPrices
