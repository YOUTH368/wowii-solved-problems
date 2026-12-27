/- SPDX-License-Identifier: MIT -/
import FiniteAssignmentOptimum
namespace AssignmentPrices
variable {V L C : Type} [DecidableEq L] [DecidableEq C]

def labelClass (lab : V→L) (vs : List V) (l : L) : List V :=
  vs.filter (fun v=>decide (lab v=l))

omit [DecidableEq C] in theorem labelClass_mem (lab : V→L) (vs : List V) (l : L) (v : V) :
    v∈labelClass lab vs l ↔ v∈vs ∧ lab v=l := by simp [labelClass]

omit [DecidableEq C] in
/-- Cost partition over actual labels, without assuming costs homogeneous
among vertices having the same graph label. -/
theorem label_charge_partition (lab : V→L) (cost : V→C→Int)
    (a : V→C) (vs : List V) (ls : List L) (hl : ls.Nodup)
    (hm : ∀ v∈vs,lab v∈ls) :
    charge cost a vs=(ls.map (fun l=>charge cost a (labelClass lab vs l))).sum := by
  induction vs with
  | nil=>
    change 0=(ls.map (fun _=> (0:Int))).sum
    have aux (xs : List L) : (xs.map (fun _=>(0:Int))).sum=0 := by
      induction xs with
      | nil=>rfl
      | cons x xs ih=>simp [ih]
    exact (aux ls).symm
  | cons v vs ih=>
    have hmap : ls.map (fun l=>charge cost a (labelClass lab (v::vs) l)) =
      ls.map (fun l=>(if lab v=l then cost v (a v) else 0)+charge cost a (labelClass lab vs l)) := by
      apply List.map_congr_left
      intro l _
      by_cases he : lab v=l <;> simp [labelClass,he,charge]
    rw [hmap,sum_add]
    have hpoint := one_price (fun _=>cost v (a v)) ls (lab v) hl
    rw [hpoint,if_pos (hm v List.mem_cons_self),←ih (fun u hu=>hm u (List.mem_cons_of_mem _ hu))]
    simp [charge]

theorem label_pair_quota (lab : V→L) (a : V→C) (vs : List V) (l : L) (c : C) :
    quota (fun v=>(lab v,a v)) vs (l,c)=quota a (labelClass lab vs l) c := by
  induction vs with
  | nil=>rfl
  | cons v vs ih=>
    by_cases hl : lab v=l <;> by_cases hc : a v=c <;>
      simp [quota,labelClass,hl,hc] at ih ⊢ <;> omega

theorem label_quota_sum (lab : V→L) (a : V→C) (vs : List V)
    (cs : List C) (hn : cs.Nodup) (hc : ∀ v∈vs,a v∈cs) (l : L) :
    (cs.map (fun c=>quota a (labelClass lab vs l) c)).sum=(labelClass lab vs l).length := by
  have h := quotaPrice_eq (fun _=>1) a cs (labelClass lab vs l) hn
    (fun v hv=>hc v ((labelClass_mem lab vs l v).mp hv).1)
  unfold quotaPrice at h
  simp at h
  have he : ∀ (xs : List C), ((xs.map (fun c=>(quota a (labelClass lab vs l) c : Int))).sum) =
      (((xs.map (fun c=>quota a (labelClass lab vs l) c)).sum : Nat):Int) := by
    intro xs
    induction xs with
    | nil=>rfl
    | cons c xs ih=>simp [ih]
  rw [he] at h
  have hconst (xs : List V) : (xs.map (fun _=>(1:Int))).sum=(xs.length:Int) := by
    induction xs with
    | nil=>rfl
    | cons x xs ih=>simp [ih,Int.add_comm]
  rw [hconst] at h
  omega

#print axioms labelClass_mem
#print axioms label_charge_partition
#print axioms label_pair_quota
#print axioms label_quota_sum
end AssignmentPrices
