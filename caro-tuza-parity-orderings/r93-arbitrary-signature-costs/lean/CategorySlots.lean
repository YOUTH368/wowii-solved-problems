/- SPDX-License-Identifier: MIT -/
import AssignmentPrices
import CountFlow
namespace AssignmentPrices
variable {V C E : Type}

/-- A permutation of emitted labels admits an actual ordering of vertices
whose assigned categories match the word, even with repeated categories. -/
theorem lift_assignment_word [BEq V] [LawfulBEq V] (a : V→C)
    (vs : List V) (word : List C) (hp : (vs.map a).Perm word) :
    ∃ order,vs.Perm order ∧ order.map a=word := by
  induction word generalizing vs with
  | nil=>
    have h : vs=[] := List.length_eq_zero_iff.mp (by simpa using hp.length_eq)
    subst vs
    exact ⟨[],.nil,rfl⟩
  | cons c word ih=>
    have hc : c∈vs.map a := hp.mem_iff.mpr (by simp)
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hc
    have h₁ := List.perm_cons_erase hv
    have h₂ := (h₁.map a).symm.trans hp
    simp only [List.map_cons,he] at h₂
    obtain ⟨rest,hr,hm⟩ := ih (vs.erase v) h₂.cons_inv
    exact ⟨v::rest,h₁.trans (.cons v hr),by simp [he,hm]⟩

theorem lift_assignment_counts [DecidableEq C] [BEq V] [LawfulBEq V] [BEq C] [LawfulBEq C]
    (a : V→C) (vs : List V) (word : List C)
    (hq : ∀ c,quota a vs c=word.countP (fun d=>decide (d=c))) :
    ∃ order,vs.Perm order ∧ order.map a=word := by
  apply lift_assignment_word a vs word
  apply List.perm_iff_count.mpr
  intro c
  simp only [List.count_eq_countP,List.countP_map,Function.comp_def]
  have h := hq c
  unfold quota at h
  calc
    vs.countP (fun x=>a x == c)=vs.countP (fun x=>decide (a x=c)) := by
      apply List.countP_congr
      intro x _
      by_cases he : a x=c <;> simp [he]
    _=word.countP (fun d=>decide (d=c)) := h
    _=word.countP (fun x=>x == c) := by
      apply List.countP_congr
      intro x _
      by_cases he : x=c <;> simp [he]

theorem charge_perm (cost : V→C→Int) (a : V→C) {vs ws : List V}
    (hp : vs.Perm ws) : charge cost a vs=charge cost a ws := by
  induction hp with
  | nil=>rfl
  | cons v _ ih=>simp [charge] at ih ⊢;rw [ih]
  | swap a b l=>simp [charge];omega
  | trans _ _ ih₁ ih₂=>exact ih₁.trans ih₂

def slotCharge (cost : V→C→Int) : List V→List C→Int
  | v::vs,c::cs=>cost v c+slotCharge cost vs cs
  | _,_=>0

theorem slotCharge_map (cost : V→C→Int) (a : V→C) (vs : List V) :
    slotCharge cost vs (vs.map a)=charge cost a vs := by
  induction vs with
  | nil=>rfl
  | cons v vs ih=>simp [slotCharge,charge] at ih ⊢;rw [ih]

open DirectedEuler
/-- Category quota is a linear arc count, so any physical assignment to
these quotas can be lifted to the actual emitted-category word, at precisely
its assignment charge. -/
theorem flow_assignment_lift [DecidableEq C] [BEq V] [LawfulBEq V] [BEq C] [LawfulBEq C]
    (cost : V→C→Int) (a : V→C) (cat : E→C)
    (types trace : List E) (x : E→Nat) (vs : List V)
    (hp : (expandCounts types x).Perm trace)
    (hq : ∀ c,quota a vs c=linearLabelCount cat types x c) :
    ∃ order,vs.Perm order ∧ order.map a=trace.map cat ∧
      slotCharge cost order (trace.map cat)=charge cost a vs := by
  have hword : ∀ c,quota a vs c=(trace.map cat).countP (fun d=>decide (d=c)) := by
    intro c
    rw [hq c,←labelCount_expand, labelCount_perm cat c hp]
    simp [labelCount,List.countP_map,Function.comp_def]
  obtain ⟨ord,hp',he⟩ := lift_assignment_counts a vs (trace.map cat) hword
  exact ⟨ord,hp',he,by rw [←he,slotCharge_map,←charge_perm cost a hp']⟩

#print axioms lift_assignment_word
#print axioms lift_assignment_counts
#print axioms charge_perm
#print axioms slotCharge_map
#print axioms flow_assignment_lift
end AssignmentPrices
