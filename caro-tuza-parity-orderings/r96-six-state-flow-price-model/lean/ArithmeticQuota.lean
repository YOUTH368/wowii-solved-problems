/- SPDX-License-Identifier: MIT -/
import FiniteAssignmentOptimum
import CountFlow
namespace AssignmentPrices
open DirectedEuler
variable {V C L : Type} [DecidableEq V]

/-- A literal quota word of the prescribed length can be read by the
duplicate-free vertex list, with no skipped or repeated physical item. -/
theorem decodeAssignment_word (default : V→C) (vs : List V) (word : List C)
    (hn : vs.Nodup) (hl : vs.length=word.length) :
    vs.map (decodeAssignment default vs word)=word := by
  induction vs generalizing word with
  | nil=>
    have h : word=[] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
    simp [h]
  | cons v vs ih=>
    obtain ⟨hv,hvs⟩:=List.nodup_cons.mp hn
    cases word with
    | nil=>simp at hl
    | cons c cs=>
      have hlen : vs.length=cs.length := by simpa using hl
      have hmap : vs.map (decodeAssignment default (v::vs) (c::cs)) =
          vs.map (decodeAssignment default vs cs) := by
        apply List.map_congr_left
        intro u hu
        have hne : u≠v := fun he=>hv (he ▸ hu)
        simp [decodeAssignment,hne]
      rw [List.map_cons,hmap,ih cs hvs hlen]
      simp [decodeAssignment]

/-- Nonnegative integral category quotas summing to the item count
are feasible on an arbitrary duplicate-free finite physical item list.
No existing assignment or optimizing oracle is assumed. -/
theorem quota_feasible [DecidableEq C] (default : V→C) (vs : List V) (cs : List C) (q : C→Nat)
    (hn : vs.Nodup) (hc : cs.Nodup) (hall : ∀ c,c∈cs)
    (hsum : (cs.map q).sum=vs.length) :
    ∃ a : V→C,∀ c,quota a vs c=q c := by
  let word := expandCounts cs q
  let a := decodeAssignment default vs word
  have hl : vs.length=word.length := by rw [expandCounts_length,hsum]
  have ha : vs.map a=word := decodeAssignment_word default vs word hn hl
  refine ⟨a,?_⟩
  intro c
  have h := edgeCount_expand cs q c hc
  rw [if_pos (hall c)] at h
  change edgeCount c word=q c at h
  rw [←ha] at h
  simpa [edgeCount,quota,List.countP_map,Function.comp_def] using h

/-- Simultaneously realize every label's category quota independently,
without requiring distinct cost profiles or refining graph labels. -/
theorem labeled_quota_feasible [DecidableEq C] [DecidableEq L]
    (lab : V→L) (default : V→C) (vs : List V) (cs : List C) (q : L→C→Nat)
    (hn : vs.Nodup) (hc : cs.Nodup) (hall : ∀ c,c∈cs)
    (hsum : ∀ l,(cs.map (q l)).sum=(vs.filter (fun v=>decide (lab v=l))).length) :
    ∃ a : V→C,∀ l c,quota a (vs.filter (fun v=>decide (lab v=l))) c=q l c := by
  classical
  let classe := fun l=>vs.filter (fun v=>decide (lab v=l))
  have h (l : L) := quota_feasible default (classe l) cs (q l)
    (List.filter_sublist.nodup hn) hc hall (hsum l)
  let chooseA := fun l=>Classical.choose (h l)
  let a := fun v=>chooseA (lab v) v
  refine ⟨a,?_⟩
  intro l c
  have he : ∀ v∈classe l,a v=chooseA l v := by
    intro v hv
    have hv' := (List.mem_filter.mp hv).2
    have hlabel : lab v=l := of_decide_eq_true hv'
    simp only [a,hlabel]
  exact (assignment_agree_quota a (chooseA l) (classe l) he c).trans
    (Classical.choose_spec (h l) c)

#print axioms decodeAssignment_word
#print axioms quota_feasible
#print axioms labeled_quota_feasible
end AssignmentPrices
