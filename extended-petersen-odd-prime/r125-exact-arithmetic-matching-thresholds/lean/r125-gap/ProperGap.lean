/- SPDX-License-Identifier: MIT -/
import WeightedGap

namespace BooleanMeasure
open Finset
open scoped BigOperators
variable {n:ℕ}

def gap (p h:Fin n→ℚ) (F:Family n) := mu h F-mu p F

theorem gap_obj (p h:Fin n→ℚ) (F:Family n) : gap p h F=obj p h 1 1 F := by simp [gap,obj]

theorem gap_dual (p h:Fin n→ℚ) (F:Family n) :
    gap p h F=gap (complementBias h) (complementBias p) (dual F) := by
  unfold gap
  rw [mu_dual,mu_dual,complementBias_twice,complementBias_twice]
  ring

theorem gap_conj_ignored (p h:Fin (n+1)→ℚ) (S:Cube n) :
    gap p h (conj (extend false S))=gap (tail p) (tail h) (conj S) := by
  simp only [gap_obj,obj_conj_ignored]

theorem gap_disj_ignored (p h:Fin (n+1)→ℚ) (S:Cube n) :
    gap p h (disj (extend false S))=gap (tail p) (tail h) (disj S) := by
  simp only [gap_obj,obj_disj_ignored]

theorem conj_empty (n:ℕ) : conj (∅:Cube n)=univ := by ext A; simp [conj_mem]

theorem extend_nonempty (b:Bool) {S:Cube n} (h:S.Nonempty) : (extend b S).Nonempty := by
  obtain ⟨i,hi⟩:=h
  exact ⟨i.succ,(extend_succ b S i).mpr hi⟩

theorem extend_true_nonempty (S:Cube n) : (extend true S).Nonempty :=
  ⟨0,(extend_zero true S).mpr rfl⟩

theorem gap_empty_left_reduce (p h:Fin (n+1)→ℚ) (hh:Ordered p h)
    (F:Family (n+1)) (hF:Increasing F) (hn:F.Nonempty) (he:sect F false=∅) :
    ∃ S:Cube (n+1),S.Nonempty∧gap p h (conj S)≤gap p h F∧
      (gap p h (conj S)=gap p h F→F=conj S) := by
  obtain ⟨S,hs,hEq⟩:=weighted_reduce (tail p) (tail h) (ordered_tail hh) (1*h 0) (1*p 0)
    (by simpa using (ordered_high hh 0).1) (by simpa using (hh 0).1)
    (sect F true) (section_inc F hF true) (section_one_nonempty F hF hn)
  refine ⟨extend true S,extend_true_nonempty S,?_,?_⟩
  · rw [gap_obj,gap_obj,obj_conj_added,obj_empty_left _ _ _ _ _ he];exact hs
  · intro heq
    rw [gap_obj,gap_obj,obj_conj_added,obj_empty_left _ _ _ _ _ he] at heq
    apply family_eq_sections
    intro b
    cases b
    · rw [he,section_conj_added_false]
    · rw [section_conj_added_true,hEq heq]

theorem gap_full_one_reduce (p h:Fin (n+1)→ℚ) (hh:Ordered p h)
    (F:Family (n+1)) (hF:Increasing F) (hp:F≠univ) (he:sect F true=univ) :
    ∃ S:Cube (n+1),S.Nonempty∧gap p h (disj S)≤gap p h F∧
      (gap p h (disj S)=gap p h F→F=disj S) := by
  have hz : sect (dual F) false=∅ := by
    rw [dual_sect]
    change dual (sect F true)=∅
    rw [he,dual_univ]
  obtain ⟨S,hS,hs,hEq⟩:=gap_empty_left_reduce (complementBias h) (complementBias p)
    (ordered_compl hh) (dual F) (dual_inc F hF) (dual_nonempty F hp) hz
  refine ⟨S,hS,?_,?_⟩
  · rw [gap_dual p h (disj S),dual_disj,gap_dual p h F]
    exact hs
  · intro heq
    rw [gap_dual p h (disj S),dual_disj,gap_dual p h F] at heq
    have he':=congrArg dual (hEq heq)
    simpa [dual_dual,dual_conj] using he'

theorem gap_equal_sections (p h:Fin (n+1)→ℚ) (F:Family (n+1)) (he:sect F false=sect F true) :
    gap p h F=gap (tail p) (tail h) (sect F true) := by
  simp only [gap_obj,obj_equal_sections _ _ _ _ _ he]

theorem gap_strict_split (p h:Fin (n+1)→ℚ) (hh:Ordered p h) (F:Family (n+1))
    (hF:Increasing F) (hne:sect F false≠sect F true) :
    min (gap (tail p) (tail h) (sect F false)) (gap (tail p) (tail h) (sect F true)) < gap p h F := by
  simp only [gap_obj]
  exact obj_strict_split p h hh 1 1 (by decide) F hF hne

set_option maxHeartbeats 1000000 in
/-- Reduce any nonempty proper increasing family to a principal conjunction
or disjunction of no larger ordered-measure gap, with equality rigidity. -/
theorem gap_reduce (p h:Fin n→ℚ) (hh:Ordered p h) (F:Family n)
    (hF:Increasing F) (hn:F.Nonempty) (hp:F≠univ) :
    ∃ S:Cube n,S.Nonempty ∧
      ((gap p h (conj S)≤gap p h F ∧ (gap p h (conj S)=gap p h F→F=conj S)) ∨
       (gap p h (disj S)≤gap p h F ∧ (gap p h (disj S)=gap p h F→F=disj S))) := by
  induction n with
  | zero => exact (hp ((nonempty_zero_family F hn).trans (conj_empty 0))).elim
  | succ n ih =>
    by_cases he:sect F false=∅
    · obtain ⟨S,hS,hs,hEq⟩:=gap_empty_left_reduce p h hh F hF hn he
      exact ⟨S,hS,Or.inl ⟨hs,hEq⟩⟩
    by_cases hu:sect F true=univ
    · obtain ⟨S,hS,hs,hEq⟩:=gap_full_one_reduce p h hh F hF hp hu
      exact ⟨S,hS,Or.inr ⟨hs,hEq⟩⟩
    have h0 : (sect F false).Nonempty:=nonempty_iff_ne_empty.mpr he
    have h1:=section_one_nonempty F hF hn
    have hp0:=section_zero_proper F hF hp
    by_cases heq:sect F false=sect F true
    · obtain ⟨S,hS,hc|hd⟩:=ih (tail p) (tail h) (ordered_tail hh) (sect F true) (section_inc F hF true) h1 hu
      · refine ⟨extend false S,extend_nonempty false hS,Or.inl ⟨?_,?_⟩⟩
        · rw [gap_conj_ignored,gap_equal_sections _ _ _ heq];exact hc.1
        · intro he'
          rw [gap_conj_ignored,gap_equal_sections _ _ _ heq] at he'
          apply family_eq_sections
          intro b
          cases b
          · rw [section_conj_false,heq,hc.2 he']
          · rw [section_conj_true,hc.2 he']
      · refine ⟨extend false S,extend_nonempty false hS,Or.inr ⟨?_,?_⟩⟩
        · rw [gap_disj_ignored,gap_equal_sections _ _ _ heq];exact hd.1
        · intro he'
          rw [gap_disj_ignored,gap_equal_sections _ _ _ heq] at he'
          apply family_eq_sections
          intro b
          cases b
          · rw [section_disj_false,heq,hd.2 he']
          · rw [section_disj_true,hd.2 he']
    · have hs:=gap_strict_split p h hh F hF heq
      rcases le_total (gap (tail p) (tail h) (sect F false)) (gap (tail p) (tail h) (sect F true)) with hle|hle
      · rw [min_eq_left hle] at hs
        obtain ⟨S,hS,hc|hd⟩:=ih (tail p) (tail h) (ordered_tail hh) (sect F false) (section_inc F hF false) h0 hp0
        · refine ⟨extend false S,extend_nonempty false hS,Or.inl ⟨?_,?_⟩⟩
          · rw [gap_conj_ignored];exact hc.1.trans hs.le
          · rw [gap_conj_ignored];intro he';exact (ne_of_lt (hc.1.trans_lt hs) he').elim
        · refine ⟨extend false S,extend_nonempty false hS,Or.inr ⟨?_,?_⟩⟩
          · rw [gap_disj_ignored];exact hd.1.trans hs.le
          · rw [gap_disj_ignored];intro he';exact (ne_of_lt (hd.1.trans_lt hs) he').elim
      · rw [min_eq_right hle] at hs
        obtain ⟨S,hS,hc|hd⟩:=ih (tail p) (tail h) (ordered_tail hh) (sect F true) (section_inc F hF true) h1 hu
        · refine ⟨extend false S,extend_nonempty false hS,Or.inl ⟨?_,?_⟩⟩
          · rw [gap_conj_ignored];exact hc.1.trans hs.le
          · rw [gap_conj_ignored];intro he';exact (ne_of_lt (hc.1.trans_lt hs) he').elim
        · refine ⟨extend false S,extend_nonempty false hS,Or.inr ⟨?_,?_⟩⟩
          · rw [gap_disj_ignored];exact hd.1.trans hs.le
          · rw [gap_disj_ignored];intro he';exact (ne_of_lt (hd.1.trans_lt hs) he').elim

#print axioms gap_dual
#print axioms gap_empty_left_reduce
#print axioms gap_full_one_reduce
#print axioms gap_reduce
end BooleanMeasure
