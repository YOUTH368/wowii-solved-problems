/- SPDX-License-Identifier: MIT -/
import BooleanDual

namespace BooleanMeasure
open Finset
open scoped BigOperators
variable {n:ℕ}
def Ordered (p h:Fin n→ℚ) : Prop := ∀ i,0<p i ∧ p i<h i ∧ h i<1

def obj (p h:Fin n→ℚ) (α β:ℚ) (F:Family n) : ℚ := α*mu h F-β*mu p F

theorem ordered_tail {p h:Fin (n+1)→ℚ} (hh:Ordered p h) : Ordered (tail p) (tail h) :=
  fun i=>hh i.succ

theorem ordered_low {p h:Fin n→ℚ} (hh:Ordered p h) : ∀i,0<p i ∧ p i<1 :=
  fun i=>⟨(hh i).1,(hh i).2.1.trans (hh i).2.2⟩

theorem ordered_high {p h:Fin n→ℚ} (hh:Ordered p h) : ∀i,0<h i ∧ h i<1 :=
  fun i=>⟨(hh i).1.trans (hh i).2.1,(hh i).2.2⟩

theorem ordered_compl {p h:Fin n→ℚ} (hh:Ordered p h) :
    Ordered (complementBias h) (complementBias p) := by
  intro i
  obtain ⟨h1,h2,h3⟩:=hh i
  unfold complementBias
  exact ⟨by linarith,by linarith,by linarith⟩

theorem obj_empty_left (p h:Fin (n+1)→ℚ) (α β:ℚ) (F:Family (n+1))
    (he:sect F false=∅) :
    obj p h α β F=obj (tail p) (tail h) (α*h 0) (β*p 0) (sect F true) := by
  unfold obj
  rw [mu_sections,mu_sections,he,mu_empty,mu_empty]
  ring

theorem obj_split (p h:Fin (n+1)→ℚ) (α β:ℚ) (F:Family (n+1)) :
    obj p h α β F=(1-h 0)*obj (tail p) (tail h) α β (sect F false)+
      h 0*obj (tail p) (tail h) α β (sect F true)+
      β*(h 0-p 0)*(mu (tail p) (sect F true)-mu (tail p) (sect F false)) := by
  unfold obj
  rw [mu_sections,mu_sections]
  ring

theorem obj_equal_sections (p h:Fin (n+1)→ℚ) (α β:ℚ) (F:Family (n+1))
    (he:sect F false=sect F true) :
    obj p h α β F=obj (tail p) (tail h) α β (sect F true) := by
  rw [obj_split,he]
  ring

theorem obj_strict_split (p h:Fin (n+1)→ℚ) (hh:Ordered p h) (α β:ℚ) (hβ:0<β)
    (F:Family (n+1)) (hF:Increasing F) (hne:sect F false≠sect F true) :
    min (obj (tail p) (tail h) α β (sect F false)) (obj (tail p) (tail h) α β (sect F true)) <
      obj p h α β F := by
  have hstrict : mu (tail p) (sect F false) < mu (tail p) (sect F true) :=
    mu_strict _ (ordered_low (ordered_tail hh)) (Finset.ssubset_iff_subset_ne.mpr ⟨section_mono F hF,hne⟩)
  have hpos : 0<β*(h 0-p 0)*(mu (tail p) (sect F true)-mu (tail p) (sect F false)) :=
    mul_pos (mul_pos hβ (sub_pos.mpr (hh 0).2.1)) (sub_pos.mpr hstrict)
  have hp1:0≤1-h 0:=sub_nonneg.mpr (hh 0).2.2.le
  have hp0:0≤h 0:=(ordered_high hh 0).1.le
  rw [obj_split]
  rcases le_total (obj (tail p) (tail h) α β (sect F false)) (obj (tail p) (tail h) α β (sect F true)) with hle|hle
  · rw [min_eq_left hle]
    have hm:=mul_le_mul_of_nonneg_left hle hp0
    nlinarith
  · rw [min_eq_right hle]
    have hm:=mul_le_mul_of_nonneg_left hle hp1
    nlinarith

theorem obj_conj_added (p h:Fin (n+1)→ℚ) (α β:ℚ) (S:Cube n) :
    obj p h α β (conj (extend true S)) =
      obj (tail p) (tail h) (α*h 0) (β*p 0) (conj S) := by
  rw [obj_empty_left _ _ _ _ _ (section_conj_added_false _),section_conj_added_true]

theorem obj_conj_ignored (p h:Fin (n+1)→ℚ) (α β:ℚ) (S:Cube n) :
    obj p h α β (conj (extend false S))=obj (tail p) (tail h) α β (conj S) := by
  rw [obj_equal_sections _ _ _ _ _ (by rw [section_conj_false,section_conj_true]),section_conj_true]

theorem obj_disj_ignored (p h:Fin (n+1)→ℚ) (α β:ℚ) (S:Cube n) :
    obj p h α β (disj (extend false S))=obj (tail p) (tail h) α β (disj S) := by
  rw [obj_equal_sections _ _ _ _ _ (by rw [section_disj_false,section_disj_true]),section_disj_true]

set_option maxHeartbeats 1000000 in
/-- Weighted reduction to a principal conjunction, including strict equality. -/
theorem weighted_reduce (p h:Fin n→ℚ) (hh:Ordered p h) (α β:ℚ) (hα:0<α) (hβ:0<β)
    (F:Family n) (hF:Increasing F) (hn:F.Nonempty) :
    ∃ S:Cube n,obj p h α β (conj S)≤obj p h α β F ∧
      (obj p h α β (conj S)=obj p h α β F→F=conj S) := by
  induction n generalizing α β with
  | zero =>
    have he:=nonempty_zero_family F hn
    exact ⟨∅,le_of_eq (congrArg (obj p h α β) he.symm),fun _=>he⟩
  | succ n ih =>
    have h1:=section_one_nonempty F hF hn
    have htail:=ordered_tail hh
    by_cases he:sect F false=∅
    · obtain ⟨S,hs,hEq⟩:=ih (tail p) (tail h) htail (α*h 0) (β*p 0)
        (mul_pos hα (ordered_high hh 0).1) (mul_pos hβ (hh 0).1) (sect F true) (section_inc F hF true) h1
      refine ⟨extend true S,?_,?_⟩
      · rw [obj_conj_added,obj_empty_left _ _ _ _ _ he];exact hs
      · intro hEq'
        rw [obj_conj_added,obj_empty_left _ _ _ _ _ he] at hEq'
        apply family_eq_sections
        intro b
        cases b
        · rw [he,section_conj_added_false]
        · rw [section_conj_added_true,hEq hEq']
    · have h0: (sect F false).Nonempty:=nonempty_iff_ne_empty.mpr he
      by_cases heq:sect F false=sect F true
      · obtain ⟨S,hs,hEq⟩:=ih (tail p) (tail h) htail α β hα hβ (sect F true) (section_inc F hF true) h1
        refine ⟨extend false S,?_,?_⟩
        · rw [obj_conj_ignored,obj_equal_sections _ _ _ _ _ heq];exact hs
        · intro hEq'
          rw [obj_conj_ignored,obj_equal_sections _ _ _ _ _ heq] at hEq'
          apply family_eq_sections
          intro b
          cases b
          · rw [section_conj_false,heq,hEq hEq']
          · rw [section_conj_true,hEq hEq']
      · have hstrict:=obj_strict_split p h hh α β hβ F hF heq
        rcases le_total (obj (tail p) (tail h) α β (sect F false)) (obj (tail p) (tail h) α β (sect F true)) with hle|hle
        · rw [min_eq_left hle] at hstrict
          obtain ⟨S,hs,_⟩:=ih (tail p) (tail h) htail α β hα hβ (sect F false) (section_inc F hF false) h0
          refine ⟨extend false S,?_,?_⟩
          · rw [obj_conj_ignored];exact hs.trans hstrict.le
          · rw [obj_conj_ignored]
            intro he'
            exact (ne_of_lt (hs.trans_lt hstrict) he').elim
        · rw [min_eq_right hle] at hstrict
          obtain ⟨S,hs,_⟩:=ih (tail p) (tail h) htail α β hα hβ (sect F true) (section_inc F hF true) h1
          refine ⟨extend false S,?_,?_⟩
          · rw [obj_conj_ignored];exact hs.trans hstrict.le
          · rw [obj_conj_ignored]
            intro he'
            exact (ne_of_lt (hs.trans_lt hstrict) he').elim

#print axioms obj_empty_left
#print axioms obj_split
#print axioms obj_equal_sections
#print axioms obj_strict_split
#print axioms weighted_reduce
end BooleanMeasure
