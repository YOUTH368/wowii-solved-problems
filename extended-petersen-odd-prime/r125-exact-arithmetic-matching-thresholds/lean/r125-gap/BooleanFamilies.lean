/- SPDX-License-Identifier: MIT -/
import BooleanMeasure

namespace BooleanMeasure
open Finset
open scoped BigOperators
variable {n:ℕ}

theorem conj_mem (S A:Cube n) : A∈conj S ↔ S⊆A := by simp [conj]

theorem disj_mem (S A:Cube n) : A∈disj S ↔ ∃ i∈S,i∈A := by simp [disj]

theorem conj_inc (S:Cube n) : Increasing (conj S) := by
  intro A ha B hab
  exact (conj_mem S B).mpr (((conj_mem S A).mp ha).trans hab)

theorem disj_inc (S:Cube n) : Increasing (disj S) := by
  intro A ha B hab
  obtain ⟨i,hi,hA⟩:=(disj_mem S A).mp ha
  exact (disj_mem S B).mpr ⟨i,hi,hab hA⟩

theorem conj_nonempty (S:Cube n) : (conj S).Nonempty :=
  ⟨S,(conj_mem S S).mpr (fun _ h=>h)⟩

theorem disj_nonempty {S:Cube n} (h:S.Nonempty) : (disj S).Nonempty := by
  obtain ⟨i,hi⟩:=h
  exact ⟨S,(disj_mem S S).mpr ⟨i,hi,hi⟩⟩

theorem conj_proper {S:Cube n} (h:S.Nonempty) : conj S≠univ := by
  intro he
  have hh: (∅:Cube n)∈conj S := he ▸ mem_univ _
  have hsub: S⊆∅:=(conj_mem S ∅).mp hh
  exact h.ne_empty (subset_empty.mp hsub)

theorem disj_proper (S:Cube n) : disj S≠univ := by
  intro he
  obtain ⟨i,_,hi⟩:=(disj_mem S ∅).mp (he ▸ mem_univ _)
  exact notMem_empty i hi

theorem extend_subset_iff (b:Bool) (A B:Cube n) : extend b A⊆extend b B ↔ A⊆B := by
  constructor
  · intro h i hi
    exact (extend_succ b B i).mp (h ((extend_succ b A i).mpr hi))
  · exact extend_subset b

theorem section_conj_false (S:Cube n) : sect (conj (extend false S)) false=conj S := by
  ext A
  simp [section_mem,conj_mem,extend_subset_iff]

theorem section_conj_true (S:Cube n) : sect (conj (extend false S)) true=conj S := by
  ext A
  simp only [section_mem,conj_mem]
  constructor
  · intro h i hi
    exact (extend_succ true A i).mp (h ((extend_succ false S i).mpr hi))
  · intro h i hi
    revert hi
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [extend_zero]
    · simp only [extend_succ]
      exact fun hj=>h hj

theorem section_conj_added_false (S:Cube n) : sect (conj (extend true S)) false=∅ := by
  ext A
  simp only [section_mem,conj_mem,notMem_empty,iff_false]
  intro h
  have h0: (0:Fin (n+1))∈extend true S := (extend_zero true S).mpr rfl
  exact Bool.false_ne_true ((extend_zero false A).mp (h h0))

theorem section_conj_added_true (S:Cube n) : sect (conj (extend true S)) true=conj S := by
  ext A
  simp [section_mem,conj_mem,extend_subset_iff]

theorem section_disj_false (S:Cube n) : sect (disj (extend false S)) false=disj S := by
  ext A
  simp only [section_mem,disj_mem]
  constructor
  · rintro ⟨i,hi,hA⟩
    revert hi hA
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [extend_zero]
    · simp only [extend_succ]
      exact fun hi hj=>⟨j,hi,hj⟩
  · rintro ⟨i,hi,hA⟩
    exact ⟨i.succ,(extend_succ false S i).mpr hi,(extend_succ false A i).mpr hA⟩

theorem section_disj_true (S:Cube n) : sect (disj (extend false S)) true=disj S := by
  ext A
  simp only [section_mem,disj_mem]
  constructor
  · rintro ⟨i,hi,hA⟩
    revert hi hA
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [extend_zero]
    · simp only [extend_succ]
      exact fun hi hj=>⟨j,hi,hj⟩
  · rintro ⟨i,hi,hA⟩
    exact ⟨i.succ,(extend_succ false S i).mpr hi,(extend_succ true A i).mpr hA⟩

theorem section_disj_added_false (S:Cube n) : sect (disj (extend true S)) false=disj S := by
  ext A
  simp only [section_mem,disj_mem]
  constructor
  · rintro ⟨i,hi,hA⟩
    revert hi hA
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [extend_zero]
    · simp only [extend_succ]
      exact fun hi hj=>⟨j,hi,hj⟩
  · rintro ⟨i,hi,hA⟩
    exact ⟨i.succ,(extend_succ true S i).mpr hi,(extend_succ false A i).mpr hA⟩

theorem section_disj_added_true (S:Cube n) : sect (disj (extend true S)) true=univ := by
  ext A
  simp only [section_mem,disj_mem,mem_univ,iff_true]
  exact ⟨0,(extend_zero true S).mpr rfl,(extend_zero true A).mpr rfl⟩

theorem section_empty (b:Bool) : sect (∅:Family (n+1)) b=∅ := by
  ext A; simp [section_mem]

theorem section_univ (b:Bool) : sect (univ:Family (n+1)) b=univ := by
  ext A; simp [section_mem]

theorem section_one_nonempty (F:Family (n+1)) (hF:Increasing F) (hn:F.Nonempty) :
    (sect F true).Nonempty := by
  obtain ⟨A,hA⟩:=hn
  have he:=hF A hA univ (subset_univ _)
  refine ⟨univ,(section_mem F true univ).mpr ?_⟩
  convert he using 1
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [extend_zero]
  · simp [extend_succ]

theorem section_zero_proper (F:Family (n+1)) (hF:Increasing F) (hp:F≠univ) :
    sect F false≠univ := by
  intro he
  apply hp
  apply eq_univ_iff_forall.mpr
  intro A
  have h0: (∅:Cube n)∈sect F false := he ▸ mem_univ _
  have h0F : (∅:Cube (n+1))∈F := by simpa [extend] using (section_mem F false ∅).mp h0
  exact hF ∅ h0F A (empty_subset _)

theorem nonempty_zero_family (F:Family 0) (h:F.Nonempty) : F=conj ∅ := by
  have hA : ∀ A:Cube 0,A=∅ := by intro A; ext i; exact Fin.elim0 i
  obtain ⟨A,hA'⟩:=h
  have hm: (∅:Cube 0)∈F := hA A ▸ hA'
  ext B
  rw [hA B]
  simp [conj_mem,hm]


#print axioms conj_inc
#print axioms disj_inc
#print axioms section_conj_false
#print axioms section_conj_true
#print axioms section_conj_added_false
#print axioms section_conj_added_true
#print axioms section_disj_false
#print axioms section_disj_true
#print axioms section_disj_added_false
#print axioms section_disj_added_true
#print axioms section_one_nonempty
#print axioms section_zero_proper
#print axioms nonempty_zero_family
end BooleanMeasure
