/- SPDX-License-Identifier: MIT -/
import BooleanFamilies

namespace BooleanMeasure
open Finset
open scoped BigOperators
variable {n:ℕ}

def dual (F:Family n) : Family n := univ.filter (fun A=>Aᶜ∉F)

def complementBias (q:Fin n→ℚ) : Fin n→ℚ := fun i=>1-q i

theorem dual_mem (F:Family n) (A:Cube n) : A∈dual F ↔ Aᶜ∉F := by simp [dual]

theorem dual_inc (F:Family n) (hF:Increasing F) : Increasing (dual F) := by
  intro A hA B hab
  apply (dual_mem F B).mpr
  intro h
  exact (dual_mem F A).mp hA (hF _ h _ (compl_subset_compl.mpr hab))

theorem dual_dual (F:Family n) : dual (dual F)=F := by
  ext A
  simp [dual_mem]

theorem dual_nonempty (F:Family n) (hp:F≠univ) : (dual F).Nonempty := by
  obtain ⟨A,hA⟩:=not_forall.mp (fun h=>hp (eq_univ_iff_forall.mpr h))
  exact ⟨Aᶜ,(dual_mem F Aᶜ).mpr (by simpa using hA)⟩

theorem dual_proper (F:Family n) (hn:F.Nonempty) : dual F≠univ := by
  obtain ⟨A,hA⟩:=hn
  intro he
  have hh:Aᶜ∈dual F:=he ▸ mem_univ _
  exact (dual_mem F Aᶜ).mp hh (by simpa using hA)

theorem dual_conj (S:Cube n) : dual (conj S)=disj S := by
  classical
  ext A
  simp [dual_mem,conj_mem,disj_mem,subset_iff]
  
theorem dual_disj (S:Cube n) : dual (disj S)=conj S := by rw [←dual_conj,dual_dual]

theorem extend_compl (b:Bool) (A:Cube n) : (extend b A)ᶜ=extend (!b) Aᶜ := by
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · cases b <;> simp [extend_zero]
  · simp [extend_succ]

theorem dual_sect (F:Family (n+1)) (b:Bool) : sect (dual F) b=dual (sect F (!b)) := by
  ext A
  simp [section_mem,dual_mem,extend_compl]

theorem dual_univ : dual (univ:Family n)=∅ := by ext A; simp [dual_mem]

theorem dual_empty : dual (∅:Family n)=univ := by ext A; simp [dual_mem]

theorem weight_compl (q:Fin n→ℚ) (A:Cube n) :
    weight q Aᶜ=weight (complementBias q) A := by
  unfold weight
  apply prod_congr rfl
  intro i _
  by_cases hi:i∈A <;> simp [hi,complementBias]

theorem sum_weight (q:Fin n→ℚ) : mu q univ=1 := by
  induction n with
  | zero => simp [mu,weight]
  | succ n ih =>
    rw [mu_sections,section_univ,section_univ,ih]
    ring

def complEquiv : Cube n ≃ Cube n where
  toFun A:=Aᶜ
  invFun A:=Aᶜ
  left_inv _:=compl_compl _
  right_inv _:=compl_compl _

theorem mu_dual (q:Fin n→ℚ) (F:Family n) : mu q (dual F)=1-mu (complementBias q) F := by
  classical
  have h : mu q (dual F)=mu (complementBias q) Fᶜ := by
    unfold mu
    apply Finset.sum_equiv complEquiv
    · intro A
      simp [complEquiv,dual_mem]
    · intro A _
      change weight q A=weight (complementBias q) Aᶜ
      simpa using (weight_compl q Aᶜ)
  rw [h,←sum_weight (complementBias q)]
  unfold mu
  rw [←sum_add_sum_compl F]
  ring

theorem complementBias_tail (q:Fin (n+1)→ℚ) : tail (complementBias q)=complementBias (tail q) := rfl

theorem complementBias_twice (q:Fin n→ℚ) : complementBias (complementBias q)=q := by
  funext i
  simp [complementBias]

theorem weight_pos (q:Fin n→ℚ) (hq:∀ i,0<q i∧q i<1) (A:Cube n) : 0<weight q A := by
  apply prod_pos
  intro i _
  by_cases hi:i∈A <;> simp [hi,(hq i).1,sub_pos.mpr (hq i).2]

theorem mu_strict (q:Fin n→ℚ) (hq:∀i,0<q i∧q i<1) {A B:Family n} (h:A⊂B) :
    mu q A < mu q B := by
  obtain ⟨x,hxB,hxA⟩:=exists_of_ssubset h
  exact sum_lt_sum_of_subset h.le hxB hxA (weight_pos q hq x) (fun y _ _ => (weight_pos q hq y).le)

theorem mu_mono (q:Fin n→ℚ) (hq:∀i,0<q i∧q i<1) {A B:Family n} (h:A⊆B) :
    mu q A ≤ mu q B := by
  by_cases he:A=B
  · rw [he]
  · exact (mu_strict q hq (Finset.ssubset_iff_subset_ne.mpr ⟨h,he⟩)).le

theorem mu_empty (q:Fin n→ℚ) : mu q ∅=0 := by simp [mu]
#print axioms dual_inc
#print axioms dual_conj
#print axioms dual_dual
#print axioms dual_sect
#print axioms sum_weight
#print axioms mu_dual
#print axioms weight_pos
#print axioms mu_strict
end BooleanMeasure
