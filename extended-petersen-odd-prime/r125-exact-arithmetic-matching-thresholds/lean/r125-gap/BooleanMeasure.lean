/- SPDX-License-Identifier: MIT -/
import Mathlib

namespace BooleanMeasure
open Finset
open scoped BigOperators
abbrev Cube (n:ℕ) := Finset (Fin n)
abbrev Family (n:ℕ) := Finset (Cube n)
variable {n:ℕ}

def Increasing (F:Family n) : Prop :=
  ∀ A∈F, ∀ B:Cube n, A⊆B→ B∈F

def weight (q:Fin n→ℚ) (A:Cube n) : ℚ :=
  ∏ i, if i∈A then q i else 1-q i

def mu (q:Fin n→ℚ) (F:Family n) : ℚ :=
  ∑ A∈F,weight q A

def conj (S:Cube n) : Family n := univ.filter fun A => S⊆A

def disj (S:Cube n) : Family n := univ.filter fun A => ∃ i∈S,i∈A

def drop (A:Cube (n+1)) : Cube n := univ.filter fun i=> i.succ∈A

def extend (b:Bool) (A:Cube n) : Cube (n+1) :=
  if b then insert 0 (A.map (Fin.succEmb n)) else A.map (Fin.succEmb n)

def sect (F:Family (n+1)) (b:Bool) : Family n :=
  univ.filter fun A=>extend b A∈F

def tail (q:Fin (n+1)→ℚ) : Fin n→ℚ := fun i=>q i.succ

theorem extend_zero (b:Bool) (A:Cube n) : (0:Fin (n+1))∈extend b A ↔ b=true := by
  cases b <;> simp [extend,Fin.succ_ne_zero]

theorem extend_succ (b:Bool) (A:Cube n) (i:Fin n) : i.succ∈extend b A ↔ i∈A := by
  cases b <;> simp [extend,Fin.succ_ne_zero]

theorem drop_extend (b:Bool) (A:Cube n) : drop (extend b A)=A := by
  ext i
  simp [drop,extend_succ]

theorem extend_drop (A:Cube (n+1)) : extend (decide ((0:Fin (n+1))∈A)) (drop A)=A := by
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [extend_zero]
  · simp [extend_succ,drop]

def splitEquiv : Cube (n+1) ≃ Bool×Cube n where
  toFun A := (decide ((0:Fin (n+1))∈A),drop A)
  invFun p := extend p.1 p.2
  left_inv := extend_drop
  right_inv p := by
    rcases p with ⟨b,A⟩
    simp [drop_extend,extend_zero]

theorem extend_subset (b:Bool) {A B:Cube n} (h:A⊆B) : extend b A⊆extend b B := by
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · intro hi; exact (extend_zero b B).mpr ((extend_zero b A).mp hi)
  · intro hi; exact (extend_succ b B j).mpr (h ((extend_succ b A j).mp hi))

theorem extend_false_true (A:Cube n) : extend false A⊆extend true A := by simp [extend]

theorem section_mem (F:Family (n+1)) (b:Bool) (A:Cube n) :
    A∈sect F b ↔ extend b A∈F := by simp [sect]

theorem section_inc (F:Family (n+1)) (h:Increasing F) (b:Bool) : Increasing (sect F b) := by
  intro A hA B hab
  exact (section_mem F b B).mpr (h _ ((section_mem F b A).mp hA) _ (extend_subset b hab))

theorem section_mono (F:Family (n+1)) (h:Increasing F) : sect F false⊆sect F true := by
  intro A hA
  exact (section_mem F true A).mpr (h _ ((section_mem F false A).mp hA) _ (extend_false_true A))

theorem family_eq_sections {F G:Family (n+1)} (h:∀ b,sect F b=sect G b) : F=G := by
  ext A
  let b:=decide ((0:Fin (n+1))∈A)
  let D:=drop A
  have he:extend b D=A:=extend_drop A
  rw [←he,←section_mem,←section_mem,h]

theorem weight_extend (q:Fin (n+1)→ℚ) (b:Bool) (A:Cube n) :
    weight q (extend b A)=(if b then q 0 else 1-q 0)*weight (tail q) A := by
  unfold weight
  rw [Fin.prod_univ_succ]
  simp [extend_zero,extend_succ,tail]

theorem mu_sections (q:Fin (n+1)→ℚ) (F:Family (n+1)) :
    mu q F=(1-q 0)*mu (tail q) (sect F false)+q 0*mu (tail q) (sect F true) := by
  classical
  unfold mu
  have hs : (∑ A∈F,weight q A)=(∑ A:Cube (n+1),if A∈F then weight q A else 0) := by
    rw [←sum_filter]
    congr 1
    ext A
    simp
  rw [hs]
  have he : (∑ A:Cube (n+1),if A∈F then weight q A else 0)=
      ∑ p:Bool×Cube n,if extend p.1 p.2∈F then weight q (extend p.1 p.2) else 0 := by
    apply Fintype.sum_equiv splitEquiv
    intro A
    simp [splitEquiv,extend_drop]
  rw [he,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,weight_extend]
  simp only [Bool.false_eq_true,if_false,if_true]
  have hb (b:Bool) : (∑ A:Cube n,if extend b A∈F then (if b then q 0 else 1-q 0)*weight (tail q) A else 0)=
      (if b then q 0 else 1-q 0)*(∑ A∈sect F b,weight (tail q) A) := by
    rw [←sum_filter,←mul_sum]
    rfl
  have hf:=hb false
  have ht:=hb true
  simp only [Bool.false_eq_true,if_false] at hf
  simp only [if_true] at ht
  rw [hf,ht,add_comm]

#print axioms drop_extend
#print axioms extend_drop
#print axioms splitEquiv
#print axioms section_inc
#print axioms section_mono
#print axioms family_eq_sections
#print axioms mu_sections
end BooleanMeasure
