/- SPDX-License-Identifier: MIT -/
import Mathlib
noncomputable section
/- SPDX-License-Identifier: MIT -/

namespace RealBooleanMeasure
open Finset
open scoped BigOperators
abbrev Cube (n:ℕ) := Finset (Fin n)
abbrev Family (n:ℕ) := Finset (Cube n)
variable {n:ℕ}

def Increasing (F:Family n) : Prop :=
  ∀ A∈F, ∀ B:Cube n, A⊆B→ B∈F

def weight (q:Fin n→ℝ) (A:Cube n) : ℝ :=
  ∏ i, if i∈A then q i else 1-q i

def mu (q:Fin n→ℝ) (F:Family n) : ℝ :=
  ∑ A∈F,weight q A

def conj (S:Cube n) : Family n := univ.filter fun A => S⊆A

def disj (S:Cube n) : Family n := univ.filter fun A => ∃ i∈S,i∈A

def drop (A:Cube (n+1)) : Cube n := univ.filter fun i=> i.succ∈A

def extend (b:Bool) (A:Cube n) : Cube (n+1) :=
  if b then insert 0 (A.map (Fin.succEmb n)) else A.map (Fin.succEmb n)

def sect (F:Family (n+1)) (b:Bool) : Family n :=
  univ.filter fun A=>extend b A∈F

def tail (q:Fin (n+1)→ℝ) : Fin n→ℝ := fun i=>q i.succ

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

theorem weight_extend (q:Fin (n+1)→ℝ) (b:Bool) (A:Cube n) :
    weight q (extend b A)=(if b then q 0 else 1-q 0)*weight (tail q) A := by
  unfold weight
  rw [Fin.prod_univ_succ]
  simp [extend_zero,extend_succ,tail]

theorem mu_sections (q:Fin (n+1)→ℝ) (F:Family (n+1)) :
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
end RealBooleanMeasure
/- SPDX-License-Identifier: MIT -/

namespace RealBooleanMeasure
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
end RealBooleanMeasure
/- SPDX-License-Identifier: MIT -/

namespace RealBooleanMeasure
open Finset
open scoped BigOperators
variable {n:ℕ}

def dual (F:Family n) : Family n := univ.filter (fun A=>Aᶜ∉F)

def complementBias (q:Fin n→ℝ) : Fin n→ℝ := fun i=>1-q i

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

theorem weight_compl (q:Fin n→ℝ) (A:Cube n) :
    weight q Aᶜ=weight (complementBias q) A := by
  unfold weight
  apply prod_congr rfl
  intro i _
  by_cases hi:i∈A <;> simp [hi,complementBias]

theorem sum_weight (q:Fin n→ℝ) : mu q univ=1 := by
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

theorem mu_dual (q:Fin n→ℝ) (F:Family n) : mu q (dual F)=1-mu (complementBias q) F := by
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

theorem complementBias_tail (q:Fin (n+1)→ℝ) : tail (complementBias q)=complementBias (tail q) := rfl

theorem complementBias_twice (q:Fin n→ℝ) : complementBias (complementBias q)=q := by
  funext i
  simp [complementBias]

theorem weight_pos (q:Fin n→ℝ) (hq:∀ i,0<q i∧q i<1) (A:Cube n) : 0<weight q A := by
  apply prod_pos
  intro i _
  by_cases hi:i∈A <;> simp [hi,(hq i).1,sub_pos.mpr (hq i).2]

theorem mu_strict (q:Fin n→ℝ) (hq:∀i,0<q i∧q i<1) {A B:Family n} (h:A⊂B) :
    mu q A < mu q B := by
  obtain ⟨x,hxB,hxA⟩:=exists_of_ssubset h
  exact sum_lt_sum_of_subset h.le hxB hxA (weight_pos q hq x) (fun y _ _ => (weight_pos q hq y).le)

theorem mu_mono (q:Fin n→ℝ) (hq:∀i,0<q i∧q i<1) {A B:Family n} (h:A⊆B) :
    mu q A ≤ mu q B := by
  by_cases he:A=B
  · rw [he]
  · exact (mu_strict q hq (Finset.ssubset_iff_subset_ne.mpr ⟨h,he⟩)).le

theorem mu_empty (q:Fin n→ℝ) : mu q ∅=0 := by simp [mu]
#print axioms dual_inc
#print axioms dual_conj
#print axioms dual_dual
#print axioms dual_sect
#print axioms sum_weight
#print axioms mu_dual
#print axioms weight_pos
#print axioms mu_strict
end RealBooleanMeasure
/- SPDX-License-Identifier: MIT -/

namespace RealBooleanMeasure
open Finset
open scoped BigOperators
variable {n:ℕ}
def Ordered (p h:Fin n→ℝ) : Prop := ∀ i,0<p i ∧ p i<h i ∧ h i<1

def obj (p h:Fin n→ℝ) (α β:ℝ) (F:Family n) : ℝ := α*mu h F-β*mu p F

theorem ordered_tail {p h:Fin (n+1)→ℝ} (hh:Ordered p h) : Ordered (tail p) (tail h) :=
  fun i=>hh i.succ

theorem ordered_low {p h:Fin n→ℝ} (hh:Ordered p h) : ∀i,0<p i ∧ p i<1 :=
  fun i=>⟨(hh i).1,(hh i).2.1.trans (hh i).2.2⟩

theorem ordered_high {p h:Fin n→ℝ} (hh:Ordered p h) : ∀i,0<h i ∧ h i<1 :=
  fun i=>⟨(hh i).1.trans (hh i).2.1,(hh i).2.2⟩

theorem ordered_compl {p h:Fin n→ℝ} (hh:Ordered p h) :
    Ordered (complementBias h) (complementBias p) := by
  intro i
  obtain ⟨h1,h2,h3⟩:=hh i
  unfold complementBias
  exact ⟨by linarith,by linarith,by linarith⟩

theorem obj_empty_left (p h:Fin (n+1)→ℝ) (α β:ℝ) (F:Family (n+1))
    (he:sect F false=∅) :
    obj p h α β F=obj (tail p) (tail h) (α*h 0) (β*p 0) (sect F true) := by
  unfold obj
  rw [mu_sections,mu_sections,he,mu_empty,mu_empty]
  ring

theorem obj_split (p h:Fin (n+1)→ℝ) (α β:ℝ) (F:Family (n+1)) :
    obj p h α β F=(1-h 0)*obj (tail p) (tail h) α β (sect F false)+
      h 0*obj (tail p) (tail h) α β (sect F true)+
      β*(h 0-p 0)*(mu (tail p) (sect F true)-mu (tail p) (sect F false)) := by
  unfold obj
  rw [mu_sections,mu_sections]
  ring

theorem obj_equal_sections (p h:Fin (n+1)→ℝ) (α β:ℝ) (F:Family (n+1))
    (he:sect F false=sect F true) :
    obj p h α β F=obj (tail p) (tail h) α β (sect F true) := by
  rw [obj_split,he]
  ring

theorem obj_strict_split (p h:Fin (n+1)→ℝ) (hh:Ordered p h) (α β:ℝ) (hβ:0<β)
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

theorem obj_conj_added (p h:Fin (n+1)→ℝ) (α β:ℝ) (S:Cube n) :
    obj p h α β (conj (extend true S)) =
      obj (tail p) (tail h) (α*h 0) (β*p 0) (conj S) := by
  rw [obj_empty_left _ _ _ _ _ (section_conj_added_false _),section_conj_added_true]

theorem obj_conj_ignored (p h:Fin (n+1)→ℝ) (α β:ℝ) (S:Cube n) :
    obj p h α β (conj (extend false S))=obj (tail p) (tail h) α β (conj S) := by
  rw [obj_equal_sections _ _ _ _ _ (by rw [section_conj_false,section_conj_true]),section_conj_true]

theorem obj_disj_ignored (p h:Fin (n+1)→ℝ) (α β:ℝ) (S:Cube n) :
    obj p h α β (disj (extend false S))=obj (tail p) (tail h) α β (disj S) := by
  rw [obj_equal_sections _ _ _ _ _ (by rw [section_disj_false,section_disj_true]),section_disj_true]

set_option maxHeartbeats 1000000 in
/-- Weighted reduction to a principal conjunction, including strict equality. -/
theorem weighted_reduce (p h:Fin n→ℝ) (hh:Ordered p h) (α β:ℝ) (hα:0<α) (hβ:0<β)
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
end RealBooleanMeasure
/- SPDX-License-Identifier: MIT -/

namespace RealBooleanMeasure
open Finset
open scoped BigOperators
variable {n:ℕ}

def gap (p h:Fin n→ℝ) (F:Family n) := mu h F-mu p F

theorem gap_obj (p h:Fin n→ℝ) (F:Family n) : gap p h F=obj p h 1 1 F := by simp [gap,obj]

theorem gap_dual (p h:Fin n→ℝ) (F:Family n) :
    gap p h F=gap (complementBias h) (complementBias p) (dual F) := by
  unfold gap
  rw [mu_dual,mu_dual,complementBias_twice,complementBias_twice]
  ring

theorem gap_conj_ignored (p h:Fin (n+1)→ℝ) (S:Cube n) :
    gap p h (conj (extend false S))=gap (tail p) (tail h) (conj S) := by
  simp only [gap_obj,obj_conj_ignored]

theorem gap_disj_ignored (p h:Fin (n+1)→ℝ) (S:Cube n) :
    gap p h (disj (extend false S))=gap (tail p) (tail h) (disj S) := by
  simp only [gap_obj,obj_disj_ignored]

theorem conj_empty (n:ℕ) : conj (∅:Cube n)=univ := by ext A; simp [conj_mem]

theorem extend_nonempty (b:Bool) {S:Cube n} (h:S.Nonempty) : (extend b S).Nonempty := by
  obtain ⟨i,hi⟩:=h
  exact ⟨i.succ,(extend_succ b S i).mpr hi⟩

theorem extend_true_nonempty (S:Cube n) : (extend true S).Nonempty :=
  ⟨0,(extend_zero true S).mpr rfl⟩

theorem gap_empty_left_reduce (p h:Fin (n+1)→ℝ) (hh:Ordered p h)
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

theorem gap_full_one_reduce (p h:Fin (n+1)→ℝ) (hh:Ordered p h)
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

theorem gap_equal_sections (p h:Fin (n+1)→ℝ) (F:Family (n+1)) (he:sect F false=sect F true) :
    gap p h F=gap (tail p) (tail h) (sect F true) := by
  simp only [gap_obj,obj_equal_sections _ _ _ _ _ he]

theorem gap_strict_split (p h:Fin (n+1)→ℝ) (hh:Ordered p h) (F:Family (n+1))
    (hF:Increasing F) (hne:sect F false≠sect F true) :
    min (gap (tail p) (tail h) (sect F false)) (gap (tail p) (tail h) (sect F true)) < gap p h F := by
  simp only [gap_obj]
  exact obj_strict_split p h hh 1 1 (by norm_num) F hF hne

set_option maxHeartbeats 1000000 in
/-- Reduce any nonempty proper increasing family to a principal conjunction
or disjunction of no larger ordered-measure gap, with equality rigidity. -/
theorem gap_reduce (p h:Fin n→ℝ) (hh:Ordered p h) (F:Family n)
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
end RealBooleanMeasure
/- SPDX-License-Identifier: MIT -/

namespace RealBooleanMeasure
open Finset
open scoped BigOperators
variable {n:ℕ}

theorem prod_extend_false (q:Fin (n+1)→ℝ) (S:Cube n) :
    ∏ i∈extend false S,q i = ∏ i∈S,tail q i := by
  simp [extend,Finset.prod_map,tail]

theorem prod_extend_true (q:Fin (n+1)→ℝ) (S:Cube n) :
    ∏ i∈extend true S,q i = q 0*(∏ i∈S,tail q i) := by
  simp [extend,Finset.prod_map,tail,Fin.succ_ne_zero]

theorem mu_conj (q:Fin n→ℝ) (S:Cube n) : mu q (conj S)=∏ i∈S,q i := by
  induction n with
  | zero =>
    have he:S=∅:=by ext i;exact Fin.elim0 i
    rw [he,conj_empty,sum_weight,prod_empty]
  | succ n ih =>
    have he:=extend_drop S
    let b:=decide ((0:Fin (n+1))∈S)
    let A:=drop S
    change extend b A=S at he
    rw [←he]
    cases b
    · rw [mu_sections,section_conj_false,section_conj_true,ih,prod_extend_false]
      ring
    · rw [mu_sections,section_conj_added_false,section_conj_added_true,mu_empty,ih,prod_extend_true]
      ring

theorem mu_disj (q:Fin n→ℝ) (S:Cube n) :
    mu q (disj S)=1-∏ i∈S,(1-q i) := by
  rw [←dual_conj,mu_dual,mu_conj]
  rfl

def andGap (p h:Fin n→ℝ) (S:Cube n) :=
  (∏i∈S,h i)-(∏i∈S,p i)

def orGap (p h:Fin n→ℝ) (S:Cube n) :=
  (∏i∈S,(1-p i))-(∏i∈S,(1-h i))

theorem conj_gap_value (p h:Fin n→ℝ) (S:Cube n) : gap p h (conj S)=andGap p h S := by
  simp [gap,andGap,mu_conj]

theorem disj_gap_value (p h:Fin n→ℝ) (S:Cube n) : gap p h (disj S)=orGap p h S := by
  simp only [gap,orGap,mu_disj]
  ring

local instance : DecidableEq ℝ := Classical.decEq ℝ

def gapValues (p h:Fin n→ℝ) : Finset ℝ :=
  (univ.filter fun S:Cube n=>S.Nonempty).image (andGap p h) ∪
  (univ.filter fun S:Cube n=>S.Nonempty).image (orGap p h)

theorem gapValues_nonempty {n:ℕ} (hn:0<n) (p h:Fin n→ℝ) : (gapValues p h).Nonempty := by
  let i:Fin n:=⟨0,hn⟩
  exact ⟨_,mem_union_left _ (mem_image.mpr ⟨{i},mem_filter.mpr ⟨mem_univ _,singleton_nonempty _⟩,rfl⟩)⟩

theorem gapValues_mem (p h:Fin n→ℝ) (S:Cube n) (hS:S.Nonempty) :
    andGap p h S∈gapValues p h ∧ orGap p h S∈gapValues p h :=
  ⟨mem_union_left _ (mem_image.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,hS⟩,rfl⟩),
   mem_union_right _ (mem_image.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,hS⟩,rfl⟩)⟩

theorem gap_lower (p h:Fin n→ℝ) (hh:Ordered p h) (hn:0<n) (F:Family n)
    (hF:Increasing F) (hN:F.Nonempty) (hP:F≠univ) :
    (gapValues p h).min' (gapValues_nonempty hn p h)≤gap p h F := by
  obtain ⟨S,hS,hc|hd⟩:=gap_reduce p h hh F hF hN hP
  · have hv : (gapValues p h).min' (gapValues_nonempty hn p h) ≤ andGap p h S := min'_le _ _ (gapValues_mem p h S hS).1
    rw [←conj_gap_value] at hv
    exact hv.trans hc.1
  · have hv : (gapValues p h).min' (gapValues_nonempty hn p h) ≤ orGap p h S := min'_le _ _ (gapValues_mem p h S hS).2
    rw [←disj_gap_value] at hv
    exact hv.trans hd.1

/-- Exact minimum and complete equality classification for heterogeneous
coordinatewise strictly ordered measures. -/
theorem gap_equal_iff (p h:Fin n→ℝ) (hh:Ordered p h) (hn:0<n) (F:Family n)
    (hF:Increasing F) (hN:F.Nonempty) (hP:F≠univ) :
    gap p h F=(gapValues p h).min' (gapValues_nonempty hn p h) ↔
      ∃S:Cube n,S.Nonempty∧
        ((F=conj S ∧ andGap p h S=(gapValues p h).min' (gapValues_nonempty hn p h)) ∨
         (F=disj S ∧ orGap p h S=(gapValues p h).min' (gapValues_nonempty hn p h))) := by
  constructor
  · intro he
    obtain ⟨S,hS,hc|hd⟩:=gap_reduce p h hh F hF hN hP
    · have hv : (gapValues p h).min' (gapValues_nonempty hn p h) ≤ andGap p h S := min'_le _ _ (gapValues_mem p h S hS).1
      rw [←conj_gap_value] at hv
      have heq:=le_antisymm hc.1 (he ▸ hv)
      exact ⟨S,hS,Or.inl ⟨hc.2 heq,by rw [←conj_gap_value,heq,he]⟩⟩
    · have hv : (gapValues p h).min' (gapValues_nonempty hn p h) ≤ orGap p h S := min'_le _ _ (gapValues_mem p h S hS).2
      rw [←disj_gap_value] at hv
      have heq:=le_antisymm hd.1 (he ▸ hv)
      exact ⟨S,hS,Or.inr ⟨hd.2 heq,by rw [←disj_gap_value,heq,he]⟩⟩
  · rintro ⟨S,_,⟨rfl,he⟩|⟨rfl,he⟩⟩
    · rw [conj_gap_value,he]
    · rw [disj_gap_value,he]

theorem gap_attained (p h:Fin n→ℝ) (hn:0<n) :
    ∃ F:Family n,Increasing F∧F.Nonempty∧F≠univ∧
      gap p h F=(gapValues p h).min' (gapValues_nonempty hn p h) := by
  have hm:=min'_mem (gapValues p h) (gapValues_nonempty hn p h)
  rcases mem_union.mp hm with hh|hh
  · obtain ⟨S,hs,he⟩:=mem_image.mp hh
    have hS: S.Nonempty:=(mem_filter.mp hs).2
    exact ⟨conj S,conj_inc S,conj_nonempty S,conj_proper hS,(conj_gap_value p h S).trans he⟩
  · obtain ⟨S,hs,he⟩:=mem_image.mp hh
    have hS: S.Nonempty:=(mem_filter.mp hs).2
    exact ⟨disj S,disj_inc S,disj_nonempty hS,disj_proper S,(disj_gap_value p h S).trans he⟩

theorem complementary_ordered (p:Fin n→ℝ) (hp:∀ i,0<p i∧p i<1/2) :
    Ordered p (complementBias p) := by
  intro i
  obtain ⟨h1,h2⟩:=hp i
  simp only [complementBias]
  exact ⟨h1,by linarith,by linarith⟩

theorem complementary_same_gap (p:Fin n→ℝ) (S:Cube n) :
    orGap p (complementBias p) S=andGap p (complementBias p) S := by
  simp [orGap,andGap,complementBias]

/-- Complementary ordered measure lower bound and equality rigidity in
the form needed by the prime-support arithmetic reduction. -/
theorem complementary_reduce (p:Fin n→ℝ) (hp:∀i,0<p i∧p i<1/2)
    (F:Family n) (hF:Increasing F) (hN:F.Nonempty) (hP:F≠univ) :
    ∃S:Cube n,S.Nonempty∧andGap p (complementBias p) S≤gap p (complementBias p) F∧
      (andGap p (complementBias p) S=gap p (complementBias p) F→
        F=conj S∨F=disj S) := by
  obtain ⟨S,hS,hc|hd⟩:=gap_reduce p (complementBias p) (complementary_ordered p hp) F hF hN hP
  · rw [conj_gap_value] at hc
    exact ⟨S,hS,hc.1,fun h=>Or.inl (hc.2 h)⟩
  · rw [disj_gap_value,complementary_same_gap] at hd
    exact ⟨S,hS,hd.1,fun h=>Or.inr (hd.2 h)⟩

#print axioms mu_conj
#print axioms mu_disj
#print axioms gap_lower
#print axioms gap_equal_iff
#print axioms gap_attained
#print axioms complementary_reduce
end RealBooleanMeasure
/- SPDX-License-Identifier: MIT -/
namespace RealBooleanMeasure
open Finset
open scoped BigOperators
variable {n j : ℕ}
def initialSegment (n j : ℕ) : Cube n := univ.filter fun i => i.val < j

theorem prefix_map (h : j ≤ n) :
    univ.map (Fin.castLEEmb h) = initialSegment n j := by
  ext x
  simp only [mem_map,mem_univ,true_and,initialSegment,mem_filter]
  constructor
  · rintro ⟨i,rfl⟩
    exact i.isLt
  · intro hx
    exact ⟨⟨x.val,hx⟩,Fin.ext rfl⟩

theorem prefix_card (h : j ≤ n) : (initialSegment n j).card = j := by
  rw [←prefix_map h,card_map,card_univ,Fintype.card_fin]

theorem rank_le (e:Fin j ↪o Fin n) (i:Fin j) : i.val ≤ (e i).val := by
  obtain ⟨t,ht⟩:=i
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have hprev : t < j := by omega
    have hlt : (⟨t,hprev⟩:Fin j) < ⟨t+1,ht⟩ := by exact Nat.lt_succ_self t
    have he:=e.strictMono hlt
    have hh:=ih hprev
    change (e ⟨t,hprev⟩).val < (e ⟨t+1,ht⟩).val at he
    change t + 1 ≤ (e ⟨t+1,ht⟩).val
    change t ≤ (e ⟨t,hprev⟩).val at hh
    omega

theorem prefix_product_gap (p : Fin n→ℝ) (hp:∀ i,0<p i∧p i<1/2)
    (hs:StrictAnti p) (S:Cube n) :
    andGap p (complementBias p) (initialSegment n S.card) ≤ andGap p (complementBias p) S ∧
    (andGap p (complementBias p) (initialSegment n S.card) = andGap p (complementBias p) S →
      S = initialSegment n S.card) := by
  have hc : S.card ≤ n := by simpa using card_le_univ S
  let e:=S.orderEmbOfFin rfl
  let f:=Fin.castLEEmb hc
  have hS : univ.map e.toEmbedding=S:=map_orderEmbOfFin_univ S rfl
  have hP : univ.map f=initialSegment n S.card:=prefix_map hc
  have hle (i:Fin S.card) : f i ≤ e i := rank_le e i
  have hl (i:Fin S.card) : p (e i) ≤ p (f i) := hs.antitone (hle i)
  have hpos (i:Fin S.card) : 0 ≤ p (e i) := (hp _).1.le
  have hpos' (i:Fin S.card) : 0 ≤ 1-p (f i) := by linarith [(hp (f i)).2]
  have hprod := prod_le_prod (s:= (univ:Finset (Fin S.card))) (fun i _=>hpos i) (fun i _=>hl i)
  have hprod' := prod_le_prod (s:= (univ:Finset (Fin S.card))) (fun i _=>hpos' i)
    (fun i _=>sub_le_sub_left (hl i) 1)
  have hgapP : andGap p (complementBias p) (initialSegment n S.card) =
      (∏ i, (1-p (f i)))-(∏ i,p (f i)) := by
    rw [←hP]
    simp [andGap,complementBias,prod_map]
  have hgapS : andGap p (complementBias p) S =
      (∏ i, (1-p (e i)))-(∏ i,p (e i)) := by
    conv_lhs => rw [←hS]
    simp [andGap,complementBias,prod_map]
  rw [hgapP,hgapS]
  constructor
  · linarith
  · intro he
    by_contra hne
    have hdiff : ∃ i,e i≠f i := by
      by_contra h
      push Not at h
      have hef : e.toEmbedding=f:=Function.Embedding.ext h
      rw [hef,hP] at hS
      exact hne hS.symm
    obtain ⟨i,hi⟩:=hdiff
    have hh : f i < e i := lt_of_le_of_ne (hle i) hi.symm
    have hstrict := prod_lt_prod (s:= (univ:Finset (Fin S.card)))
      (fun i _=>(hp (e i)).1) (fun i _=>hl i) ⟨i,mem_univ _,hs hh⟩
    linarith

#print axioms prefix_card
#print axioms rank_le
#print axioms prefix_product_gap
end RealBooleanMeasure
