/- SPDX-License-Identifier: MIT -/
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Union

namespace ReserveMoment
open Finset

variable {Ω G T : Type*} [Fintype Ω] [DecidableEq G] [DecidableEq T]

/-- A finite weighted expectation, independent of any implementation of
the sampling distribution. All later estimates use only joint moments. -/
noncomputable def avg (w : Ω→ℝ) (X : Ω→ℝ) : ℝ := ∑ ω,w ω*X ω

theorem avg_const (w : Ω→ℝ) (c : ℝ) (hw : ∑ ω,w ω=1) :
    avg w (fun _=>c)=c := by
  unfold avg
  rw [←sum_mul,hw,one_mul]

theorem avg_mono (w : Ω→ℝ) (X Y : Ω→ℝ) (hw : ∀ ω,0≤w ω)
    (h : ∀ ω,X ω≤Y ω) : avg w X≤avg w Y := by
  apply sum_le_sum
  intro ω _
  exact mul_le_mul_of_nonneg_left (h ω) (hw ω)

omit [DecidableEq T] in
theorem avg_sum (w : Ω→ℝ) (I : Finset T) (X : T→Ω→ℝ) :
    avg w (fun ω=>∑ i∈I,X i ω)=∑ i∈I,avg w (X i) := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]

theorem avg_const_mul (w : Ω→ℝ) (c : ℝ) (X : Ω→ℝ) :
    avg w (fun ω=>c*X ω)=c*avg w X := by
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro ω _
  ring

def indicator (A : Finset G) (mark : Ω→G→Bool) (ω : Ω) : ℝ :=
  if ∀ a∈A,mark ω a=true then 1 else 0

omit [Fintype Ω] [DecidableEq G] in
theorem indicator_nonneg (A : Finset G) (mark : Ω→G→Bool) (ω : Ω) : 0 ≤ indicator A mark ω := by
  unfold indicator; split <;> norm_num

omit [Fintype Ω] [DecidableEq G] in
theorem indicator_le_one (A : Finset G) (mark : Ω→G→Bool) (ω : Ω) : indicator A mark ω≤1 := by
  unfold indicator; split <;> norm_num

omit [Fintype Ω] [DecidableEq T] in
theorem prod_indicator (I : Finset T) (Q : T→Finset G) (mark : Ω→G→Bool) (ω : Ω) :
    (∏ i∈I,indicator (Q i) mark ω)=indicator (I.biUnion Q) mark ω := by
  classical
  unfold indicator
  by_cases h : ∀ a∈I.biUnion Q,mark ω a=true
  · rw [if_pos h]
    apply prod_eq_one
    intro i hi
    exact if_pos (fun a ha=>h a (mem_biUnion.mpr ⟨i,hi,ha⟩))
  · rw [if_neg h]
    obtain ⟨a,ha,hna⟩ : ∃ a∈I.biUnion Q,mark ω a≠true := by
      by_contra hn
      apply h
      intro a ha
      by_contra hna
      exact hn ⟨a,ha,hna⟩
    obtain ⟨i,hi,ha'⟩:=mem_biUnion.mp ha
    apply prod_eq_zero hi
    exact if_neg (fun he=>hna (he a ha'))

omit [DecidableEq T] in
theorem joint_product (w : Ω→ℝ) (p : ℝ) (mark : Ω→G→Bool)
    (joint : ∀ A : Finset G,avg w (indicator A mark)=p^A.card)
    (I : Finset T) (Q : T→Finset G)
    (hd : ∀ i∈I,∀ j∈I,i≠j→Disjoint (Q i) (Q j)) :
    avg w (fun ω=>∏ i∈I,indicator (Q i) mark ω)=∏ i∈I,p^(Q i).card := by
  have hfun : (fun ω=>∏ i∈I,indicator (Q i) mark ω)=indicator (I.biUnion Q) mark := by
    funext ω; exact prod_indicator I Q mark ω
  rw [hfun,joint,card_biUnion]
  · exact (Finset.prod_pow_eq_pow_sum I (fun i=>(Q i).card) p).symm
  · exact fun i hi j hj hne=>hd i hi j hj hne

omit [DecidableEq T] in
/-- A one-variable generating product for the number of completely
reserved disjoint supports. This needs only joint all-marked moments,
not a separate law of independent block indicators. -/
theorem joint_half_product (w : Ω→ℝ) (p : ℝ) (mark : Ω→G→Bool)
    (joint : ∀ A : Finset G,avg w (indicator A mark)=p^A.card)
    (I : Finset T) (Q : T→Finset G)
    (hd : ∀ i∈I,∀ j∈I,i≠j→Disjoint (Q i) (Q j)) :
    avg w (fun ω=>∏ i∈I,(1-indicator (Q i) mark ω/2))=
      ∏ i∈I,(1-p^(Q i).card/2) := by
  classical
  have hExpand (f : T→ℝ) : (∏ i∈I,(1-f i/2))=
      ∑ J∈I.powerset, (-(1/2:ℝ))^J.card * ∏ i∈J,f i := by
    have hEq (i : T) : 1-f i/2=1+(-(1/2:ℝ))*f i := by ring
    simp_rw [hEq]
    rw [prod_one_add]
    apply sum_congr rfl
    intro J _
    rw [prod_mul_distrib,prod_const]
  calc
    _ = avg w (fun ω=>∑ J∈I.powerset, (-(1/2:ℝ))^J.card * ∏ i∈J,indicator (Q i) mark ω) := by
      congr 1
      funext ω
      exact hExpand _
    _ = ∑ J∈I.powerset,avg w (fun ω=> (-(1/2:ℝ))^J.card * ∏ i∈J,indicator (Q i) mark ω) := avg_sum _ _ _
    _ = ∑ J∈I.powerset, (-(1/2:ℝ))^J.card * ∏ i∈J,p^(Q i).card := by
      apply sum_congr rfl
      intro J hJ
      rw [avg_const_mul,joint_product w p mark joint J Q]
      exact fun i hi j hj hne=>hd i (mem_powerset.mp hJ hi) j (mem_powerset.mp hJ hj) hne
    _ = _ := (hExpand _).symm

#print axioms avg_const
#print axioms avg_mono
#print axioms avg_sum
#print axioms avg_const_mul
#print axioms prod_indicator
#print axioms joint_product
#print axioms joint_half_product
end ReserveMoment
