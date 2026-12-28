/- SPDX-License-Identifier: MIT -/
import ReserveMoment
import Mathlib.Analysis.SpecialFunctions.Exp

namespace ReserveTail
open Finset ReserveMoment

variable {Ω G T : Type*} [Fintype Ω] [DecidableEq G] [DecidableEq T]

noncomputable def prob (w : Ω→ℝ) (E : Ω→Prop) : ℝ := by
  classical
  exact
  avg w (fun ω=>if E ω then (1:ℝ) else 0)

def successCount (I : Finset T) (Q : T→Finset G) (mark : Ω→G→Bool) (ω : Ω) : ℕ :=
  (I.filter (fun i=>∀ a∈Q i,mark ω a=true)).card

omit [Fintype Ω] [DecidableEq G] in
theorem half_product_count (I : Finset T) (Q : T→Finset G) (mark : Ω→G→Bool) (ω : Ω) :
    (∏ i∈I,(1-indicator (Q i) mark ω/2))=(1/2:ℝ)^successCount I Q mark ω := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [successCount]
  | @insert a I ha ih =>
    rw [prod_insert ha,ih]
    by_cases h : ∀ z∈Q a,mark ω z=true
    · have ha' : a∉I.filter (fun i=>∀ z∈Q i,mark ω z=true) := fun hh=>ha (mem_filter.mp hh).1
      have hcount : successCount (insert a I) Q mark ω=successCount I Q mark ω+1 := by
        unfold successCount
        rw [filter_insert,if_pos h,card_insert_of_notMem ha']
      rw [hcount,pow_succ]
      rw [indicator,if_pos h]
      ring
    · have hcount : successCount (insert a I) Q mark ω=successCount I Q mark ω := by
        unfold successCount
        rw [filter_insert,if_neg h]
      rw [hcount,indicator,if_neg h]
      ring

theorem exp_neg_one_le_half : Real.exp (-1)≤(1/2:ℝ) := by
  rw [Real.exp_neg]
  have h : (2:ℝ)≤Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  simpa only [one_div] using div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)<2) h

omit [Fintype Ω] [DecidableEq G] in
theorem half_product_lower (I : Finset T) (Q : T→Finset G) (mark : Ω→G→Bool) (ω : Ω) :
    Real.exp (-(successCount I Q mark ω:ℝ))≤∏ i∈I,(1-indicator (Q i) mark ω/2) := by
  rw [half_product_count,show -(successCount I Q mark ω:ℝ)=(successCount I Q mark ω:ℝ)*(-1) by ring,
    Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_nonneg _) exp_neg_one_le_half _

omit [DecidableEq T] in
theorem avg_half_upper (w : Ω→ℝ) (p q : ℝ) (mark : Ω→G→Bool)
    (joint : ∀ A : Finset G,avg w (indicator A mark)=p^A.card)
    (I : Finset T) (Q : T→Finset G)
    (hd : ∀ i∈I,∀ j∈I,i≠j→Disjoint (Q i) (Q j))
    (hp0 : 0≤p) (hp1 : p≤1) (hq : ∀ i∈I,q≤p^(Q i).card) :
    avg w (fun ω=>∏ i∈I,(1-indicator (Q i) mark ω/2))≤Real.exp (-q*I.card/2) := by
  rw [joint_half_product w p mark joint I Q hd]
  have hF (i : T) (hi : i∈I) : 0≤1-p^(Q i).card/2 := by
    have h := pow_le_one₀ hp0 hp1 (n:=(Q i).card)
    linarith
  calc
    _ ≤ ∏ i∈I,Real.exp (-p^(Q i).card/2) := by
      apply prod_le_prod hF
      intro i _
      have h:=Real.add_one_le_exp (-p^(Q i).card/2)
      linarith
    _ = Real.exp (∑ i∈I,-p^(Q i).card/2) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ ∑ _i∈I,-q/2 := by
          apply sum_le_sum
          intro i hi
          linarith [hq i hi]
        _ = -q*I.card/2 := by simp;ring

/-- A lower-tail bound for the number of fully marked disjoint supports.
It follows from a single exact joint-product identity and a pointwise
exponential comparison. -/
theorem success_lower_tail (w : Ω→ℝ) (p q t : ℝ) (mark : Ω→G→Bool)
    (hw : ∀ ω,0≤w ω)
    (joint : ∀ A : Finset G,avg w (indicator A mark)=p^A.card)
    (I : Finset T) (Q : T→Finset G)
    (hd : ∀ i∈I,∀ j∈I,i≠j→Disjoint (Q i) (Q j))
    (hp0 : 0≤p) (hp1 : p≤1) (hq : ∀ i∈I,q≤p^(Q i).card) :
    prob w (fun ω=>(successCount I Q mark ω:ℝ)<t)≤Real.exp (t-q*I.card/2) := by
  classical
  have hpoint : ∀ ω,Real.exp (-t)*(if (successCount I Q mark ω:ℝ)<t then 1 else 0)≤
      ∏ i∈I,(1-indicator (Q i) mark ω/2) := by
    intro ω
    by_cases h : (successCount I Q mark ω:ℝ)<t
    · rw [if_pos h,mul_one]
      exact (Real.exp_le_exp.mpr (by linarith)).trans (half_product_lower I Q mark ω)
    · rw [if_neg h,mul_zero,half_product_count]
      positivity
  have h1 : Real.exp (-t)*prob w (fun ω=>(successCount I Q mark ω:ℝ)<t)≤Real.exp (-q*I.card/2) := by
    unfold prob
    rw [←avg_const_mul]
    exact (avg_mono w _ _ hw hpoint).trans (avg_half_upper w p q mark joint I Q hd hp0 hp1 hq)
  have h2 : prob w (fun ω=>(successCount I Q mark ω:ℝ)<t)≤Real.exp (-q*I.card/2)/Real.exp (-t) :=
    (le_div_iff₀ (Real.exp_pos (-t))).mpr (by rw [mul_comm];exact h1)
  rw [←Real.exp_sub] at h2
  have he : (-q*I.card/2)-(-t)=t-q*I.card/2 := by ring
  rwa [he] at h2

#print axioms half_product_count
#print axioms exp_neg_one_le_half
#print axioms half_product_lower
#print axioms avg_half_upper
#print axioms success_lower_tail
end ReserveTail
