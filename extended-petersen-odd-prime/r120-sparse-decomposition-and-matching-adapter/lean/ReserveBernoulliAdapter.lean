/- SPDX-License-Identifier: MIT -/
import ReserveExistence
import HadwigerLean.Probability.FiniteBernoulli
import Mathlib.Analysis.SpecialFunctions.Exp

namespace ReserveBernoulliAdapter
open Finset ReserveMoment ReserveRepair ReserveExistence Filter Topology

noncomputable def bernoulliWeight {G : Type*} [Fintype G] (ω : G→Bool) : ℝ :=
  HadwigerLean.FiniteBernoulli.weight (fun _=>p0) ω

theorem bernoulli_weight_nonneg {G : Type*} [Fintype G] (ω : G→Bool) : 0≤bernoulliWeight ω := by
  apply HadwigerLean.FiniteBernoulli.weight_nonneg
  intro i
  unfold p0
  norm_num

theorem bernoulli_weight_sum {G : Type*} [Fintype G] [DecidableEq G] :
    ∑ ω : G→Bool,bernoulliWeight ω=1 :=
  HadwigerLean.FiniteBernoulli.sum_weight _

/-- Adapter from the independently built joint-moment argument to the
upstream finite Bernoulli all-true identity. -/
theorem bernoulli_joint {G : Type*} [Fintype G] [DecidableEq G] (A : Finset G) :
    avg bernoulliWeight (indicator A (fun ω : G→Bool=>ω))=p0^A.card := by
  classical
  have h : avg bernoulliWeight (indicator A (fun ω : G→Bool=>ω))=
    HadwigerLean.FiniteBernoulli.prob (fun _=>p0) {ω : G→Bool | ∀ i∈A,ω i=true} := by
    unfold avg bernoulliWeight HadwigerLean.FiniteBernoulli.prob
    apply sum_congr rfl
    intro ω _
    by_cases hh : ∀ i∈A,ω i=true
    · have hmem : ω∈{ω : G→Bool | ∀ i∈A,ω i=true} := hh
      rw [indicator,if_pos hh,if_pos hmem,mul_one]
    · have hmem : ω∉{ω : G→Bool | ∀ i∈A,ω i=true} := hh
      rw [indicator,if_neg hh,if_neg hmem,mul_zero]
  rw [h,HadwigerLean.FiniteBernoulli.prob_all_true,prod_const]

theorem reserve_exists_bernoulli {G T : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype T]
    (Q : T→Finset G) (hQ : ∀ t,(Q t).card≤8) (hn : 0<Fintype.card G)
    (hTag : (Fintype.card T:ℝ)*Real.exp (-c0*Fintype.card G)<3/4) :
    ∃ R : Finset G, (R.card:ℝ)≤(Fintype.card G:ℝ)/32 ∧
      ∀ t,c0*Fintype.card G≤((univ.filter (fun a=>shifted a (Q t)⊆R)).card:ℝ) := by
  classical
  exact reserve_exists_from_joint bernoulliWeight (fun ω : G→Bool=>ω)
    bernoulli_weight_nonneg bernoulli_weight_sum bernoulli_joint Q hQ hn hTag

/-- A fixed positive reserve density has an eventual exponential tail
small enough for at most n tags. -/
theorem reserve_threshold : ∃ N : ℕ, ∀ n≥N, (n:ℝ)*Real.exp (-c0*n)<3/4 := by
  have hc : 0<c0 := by unfold c0 p0;positivity
  have h1 : Tendsto (fun x : ℝ=>x*Real.exp (-x)) atTop (𝓝 0) := by
    simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun n : ℕ=>c0*(n:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ=>(c0*(n:ℝ))*Real.exp (-(c0*(n:ℝ)))) atTop (𝓝 0) := h1.comp h2
  have h4 : ∀ᶠ n : ℕ in atTop,(c0*(n:ℝ))*Real.exp (-(c0*(n:ℝ)))<c0*(3/4) :=
    h3.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨N,hN⟩:=eventually_atTop.mp h4
  refine ⟨N,?_⟩
  intro n hn
  have h:=hN n hn
  apply (lt_of_mul_lt_mul_left _ (le_of_lt hc))
  simpa only [mul_assoc,neg_mul] using h

theorem asymptotic_reserve_exists :
    ∃ N : ℕ,∀ (G T : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype T],
      N≤Fintype.card G → 0<Fintype.card G → Fintype.card T≤Fintype.card G →
      ∀ Q : T→Finset G,(∀ t,(Q t).card≤8) →
      ∃ R : Finset G, (R.card:ℝ)≤(Fintype.card G:ℝ)/32 ∧
        ∀ t,c0*Fintype.card G≤((univ.filter (fun a=>shifted a (Q t)⊆R)).card:ℝ) := by
  obtain ⟨N,hN⟩:=reserve_threshold
  refine ⟨N,?_⟩
  intro G T _ _ _ _ hn hn0 hT Q hQ
  apply reserve_exists_bernoulli Q hQ hn0
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (Real.exp_nonneg _)).trans_lt (hN _ hn)

#print axioms bernoulli_weight_nonneg
#print axioms bernoulli_weight_sum
#print axioms bernoulli_joint
#print axioms reserve_exists_bernoulli
#print axioms reserve_threshold
#print axioms asymptotic_reserve_exists
end ReserveBernoulliAdapter
