/- SPDX-License-Identifier: MIT -/
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

namespace CompositeQuarterCount
open Finset ArithmeticFunction
open scoped Moebius

/-- Exact number of coprime residues in an initial positive interval. -/
def copCount (n X : ℕ) : ℕ := ((Icc 1 X).filter (fun a => n.Coprime a)).card

theorem mobius_indicator (n a : ℕ) (hn : 0 < n) :
    (∑ d∈n.divisors, (if d∣a then μ d else 0)) = if n.Coprime a then 1 else 0 := by
  classical
  rw [←Finset.sum_filter]
  have hset : n.divisors.filter (fun d => d∣a) = (n.gcd a).divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    have hg : n.gcd a≠0 := by exact Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ hn)
    have hn0 : n≠0 := by omega
    tauto
  rw [hset,←coe_mul_zeta_apply,moebius_mul_coe_zeta]
  simp [Nat.Coprime,ArithmeticFunction.one_apply]

theorem count_multiples (X d : ℕ) (hd : 0 < d) :
    ((Icc 1 X).filter (fun a => d∣a)).card=X/d := by
  classical
  have he : (Icc 1 X).filter (fun a => d∣a) = (Icc 1 (X/d)).image (fun i => d*i) := by
    ext a
    simp only [mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨ha,haX⟩,⟨i,rfl⟩⟩
      refine ⟨i,⟨?_,?_⟩,rfl⟩
      · by_contra! h; have hi : i=0 := by omega
        rw [hi,mul_zero] at ha
        omega
      · exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using haX)
    · rintro ⟨i,⟨hi,hiX⟩,rfl⟩
      refine ⟨⟨Nat.mul_pos hd (by omega),?_⟩,dvd_mul_right d i⟩
      have hh := (Nat.le_div_iff_mul_le hd).mp hiX
      simpa [mul_comm] using hh
  rw [he,card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_left hd h)]
  simp [Nat.card_Icc]

theorem copCount_mobius (n X : ℕ) (hn : 0 < n) :
    (copCount n X : ℤ) = ∑ d∈n.divisors, μ d * (X/d:ℕ) := by
  classical
  calc
    (copCount n X : ℤ) = ∑ a∈Icc 1 X, (if n.Coprime a then 1 else 0) := by
      rw [←Finset.sum_filter]
      simp [copCount]
    _ = ∑ a∈Icc 1 X, ∑ d∈n.divisors, (if d∣a then μ d else 0) := by
      apply sum_congr rfl; intro a ha
      exact (mobius_indicator n a hn).symm
    _ = ∑ d∈n.divisors, ∑ a∈Icc 1 X, (if d∣a then μ d else 0) := sum_comm
    _ = ∑ d∈n.divisors, μ d * (X/d:ℕ) := by
      apply sum_congr rfl
      intro d hd
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,count_multiples X d (Nat.pos_of_mem_divisors hd),mul_comm]

theorem copCount_totient (n : ℕ) (hn : 1 < n) : copCount n n=n.totient := by
  rw [Nat.totient_eq_card_coprime]
  have he : (Icc 1 n).filter (fun a => n.Coprime a) = (range n).filter (fun a => n.Coprime a) := by
    ext a
    simp only [mem_filter,mem_Icc,mem_range]
    constructor
    · rintro ⟨⟨ha,ha'⟩,hc⟩
      have hne : a≠n := by
        intro h; subst a
        have h1 : n=1 := by simpa using hc
        omega
      exact ⟨by omega,hc⟩
    · rintro ⟨ha,hc⟩
      have hne : a≠0 := by
        intro h; subst a
        have h1 : n=1 := by simpa using hc
        omega
      exact ⟨⟨by omega,by omega⟩,hc⟩
  exact congrArg card he

/-- A finite Möbius-character correction, computable from divisors. -/
def correction (n : ℕ) : ℤ := ∑ d∈n.divisors, μ d * ZMod.χ₄ (d:ZMod 4)

theorem quarter_arithmetic (n d : ℕ) (hn : n%4=1) (hd : d∣n)
    (_hd0 : 0 < d) :
    4*((n/4/d:ℕ):ℤ)=(n/d:ℕ)-2+ZMod.χ₄ (d:ZMod 4) := by
  have hmul : n=d*(n/d) := (Nat.mul_div_cancel' hd).symm
  have hmod : d%4 * ((n/d)%4)%4=1 := by
    have he := congrArg (fun x : ℕ => x%4) hmul
    rw [Nat.mul_mod,hn] at he
    exact he.symm
  have h1 : d%4=1 ∧ (n/d)%4=1 ∨ d%4=3 ∧ (n/d)%4=3 := by
    have hd' : d%4 < 4 := Nat.mod_lt _ (by decide)
    have hx' : (n/d)%4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases hdv : d%4 <;> interval_cases hxv : (n/d)%4 <;> omega
  have hdiv : n/4/d=n/d/4 := by rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]; congr 1; omega
  rw [hdiv]
  rcases h1 with ⟨hd1,hm1⟩|⟨hd3,hm3⟩
  · rw [ZMod.χ₄_nat_one_mod_four hd1]
    omega
  · rw [ZMod.χ₄_nat_three_mod_four hd3]
    omega

theorem quarter_formula (n : ℕ) (hn : 1 < n) (hm : n%4=1) :
    4*(copCount n (n/4):ℤ)=(n.totient:ℤ)+correction n := by
  have hμ : ∑ d∈n.divisors, μ d=0 := by
    rw [←coe_mul_zeta_apply,moebius_mul_coe_zeta]
    simp [show n≠1 by omega]
  have hφ := copCount_mobius n n (by omega)
  rw [copCount_totient n hn] at hφ
  rw [copCount_mobius n (n/4) (by omega),Finset.mul_sum]
  calc
    _ = ∑ d∈n.divisors, μ d*((n/d:ℕ)-2+ZMod.χ₄ (d:ZMod 4)) := by
      apply sum_congr rfl
      intro d hd
      rw [show (4:ℤ)*(μ d*(n/4/d:ℕ))=μ d*(4*(n/4/d:ℕ)) by ring,
        quarter_arithmetic n d hm (Nat.dvd_of_mem_divisors hd) (Nat.pos_of_mem_divisors hd)]
    _ = (∑ d∈n.divisors, μ d*(n/d:ℕ))-2*(∑ d∈n.divisors, μ d)+correction n := by
      simp only [correction,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
      congr 1
      congr 1
      apply sum_congr rfl
      intro d hd
      ring
    _ = _ := by rw [←hφ,hμ]; ring

#print axioms mobius_indicator
#print axioms count_multiples
#print axioms copCount_mobius
#print axioms copCount_totient
#print axioms quarter_arithmetic
#print axioms quarter_formula
end CompositeQuarterCount
