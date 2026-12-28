/- SPDX-License-Identifier: MIT -/
import Mathlib.Tactic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Factorial.Basic

namespace FactorialBudget

theorem square_le_two_pow (r : ℕ) (hr : 4≤r) : r^2≤2^r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ 2]
    calc
      _ ≤ 2*r^2 := by nlinarith
      _ ≤ 2*2^r := Nat.mul_le_mul_left _ ih
      _ = _ := Nat.mul_comm _ _

/-- A wholly elementary explicit threshold at which factorial beats a
fixed exponential. The threshold is deliberately generous, not sharp. -/
theorem exponential_lt_factorial (B r : ℕ) (hB : 0<B)
    (hr : 2*B+B^(2*B)≤r) : B^r<r.factorial := by
  let M := 2*B
  let n := r-M
  have hM : M≤r:=by dsimp [M];omega
  have hn : M+n=r:=by dsimp [n];omega
  have hN : B^M≤n := by dsimp [M,n] at *;omega
  have hp : B^M<2^n := hN.trans_lt Nat.lt_two_pow_self
  have hb : 0<B^n:=pow_pos hB _
  have hf : M.factorial*(M+1)^n≤r.factorial:=by rw [← hn];exact Nat.factorial_mul_pow_le_factorial
  calc
    B^r = B^M*B^n := by rw [← hn,pow_add]
    _ < 2^n*B^n := Nat.mul_lt_mul_of_pos_right hp hb
    _ = M^n := by rw [← mul_pow]
    _ ≤ (M+1)^n := Nat.pow_le_pow_left (by omega) _
    _ ≤ M.factorial*(M+1)^n := by
      have hm : 1≤M.factorial:=Nat.factorial_pos M
      simpa using Nat.mul_le_mul_right ((M+1)^n) hm
    _ ≤ r.factorial := hf

def threshold (C : ℕ) : ℕ := max 4 (4*C+(2*C)^(4*C))

theorem budget (C r N : ℕ) (hC : 0<C) (hr : threshold C≤r) (hN : N≤r^2) :
    N*C^r<r.factorial := by
  have hr4 : 4≤r := (le_max_left _ _).trans hr
  have hb : 2*(2*C)+(2*C)^(2*(2*C))≤r := by
    have hh:4*C+(2*C)^(4*C)≤r:=(le_max_right _ _).trans hr
    simpa [show 2*(2*C)=4*C by omega] using hh
  calc
    _ ≤ r^2*C^r := Nat.mul_le_mul_right _ hN
    _ ≤ 2^r*C^r := Nat.mul_le_mul_right _ (square_le_two_pow r hr4)
    _ = (2*C)^r := by rw [mul_pow]
    _ < _ := exponential_lt_factorial (2*C) r (by omega) hb

/-- Taking floor-sqrt plus one provides an explicit ceiling-style witness:
r²>N and the same factorial budget holds for sufficiently large N. -/
theorem sqrt_budget (C N : ℕ) (hC : 0<C) (hN : (threshold C)^2≤N) :
    let r := N.sqrt+1
    N<r^2 ∧ N*C^r<r.factorial := by
  have hr : threshold C≤N.sqrt := Nat.le_sqrt'.mpr hN
  have hsq : N<(N.sqrt+1)^2:=Nat.lt_succ_sqrt' N
  exact ⟨hsq,budget C (N.sqrt+1) N hC (by omega) hsq.le⟩

#print axioms square_le_two_pow
#print axioms exponential_lt_factorial
#print axioms budget
#print axioms sqrt_budget
end FactorialBudget
