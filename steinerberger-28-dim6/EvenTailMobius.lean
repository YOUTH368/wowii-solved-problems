import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
open scoped BigOperators
namespace Stein28Even

/-- Positive coefficients certify positivity on the closed interval after a
homogeneous Möbius substitution. The identity is a separate algebraic premise. -/
theorem positive_of_mobius (P : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (N : ℕ) (c : ℕ → ℝ) (hc : ∀ i ≤ N, 0 < c i)
    (hpoly : ∀ x : ℝ, a ≤ x → x ≤ b →
      P x * (b-a)^N =
        ∑ i ∈ Finset.range (N+1), c i * (x-a)^i * (b-x)^(N-i)) :
    ∀ x : ℝ, a ≤ x → x ≤ b → 0 < P x := by
  intro x hax hxb
  have hnon (i : ℕ) (hi : i ∈ Finset.range (N+1)) :
      0 ≤ c i * (x-a)^i * (b-x)^(N-i) := by
    exact mul_nonneg (mul_nonneg (hc i (by
      have := Finset.mem_range.mp hi
      omega)).le (pow_nonneg (sub_nonneg.mpr hax) _)) (pow_nonneg (sub_nonneg.mpr hxb) _)
  have hsum : 0 < ∑ i ∈ Finset.range (N+1), c i * (x-a)^i * (b-x)^(N-i) := by
    by_cases hb : x = b
    · subst x
      apply Finset.sum_pos' hnon
      refine ⟨N, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_self, pow_zero, mul_one]
      exact mul_pos (hc N le_rfl) (pow_pos (sub_pos.mpr hab) _)
    · apply Finset.sum_pos' hnon
      refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [pow_zero, mul_one, Nat.sub_zero]
      exact mul_pos (hc 0 (Nat.zero_le _)) (pow_pos (sub_pos.mpr (lt_of_le_of_ne hxb hb)) _)
  rw [← hpoly x hax hxb] at hsum
  exact pos_of_mul_pos_left hsum (pow_nonneg (sub_nonneg.mpr hab.le) _)

/-- Relative coefficient tail bound used beyond the truncation. -/
theorem angular_ratio_upper (d j : ℝ) (hd : 1 ≤ d) (hj : 1 ≤ j)
    (hjd : d-1 ≤ 2*j) :
    |(2*j-1)*(2*j-d+1)/(2*(d+2*j)*(j+1))| ≤ (j/(j+1))^2 := by
  have hden : 0 < 2*(d+2*j)*(j+1) := by positivity
  have hj1 : 0 < j+1 := by linarith
  have hn : 0 ≤ (2*j-1)*(2*j-d+1) :=
    mul_nonneg (by linarith) (by linarith)
  rw [abs_div, abs_of_nonneg hn, abs_of_pos hden, div_pow]
  apply (div_le_div_iff₀ hden (sq_pos_of_pos hj1)).2
  have hh : 0 ≤ (d-1)*(4*j^2+j-1) :=
    mul_nonneg (sub_nonneg.mpr hd) (by nlinarith [sq_nonneg j])
  nlinarith [mul_nonneg hh hj1.le, mul_nonneg (show 0 ≤ 2*j by linarith) hj1.le]

/-- Induction from the paper's recurrence-majorant inequality. The index is
the offset from the first omitted coefficient, not its absolute index. -/
theorem angular_tail_term_bound (v : ℕ → ℝ) (N : ℕ) (hN : 0 < N)
    (hrec : ∀ j, |v (j+1)| ≤ |v j| * (((N+j:ℕ):ℝ)/((N+j+1:ℕ):ℝ))^2) :
    ∀ j, |v j| ≤ |v 0| * (N:ℝ)^2 / ((N+j:ℕ):ℝ)^2 := by
  intro j
  induction j with
  | zero =>
    have h : (N:ℝ) ≠ 0 := by positivity
    simp only [Nat.add_zero]
    field_simp
    exact le_rfl
  | succ j ih =>
    have h1 : (((N+j:ℕ):ℝ)) ≠ 0 := by positivity
    have h2 : (((N+j+1:ℕ):ℝ)) ≠ 0 := by positivity
    calc
      _ ≤ |v j| * (((N+j:ℕ):ℝ)/((N+j+1:ℕ):ℝ))^2 := hrec j
      _ ≤ (|v 0| * (N:ℝ)^2 / ((N+j:ℕ):ℝ)^2) *
          (((N+j:ℕ):ℝ)/((N+j+1:ℕ):ℝ))^2 := mul_le_mul_of_nonneg_right ih (sq_nonneg _)
      _ = _ := by
        simp only [Nat.add_assoc]
        field_simp

/-- Integral-test bound using only a telescoping finite majorant. -/
theorem inverse_square_tail (N : ℕ) (hN : 2 ≤ N) :
    Summable (fun j : ℕ => 1 / ((N:ℝ)+j)^2) ∧
      (∑' j : ℕ, 1 / ((N:ℝ)+j)^2) ≤ 1 / ((N:ℝ)-1) := by
  have hNR : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hnon (j : ℕ) : 0 ≤ 1 / ((N:ℝ)+j)^2 := by positivity
  have hstep (j : ℕ) :
      1 / ((N:ℝ)+j)^2 ≤ 1 / ((N:ℝ)+j-1) - 1 / ((N:ℝ)+j) := by
    have hx : 0 < (N:ℝ)+j := by positivity
    have hy : 0 < (N:ℝ)+j-1 := by linarith [Nat.cast_nonneg (α:=ℝ) j]
    have he : 1 / ((N:ℝ)+j-1) - 1 / ((N:ℝ)+j) =
        1 / (((N:ℝ)+j-1)*((N:ℝ)+j)) := by field_simp; ring
    rw [he]
    exact one_div_le_one_div_of_le (mul_pos hy hx) (by nlinarith)
  have hfin (m : ℕ) : (∑ j ∈ Finset.range m, 1 / ((N:ℝ)+j)^2) ≤
      1 / ((N:ℝ)-1) - 1 / ((N:ℝ)+m-1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      refine (add_le_add ih (hstep m)).trans_eq ?_
      push_cast
      ring_nf
  have hsum (m : ℕ) : (∑ j ∈ Finset.range m, 1 / ((N:ℝ)+j)^2) ≤ 1 / ((N:ℝ)-1) :=
    (hfin m).trans (sub_le_self _ (by
      have : 0 ≤ (N:ℝ)+m-1 := by linarith [Nat.cast_nonneg (α:=ℝ) m]
      positivity))
  exact ⟨summable_of_sum_range_le hnon hsum, Real.tsum_le_of_sum_range_le hnon hsum⟩

/-- The three pieces of an even-dimensional sign certificate suffice for
uniqueness once a geometric proof localizes every minimizer to a zero of F. -/
theorem eq_of_window_sign_certificate {F : ℝ → ℝ} {a b hi x y : ℝ}
    (hneg : ∀ t ∈ Set.Icc 0 a, F t < 0)
    (hpos : ∀ t ∈ Set.Icc b hi, 0 < F t)
    (hmono : StrictMonoOn F (Set.Icc a b))
    (hx : x ∈ Set.Icc 0 hi) (hy : y ∈ Set.Icc 0 hi)
    (hFx : F x = 0) (hFy : F y = 0) : x = y := by
  have locate (t : ℝ) (ht : t ∈ Set.Icc 0 hi) (hFt : F t = 0) :
      t ∈ Set.Icc a b := by
    constructor
    · by_contra H
      have h := hneg t ⟨ht.1, (lt_of_not_ge H).le⟩
      linarith
    · by_contra H
      have h := hpos t ⟨(lt_of_not_ge H).le, ht.2⟩
      linarith
  exact hmono.injOn (locate x hx hFx) (locate y hy hFy) (hFx.trans hFy.symm)

def angularCoef (d : ℕ) : ℕ → ℚ
  | 0 => 1
  | j+1 => angularCoef d j * ((2*(j:ℚ)-1)*(2*(j:ℚ)-(d:ℚ)+1) /
      (2*((d:ℚ)+2*(j:ℚ))*((j:ℚ)+1)))

theorem six_angular_tail_certificate :
    |angularCoef 6 21| * (441/20 : ℚ) < 1/100000000 ∧
    (∑ j ∈ Finset.range 21, |angularCoef 6 j|) + (1/100000000 : ℚ) < 2 := by
  decide +kernel

#print axioms six_angular_tail_certificate

theorem angular_tail_tsum_bound (v : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N)
    (hrec : ∀ j, |v (j+1)| ≤ |v j| * (((N+j:ℕ):ℝ)/((N+j+1:ℕ):ℝ))^2) :
    Summable (fun j => |v j|) ∧
      (∑' j, |v j|) ≤ |v 0| * (N:ℝ)^2 / ((N:ℝ)-1) := by
  let C := |v 0| * (N:ℝ)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨hs,hb⟩ := inverse_square_tail N hN
  have hmaj (j : ℕ) : |v j| ≤ C * (1/((N:ℝ)+j)^2) := by
    have h := angular_tail_term_bound v N (by omega) hrec j
    push_cast at h
    simpa [C, div_eq_mul_inv] using h
  have hSc := hs.mul_left C
  have hSv : Summable (fun j => |v j|) :=
    Summable.of_nonneg_of_le (fun j => abs_nonneg (v j)) hmaj hSc
  refine ⟨hSv, (hSv.tsum_le_tsum hmaj hSc).trans ?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hb hC).trans_eq (by simp [C, div_eq_mul_inv])

/-- The d=6 coefficient tail is certified for the numerical recurrence,
independently of whether that recurrence represents a geometric integral. -/
theorem six_angular_tail_absolute :
    Summable (fun j : ℕ => |(angularCoef 6 (21+j) : ℝ)|) ∧
      (∑' j : ℕ, |(angularCoef 6 (21+j) : ℝ)|) < 1/100000000 := by
  let v (j : ℕ) := (angularCoef 6 (21+j) : ℝ)
  have hr (j : ℕ) : |v (j+1)| ≤
      |v j| * (((21+j:ℕ):ℝ)/((21+j+1:ℕ):ℝ))^2 := by
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
    have h := angular_ratio_upper (6:ℝ) (((21+j:ℕ):ℝ)) (by norm_num)
      (by push_cast; linarith) (by push_cast; linarith)
    have he : v (j+1) = v j *
      ((2*(((21+j:ℕ):ℝ))-1)*(2*(((21+j:ℕ):ℝ))-6+1) /
        (2*(6+2*(((21+j:ℕ):ℝ)))*((((21+j:ℕ):ℝ))+1))) := by
      dsimp [v]
      rw [show 21+(j+1) = (21+j)+1 by omega, angularCoef]
      push_cast
      norm_num
    rw [he, abs_mul]
    have hh := mul_le_mul_of_nonneg_left h (abs_nonneg (v j))
    simpa only [Nat.cast_add, Nat.cast_one] using hh
  obtain ⟨hS,hT⟩ := angular_tail_tsum_bound v 21 (by decide) hr
  have hrat : |v 0| * (441/20 : ℝ) < 1/100000000 := by
    have hh := (Rat.cast_lt (K:=ℝ)).2 six_angular_tail_certificate.1
    push_cast at hh
    simpa [v] using hh
  refine ⟨hS, hT.trans_lt ?_⟩
  norm_num at hT ⊢
  nlinarith

#print axioms six_angular_tail_absolute
#print axioms angular_tail_tsum_bound
#print axioms inverse_square_tail
#print axioms eq_of_window_sign_certificate

#print axioms positive_of_mobius
#print axioms angular_ratio_upper
#print axioms angular_tail_term_bound
end Stein28Even

