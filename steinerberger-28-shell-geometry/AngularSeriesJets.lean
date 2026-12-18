import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set Filter
open scoped Topology
namespace GenericAngularODE
noncomputable section

def angJet (a : ℕ → ℝ) (x : ℝ) : ℝ := ∑' n : ℕ, a n * x^n

def angNext (a : ℕ → ℝ) (n : ℕ) : ℝ := ((n:ℝ)+1)*a (n+1)

private theorem term_summable (a : ℕ → ℝ) (ha : Summable fun n => |a n|)
    {x : ℝ} (hx : |x| ≤ 1) : Summable fun n => a n*x^n :=
  .of_norm_bounded ha (fun n => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx))

theorem angJet_hasDerivAt (a : ℕ → ℝ) (ha : Summable fun n => |a n|)
    (ha₁ : Summable fun n => |angNext a n|) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (angJet a) (angJet (angNext a) x) x := by
  have he : ∀ n y, y ∈ Ioo (-1:ℝ) 1 →
      HasDerivAt (fun z => a n*z^n)
        ((n:ℝ)*a n*y^(n-1)) y := fun n y _ => by
    convert! (hasDerivAt_pow n y).const_mul (a n) using 1
    ring
  have hu : Summable (fun n : ℕ => |(n:ℝ)*a n|) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [angNext, Nat.cast_add, Nat.cast_one] using ha₁
  have hb : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (-1:ℝ) 1 → ‖(n:ℝ)*a n*y^(n-1)‖ ≤ |(n:ℝ)*a n| :=
    fun n y hy => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_lt.mpr hy).le)
  have h0 : (0:ℝ) ∈ Ioo (-1) 1 := by constructor <;> norm_num
  have hh := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
    (convex_Ioo _ _).isPreconnected he hb h0 (term_summable a ha (by norm_num)) hx
  have hs : Summable fun n : ℕ => ((n:ℝ)*a n)*x^(n-1) :=
    .of_norm_bounded hu (fun n => hb n x hx)
  rw [hs.tsum_eq_zero_add] at hh
  change HasDerivAt (fun z : ℝ => ∑' n : ℕ, a n*z^n)
    (∑' n : ℕ, ((n:ℝ)+1)*a (n+1)*x^n) x
  simpa only [Nat.cast_zero, zero_mul, zero_add, Nat.add_sub_cancel,
    Nat.cast_add, Nat.cast_one] using hh

private theorem shift_angJet (a : ℕ → ℝ) (ha : Summable fun n => |a n|)
    {x : ℝ} (hx : |x| ≤ 1) :
    x * angJet (fun n => a (n+1)) x = angJet a x - a 0 := by
  have h := (term_summable a ha hx).tsum_eq_zero_add
  simp only [pow_zero, mul_one, pow_succ] at h
  rw [show x * angJet (fun n => a (n+1)) x =
      ∑' n : ℕ, a (n+1)*(x^n*x) by
    unfold angJet
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    ring]
  unfold angJet
  linarith

theorem ang_jet_ode {c : ℝ} (hc : 0 < c) (a : ℕ → ℝ)
    (ha : Summable fun n => |a n|)
    (ha₁ : Summable fun n => |angNext a n|)
    (ha₂ : Summable fun n => |angNext (angNext a) n|)
    (h : ∀ n : ℕ, a (n+1) =
      a n * ((n:ℝ)-1/2)*((n:ℝ)-(c-1/2)) / (((n:ℝ)+1)*((n:ℝ)+c)))
    {x : ℝ} (hx : |x| ≤ 1) :
    x*(1-x)*angJet (angNext (angNext a)) x +
      (c+(c-1)*x)*angJet (angNext a) x - ((2*c-1)/4)*angJet a x = 0 := by
  let b := fun n : ℕ => (n:ℝ)*a n
  let e := fun n : ℕ => (n:ℝ)*angNext a n
  let f := fun n : ℕ => (n:ℝ)*((n:ℝ)-1)*a n
  have hb : Summable fun n => |b n| := by
    apply (summable_nat_add_iff 1).mp
    simpa only [b, angNext, Nat.cast_add, Nat.cast_one] using ha₁
  have he : Summable fun n => |e n| := by
    apply (summable_nat_add_iff 1).mp
    simpa only [e, angNext, Nat.cast_add, Nat.cast_one] using ha₂
  have hf : Summable fun n => |f n| := by
    apply (summable_nat_add_iff 1).mp
    have hs : (fun n => |f (n+1)|) = (fun n => |e n|) := by
      funext n
      congr 1
      simp only [f, e, angNext, Nat.cast_add, Nat.cast_one]
      ring
    rw [hs]
    exact he
  have h1 : x * angJet (angNext a) x = angJet b x := by
    unfold angNext
    simpa only [b, angNext, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, sub_zero]
      using shift_angJet b hb hx
  have h2 : x * angJet (angNext (angNext a)) x = angJet e x := by
    have hh : (fun n => e (n+1)) = angNext (angNext a) := by
      funext n
      simp only [e, angNext, Nat.cast_add, Nat.cast_one]
    have hshift := shift_angJet e he hx
    rw [hh] at hshift
    simpa only [e, Nat.cast_zero, zero_mul, sub_zero] using hshift
  have h3 : x * angJet e x = angJet f x := by
    have hh : (fun n => f (n+1)) = e := by
      funext n
      simp only [f, e, angNext, Nat.cast_add, Nat.cast_one]
      ring
    have hshift := shift_angJet f hf hx
    rw [hh] at hshift
    simpa [f] using hshift
  have hk : angJet e x - angJet f x + c*angJet (angNext a) x +
      (c-1)*angJet b x - ((2*c-1)/4)*angJet a x = 0 := by
    unfold angJet
    simp only [← tsum_mul_left]
    rw [← (term_summable e he hx).tsum_sub (term_summable f hf hx)]
    rw [← ((term_summable e he hx).sub (term_summable f hf hx)).tsum_add
        ((term_summable (angNext a) ha₁ hx).mul_left c)]
    rw [← (((term_summable e he hx).sub (term_summable f hf hx)).add
        ((term_summable (angNext a) ha₁ hx).mul_left c)).tsum_add
        ((term_summable b hb hx).mul_left (c-1))]
    rw [← ((((term_summable e he hx).sub (term_summable f hf hx)).add
        ((term_summable (angNext a) ha₁ hx).mul_left c)).add
        ((term_summable b hb hx).mul_left (c-1))).tsum_sub
        ((term_summable a ha hx).mul_left ((2*c-1)/4))]
    have hhzero : (∑' (_ : ℕ), (0:ℝ)) = 0 := tsum_zero
    rw [← hhzero]
    apply tsum_congr
    intro n
    have hn : 0 < ((n:ℝ)+1)*((n:ℝ)+c) := by positivity
    have hh := (eq_div_iff hn.ne').mp (h n)
    dsimp [b, e, f, angNext]
    linear_combination x^n*hh
  calc
    _ = (x*angJet (angNext (angNext a)) x - x*(x*angJet (angNext (angNext a)) x)) +
          c*angJet (angNext a) x +(c-1)*(x*angJet (angNext a) x) -
            ((2*c-1)/4)*angJet a x := by ring
    _ = 0 := by rw [h1,h2,h3]; exact hk

#print axioms angJet_hasDerivAt
#print axioms ang_jet_ode
end
end GenericAngularODE
