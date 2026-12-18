import PNTConsequences
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Filter Topology Asymptotics Finset
open scoped Chebyshev
namespace CaterpillarTwins.Refined

theorem prime_interval (c : ℝ) (hc : 1 < c) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ c*x := by
  have h : Tendsto (fun x : ℝ => θ x / x) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (v := (id : ℝ → ℝ))
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact hx.ne')).mp chebyshev_asymptotic
  have cp : 0 < c := by linarith
  have h' : Tendsto (fun x : ℝ => c * (θ (c*x)/(c*x))) atTop (𝓝 (c*1)) :=
    (h.comp (tendsto_id.const_mul_atTop cp)).const_mul c
  have hlt : ∀ᶠ x : ℝ in atTop, θ x / x < c * (θ (c*x)/(c*x)) := by
    obtain ⟨a,ha,hb⟩ := exists_between (show (1 : ℝ) < c*1 by linarith)
    filter_upwards [h.eventually (gt_mem_nhds ha), h'.eventually (lt_mem_nhds hb)] with x h1 h2
    exact lt_trans h1 h2
  filter_upwards [hlt,eventually_gt_atTop (0 : ℝ)] with x hx hx0
  rw [← mul_div_assoc, mul_div_mul_left _ _ cp.ne',div_lt_div_iff_of_pos_right hx0] at hx
  have hle : x ≤ c*x := by nlinarith
  by_contra! hno
  have he : (Ioc 0 ⌊c*x⌋₊).filter Nat.Prime = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [mem_filter,mem_Ioc,Nat.le_floor_iff hx0.le,Nat.le_floor_iff (hx0.le.trans hle)]
    constructor
    · rintro ⟨⟨hp,hp'⟩,hp0⟩
      exact ⟨⟨hp,le_of_not_gt (fun hgt => (hno p hp0 hgt).not_ge hp')⟩,hp0⟩
    · rintro ⟨⟨hp,hp'⟩,hp0⟩
      exact ⟨⟨hp,hp'.trans hle⟩,hp0⟩
  unfold Chebyshev.theta at hx
  rw [he] at hx
  exact lt_irrefl _ hx

noncomputable def root (n : ℕ) := (n : ℝ) ^ ((1:ℝ)/3)
lemma cube_root (n : ℕ) : root n ^ 3 = (n : ℝ) := by
  rw [root,← Real.rpow_mul_natCast (by positivity)]
  norm_num
lemma positive_root (n : ℕ) (hn : 0 < n) : 0 < root n := by unfold root; positivity
lemma root_top : Tendsto root atTop atTop :=
  (tendsto_rpow_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp tendsto_natCast_atTop_atTop

theorem prime_for_ruler (t : ℕ) (ht : 1 ≤ t) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ t ≤ p ∧ p*(p-1) ≤ n ∧ n ≤ p^3 ∧
      t^3*p^3 ≤ (t+1)^3*n := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0:ℝ) < t := by linarith
  let c := ((t:ℝ)+1)/t
  have hc : 1 < c := by unfold c; rw [lt_div_iff₀ ht0]; linarith
  have hc2 : c ≤ 2 := by unfold c; rw [div_le_iff₀ ht0]; linarith
  filter_upwards [root_top.eventually (prime_interval c hc),root_top.eventually (eventually_ge_atTop 4),
    root_top.eventually (eventually_ge_atTop (t:ℝ))] with n hh h4 htn
  obtain ⟨p,hp,hl,hu⟩ := hh
  have hr : 0 < root n := by linarith
  have hn : (p : ℝ)^2 ≤ n := by
    rw [← cube_root n]
    have ht2 : (p : ℝ) ≤ 2*root n := hu.trans (by gcongr)
    calc
      _ ≤ (2*root n)^2 := by gcongr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (root n))]
  have hh1 : (n : ℝ) ≤ (p : ℝ)^3 := by rw [← cube_root n]; gcongr
  have hh2 : (t : ℝ)^3*(p : ℝ)^3 ≤ ((t:ℝ)+1)^3*n := by
    rw [← cube_root n,← mul_pow,← mul_pow]
    apply pow_le_pow_left₀ (by positivity) _ 3
    unfold c at hu
    rw [div_mul_eq_mul_div,le_div_iff₀ ht0] at hu
    linarith
  refine ⟨p,hp,?_,?_,?_,?_⟩
  · exact_mod_cast (htn.trans hl.le)
  · exact (Nat.mul_le_mul_left _ (Nat.sub_le p 1)).trans (by rw [← sq]; exact_mod_cast hn)
  · exact_mod_cast hh1
  · exact_mod_cast hh2
end CaterpillarTwins.Refined
#print axioms chebyshev_asymptotic
