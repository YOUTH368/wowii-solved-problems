import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

open Set Filter
open scoped Topology

namespace GenericAngularODE

noncomputable section

def wronskianWeight (c x : ℝ) : ℝ := (x / (1 - x^2)) ^ c

theorem hasDerivAt_wronskianWeight {c x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (wronskianWeight c)
      (c * (1+x^2) / (x*(1-x^2)) * wronskianWeight c x) x := by
  have hd : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < 1+x by linarith [hx.1])]
  have hn : (x / (1-x^2)) ≠ 0 := (div_pos hx.1 hd).ne'
  have h := ((hasDerivAt_id x).div ((hasDerivAt_const x (1:ℝ)).sub
    ((hasDerivAt_id x).pow 2)) hd.ne').rpow_const (p := c) (Or.inl hn)
  convert h using 1
  · rfl
  · change c * (1+x^2) / (x*(1-x^2)) * (x/(1-x^2))^c =
      (1*(1-x^2)-x*(0-(2:ℕ)*x^(2-1)*1))/(1-x^2)^2*c*(x/(1-x^2))^(c-1)
    rw [Real.rpow_sub_one hn]
    field_simp [hx.1.ne', hd.ne']
    ring

theorem continuousAt_wronskianWeight_zero {c : ℝ} (hc : 0 ≤ c) :
    ContinuousAt (wronskianWeight c) 0 := by
  have h : ContinuousAt (fun x : ℝ => x / (1 - x^2)) 0 :=
    continuousAt_id.div (continuousAt_const.sub (continuousAt_id.pow 2)) (by norm_num)
  exact (Real.continuousAt_rpow_const _ _ (Or.inr hc)).comp h

theorem angular_scaled_wronskian_zero
    {c : ℝ} (hc : 0 < c) {f f₁ f₂ g g₁ g₂ : ℝ → ℝ}
    (hf₀ : ContinuousAt f 0) (hf₁₀ : ContinuousAt f₁ 0)
    (hg₀ : ContinuousAt g 0) (hg₁₀ : ContinuousAt g₁ 0)
    (hf₁ : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (f₁ x) x)
    (hf₂ : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f₁ (f₂ x) x)
    (hg₁ : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt g (g₁ x) x)
    (hg₂ : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt g₁ (g₂ x) x)
    (hf : ∀ x ∈ Ioo (0:ℝ) 1, (1-x^2)*x*f₂ x+c*(1+x^2)*f₁ x-c*x*f x=0)
    (hg : ∀ x ∈ Ioo (0:ℝ) 1, (1-x^2)*x*g₂ x+c*(1+x^2)*g₁ x-c*x*g x=0)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    f x*g₁ x-f₁ x*g x=0 := by
  let F := fun y => wronskianWeight c y*(f y*g₁ y-f₁ y*g y)
  have hF (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) : HasDerivAt F 0 y := by
    have h := (hasDerivAt_wronskianWeight (c := c) hy).mul
      (((hf₁ y hy).mul (hg₂ y hy)).sub ((hf₂ y hy).mul (hg₁ y hy)))
    have hd : 0 < 1-y^2 := by nlinarith [mul_pos (sub_pos.mpr hy.2) (show 0 < 1+y by linarith [hy.1])]
    have hy₀ : y ≠ 0 := hy.1.ne'
    have hh : y*(1-y^2)*(f y*g₂ y-f₂ y*g y) +
        c*(1+y^2)*(f y*g₁ y-f₁ y*g y) = 0 := by
      calc
        _ = f y*((1-y^2)*y*g₂ y+c*(1+y^2)*g₁ y-c*y*g y) -
            g y*((1-y^2)*y*f₂ y+c*(1+y^2)*f₁ y-c*y*f y) := by ring
        _ = 0 := by rw [hg y hy, hf y hy]; ring
    have hh' : f y*g₂ y-f₂ y*g y =
      -(c*(1+y^2)/(y*(1-y^2)))*(f y*g₁ y-f₁ y*g y) := by
      field_simp [hy₀, hd.ne']
      linarith [hh]
    have hz : c * (1 + y^2) / (y * (1-y^2)) * wronskianWeight c y *
        (f y*g₁ y-f₁ y*g y) +
      wronskianWeight c y * (f₁ y*g₁ y+f y*g₂ y-(f₂ y*g y+f₁ y*g₁ y)) = 0 := by
      rw [show f₁ y * g₁ y + f y * g₂ y - (f₂ y * g y + f₁ y * g₁ y) =
        f y * g₂ y - f₂ y * g y by ring, hh']
      ring
    change HasDerivAt F _ y at h
    exact hz ▸ h
  have hcF : ∀ y ∈ Ioo (0:ℝ) 1, F y = F x := fun y hy =>
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
      (fun z hz => (hF z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hF z hz).deriv) hy hx
  have ht : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt F 0 :=
      (continuousAt_wronskianWeight_zero hc.le).mul ((hf₀.mul hg₁₀).sub (hf₁₀.mul hg₀))
    have hz : F 0 = 0 := by simp [F, wronskianWeight, Real.zero_rpow hc.ne']
    have hlim : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (F 0)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [hz] using hlim
  have ht' : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (F x)) :=
    tendsto_const_nhds.congr' (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy using (hcF y hy).symm)
  have hzero : F x = 0 := tendsto_nhds_unique ht' ht
  exact (mul_eq_zero.mp hzero).resolve_left (Real.rpow_pos_of_pos
    (div_pos hx.1 (by nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < 1+x by linarith [hx.1])])) _).ne'

theorem angular_ode_unique
    {c : ℝ} (hc : 0 < c) {f f₁ f₂ g g₁ g₂ : ℝ → ℝ}
    (hf₀ : ContinuousAt f 0) (hf₁₀ : ContinuousAt f₁ 0)
    (hg₀ : ContinuousAt g 0) (hg₁₀ : ContinuousAt g₁ 0)
    (hfpos₀ : f 0 ≠ 0) (hzero : g 0 = f 0)
    (hfpos : ∀ x ∈ Ioo (0:ℝ) 1, f x ≠ 0)
    (hf₁ : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (f₁ x) x)
    (hf₂ : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f₁ (f₂ x) x)
    (hg₁ : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt g (g₁ x) x)
    (hg₂ : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt g₁ (g₂ x) x)
    (hf : ∀ x ∈ Ioo (0:ℝ) 1, (1-x^2)*x*f₂ x+c*(1+x^2)*f₁ x-c*x*f x=0)
    (hg : ∀ x ∈ Ioo (0:ℝ) 1, (1-x^2)*x*g₂ x+c*(1+x^2)*g₁ x-c*x*g x=0) :
    EqOn f g (Ico (0:ℝ) 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hx₀
  · exact hzero.symm
  have hxI : x ∈ Ioo (0:ℝ) 1 := ⟨hx₀, hx.2⟩
  let F := fun y => g y / f y
  have hF (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) : HasDerivAt F 0 y := by
    have h := (hg₁ y hy).div (hf₁ y hy) (hfpos y hy)
    have hw := angular_scaled_wronskian_zero hc hf₀ hf₁₀ hg₀ hg₁₀ hf₁ hf₂ hg₁ hg₂ hf hg hy
    rw [show g₁ y * f y - g y * f₁ y = 0 by linear_combination hw, zero_div] at h
    exact h
  have hcF : ∀ y ∈ Ioo (0:ℝ) 1, F y = F x := fun y hy =>
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
      (fun z hz => (hF z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hF z hz).deriv) hy hxI
  have ht : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hcont : ContinuousAt F 0 := hg₀.div hf₀ hfpos₀
    have hz : F 0 = 1 := by simp [F, hzero, hfpos₀]
    have hlim : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (F 0)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [hz] using hlim
  have ht' : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (F x)) :=
    tendsto_const_nhds.congr' (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy using (hcF y hy).symm)
  have hlast := tendsto_nhds_unique ht' ht
  change g x / f x = 1 at hlast
  simpa only [one_mul] using ((div_eq_iff (hfpos x hxI)).mp hlast).symm

#print axioms angular_ode_unique
end
end GenericAngularODE
