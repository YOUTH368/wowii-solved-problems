import MiddleShellGeometry
import Mathlib.Analysis.Calculus.SmoothSeries

namespace VarianceShellSeries
open Set Filter Metric VarianceRadialSeries
noncomputable section

def radialJTerm (d j : ℕ) (t : ℝ) : ℝ :=
  (2*(d:ℝ)^2)*((t^(2*j)-t^(d+1))/((d:ℝ)+1-2*(j:ℝ)))

def seriesJ (d : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' j : ℕ, c j*radialJTerm d j t

theorem radialWTerm_hasDerivAt {d j : ℕ} (hd : 0 < d)
    (he : (d:ℝ)+1-2*(j:ℝ) ≠ 0) (t : ℝ) :
    HasDerivAt (radialWTerm d j) (-(t^(d-1)*radialJTerm d j t)) t := by
  have h1 := ((hasDerivAt_const t (1:ℝ)).sub
    ((hasDerivAt_id t).pow (2*d+1))).div_const ((2*d+1:ℕ):ℝ)
  have h2 := (((hasDerivAt_id t).pow (d+2*j)).sub
    ((hasDerivAt_id t).pow (2*d+1))).div_const ((d:ℝ)+1-2*(j:ℝ))
  have h := (h1.sub h2).const_mul (2*(d:ℝ)^2/((d+2*j:ℕ):ℝ))
  convert h using 1 <;> try rfl
  have hL : 2*d+1-1=(d-1)+(d+1) := by omega
  have hM : d+2*j-1=(d-1)+2*j := by omega
  have hD : (d:ℝ)+2*(j:ℝ) ≠ 0 := by positivity
  have hL' : 2*(d:ℝ)+1 ≠ 0 := by positivity
  simp only [id_eq, mul_one, zero_sub, hL, hM, pow_add t (d-1)]
  unfold radialJTerm
  push_cast
  field_simp [hD,hL',he]
  ring

theorem nat_power_le_one {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) : x^n ≤ 1 := by
  simpa only [one_pow] using pow_le_pow_left₀ hx.1 hx.2 n

theorem abs_pow_sub_pow_le_one {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (n m : ℕ) :
    |x^n-x^m| ≤ 1 := by
  exact abs_le.mpr ⟨by linarith [nat_power_le_one hx m, pow_nonneg hx.1 n],
    by linarith [nat_power_le_one hx n, pow_nonneg hx.1 m]⟩

theorem one_le_abs_dimension_denom {d j : ℕ} (he : (d:ℝ)+1-2*(j:ℝ) ≠ 0) :
    1 ≤ |(d:ℝ)+1-2*(j:ℝ)| := by
  let k : ℤ := d+1-2*(j:ℤ)
  have hk : (k:ℝ)=(d:ℝ)+1-2*(j:ℝ) := by dsimp [k]; push_cast; ring
  have hk' : k ≠ 0 := by
    intro h
    apply he
    rw [← hk,h]
    norm_num
  have hp : 0 < |k| := abs_pos.mpr hk'
  have hi : (1:ℤ) ≤ |k| := by omega
  rw [← hk]
  exact_mod_cast hi

theorem radialJTerm_bound {d j : ℕ} {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |radialJTerm d j x| ≤ 2*(d:ℝ)^2 := by
  unfold radialJTerm
  rw [abs_mul,abs_of_nonneg (by positivity),abs_div]
  apply mul_le_of_le_one_right (by positivity)
  by_cases h : (d:ℝ)+1-2*(j:ℝ)=0
  · rw [h]; simp
  · exact (div_le_one (abs_pos.mpr h)).mpr
      ((abs_pow_sub_pow_le_one hx _ _).trans (one_le_abs_dimension_denom h))

theorem radialWTerm_bound {d j : ℕ} (hd : 0 < d) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |radialWTerm d j x| ≤ 4*(d:ℝ)^2 := by
  have hA : (1:ℝ) ≤ ((d+2*j:ℕ):ℝ) := by exact_mod_cast (show 1≤d+2*j by omega)
  have hB : (1:ℝ) ≤ ((2*d+1:ℕ):ℝ) := by exact_mod_cast (show 1≤2*d+1 by omega)
  have hApos : (0:ℝ)<((d+2*j:ℕ):ℝ) := by positivity
  have hBpos : (0:ℝ)<((2*d+1:ℕ):ℝ) := by positivity
  have he₁ : |(1-x^(2*d+1))/((2*d+1:ℕ):ℝ)| ≤ 1 := by
    rw [abs_div,abs_of_nonneg hBpos.le]
    apply (div_le_one hBpos).mpr
    simpa only [pow_zero] using (abs_pow_sub_pow_le_one hx 0 (2*d+1)).trans hB
  have he₂ : |(x^(d+2*j)-x^(2*d+1))/((d:ℝ)+1-2*(j:ℝ))| ≤ 1 := by
    rw [abs_div]
    by_cases h : (d:ℝ)+1-2*(j:ℝ)=0
    · rw [h]; simp
    · exact (div_le_one (abs_pos.mpr h)).mpr
        ((abs_pow_sub_pow_le_one hx _ _).trans (one_le_abs_dimension_denom h))
  unfold radialWTerm
  rw [abs_mul,abs_of_nonneg (by positivity)]
  have hp : 2*(d:ℝ)^2/((d+2*j:ℕ):ℝ) ≤ 2*(d:ℝ)^2 :=
    (div_le_iff₀ hApos).mpr (le_mul_of_one_le_right (by positivity) hA)
  have hh := (abs_sub _ _).trans (add_le_add he₁ he₂)
  calc
    _ ≤ 2*(d:ℝ)^2*(1+1) := mul_le_mul hp hh (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem seriesW_hasDerivAt {d : ℕ} (hd : 0 < d)
    (c : ℕ → ℝ) (hc : Summable fun j => |c j|)
    (hDen : ∀ j, c j ≠ 0 → (d:ℝ)+1-2*(j:ℝ) ≠ 0)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (seriesW d c) (-(t^(d-1)*seriesJ d c t)) t := by
  have hf (j : ℕ) (x : ℝ) :
      HasDerivAt (fun y => c j*radialWTerm d j y)
        (c j*(-(x^(d-1)*radialJTerm d j x))) x := by
    by_cases hj : c j=0
    · simpa only [hj,zero_mul] using hasDerivAt_const x (0:ℝ)
    · exact (radialWTerm_hasDerivAt hd (hDen j hj) x).const_mul (c j)
  have hB (j : ℕ) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      ‖c j*(-(x^(d-1)*radialJTerm d j x))‖ ≤ |c j| *(2*(d:ℝ)^2) := by
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_mul,abs_of_nonneg (pow_nonneg hx.1.le _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      _ ≤ 1*|radialJTerm d j x| :=
        mul_le_mul_of_nonneg_right (nat_power_le_one ⟨hx.1.le,hx.2.le⟩ _) (abs_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using (radialJTerm_bound (d:=d) (j:=j) ⟨hx.1.le,hx.2.le⟩)
  have hS := hc.mul_right (2*(d:ℝ)^2)
  have hw : Summable fun j => c j*radialWTerm d j t := by
    apply Summable.of_abs
    apply (hc.mul_right (4*(d:ℝ)^2)).of_nonneg_of_le (fun _ => abs_nonneg _)
    intro j
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (radialWTerm_bound hd ⟨ht.1.le,ht.2.le⟩) (abs_nonneg _)
  have h := hasDerivAt_tsum_of_isPreconnected hS isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun j x _ => hf j x) hB ht hw ht
  have he : (∑' j : ℕ, c j*(-(t^(d-1)*radialJTerm d j t))) = -(t^(d-1)*seriesJ d c t) := by
    rw [seriesJ,← neg_mul, ← tsum_mul_left]
    apply tsum_congr
    intro j
    ring
  rw [he] at h
  exact h


def radialJDTerm (d j : ℕ) (x : ℝ) : ℝ :=
  (2*(d:ℝ)^2)*((2*(j:ℝ)*x^(2*j-1)-((d:ℝ)+1)*x^d)/((d:ℝ)+1-2*(j:ℝ)))

def seriesJD (d : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, c j*radialJDTerm d j x

theorem radialJTerm_hasDerivAt (d j : ℕ) (t : ℝ) :
    HasDerivAt (radialJTerm d j) (radialJDTerm d j t) t := by
  have h := ((((hasDerivAt_id t).pow (2*j)).sub ((hasDerivAt_id t).pow (d+1))).div_const
    ((d:ℝ)+1-2*(j:ℝ))).const_mul (2*(d:ℝ)^2)
  convert h using 1 <;> try rfl
  simp only [radialJDTerm,id_eq,mul_one,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]

theorem radialJDTerm_bound {d j : ℕ} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |radialJDTerm d j t| ≤ 2*(d:ℝ)^2*(2*(j:ℝ)+(d:ℝ)+1) := by
  have ht₀ : 0 ≤ t := ht.1
  have hA : 0 ≤ 2*(j:ℝ)*t^(2*j-1) := by positivity
  have hB : 0 ≤ ((d:ℝ)+1)*t^d := by positivity
  have hC := mul_le_of_le_one_right (show 0 ≤ 2*(j:ℝ) by positivity) (nat_power_le_one ht (2*j-1))
  have hD := mul_le_of_le_one_right (show 0 ≤ (d:ℝ)+1 by positivity) (nat_power_le_one ht d)
  have hN : |2*(j:ℝ)*t^(2*j-1)-((d:ℝ)+1)*t^d| ≤ 2*(j:ℝ)+(d:ℝ)+1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  unfold radialJDTerm
  rw [abs_mul, abs_of_nonneg (by positivity),abs_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases h : (d:ℝ)+1-2*(j:ℝ)=0
  · rw [h]; simp; positivity
  · apply (div_le_iff₀ (abs_pos.mpr h)).mpr
    exact hN.trans (le_mul_of_one_le_right (by positivity) (one_le_abs_dimension_denom h))

theorem seriesJ_hasDerivAt (d : ℕ) (c : ℕ → ℝ)
    (hc : Summable fun j => |c j|) (hMom : Summable fun j : ℕ => 2*(j:ℝ)*|c j|)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (seriesJ d c) (seriesJD d c t) t := by
  let g (j : ℕ) := |c j| * (2*(d:ℝ)^2*(2*(j:ℝ)+(d:ℝ)+1))
  have hg : Summable g := by
    refine ((hMom.mul_left (2*(d:ℝ)^2)).add (hc.mul_left (2*(d:ℝ)^2*((d:ℝ)+1)))).congr ?_
    intro j
    dsimp [g]
    ring
  have hB (j : ℕ) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      ‖c j*radialJDTerm d j t‖ ≤ g j := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (radialJDTerm_bound ⟨ht.1.le,ht.2.le⟩) (abs_nonneg _)
  have hS : Summable fun j => c j*radialJTerm d j t := by
    apply Summable.of_abs
    apply (hc.mul_right (2*(d:ℝ)^2)).of_nonneg_of_le (fun _ => abs_nonneg _)
    intro j
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (radialJTerm_bound ⟨ht.1.le,ht.2.le⟩) (abs_nonneg _)
  exact hasDerivAt_tsum_of_isPreconnected hg isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun j x _ => (radialJTerm_hasDerivAt d j x).const_mul (c j)) hB ht hS ht

theorem seriesW_continuousOn {d : ℕ} (hd : 0 < d) (c : ℕ → ℝ)
    (hc : Summable fun j => |c j|) (hDen : ∀ j, c j ≠ 0 → (d:ℝ)+1-2*(j:ℝ) ≠ 0) :
    ContinuousOn (seriesW d c) (Icc 0 1) := by
  refine continuousOn_tsum (u:=fun j => |c j| * (4*(d:ℝ)^2)) ?_ (hc.mul_right _) ?_
  · intro j x _
    by_cases h : c j=0
    · simp only [h,zero_mul]
      exact continuousWithinAt_const
    · exact ((radialWTerm_hasDerivAt hd (hDen j h) x).const_mul (c j)).continuousAt.continuousWithinAt
  · intro j t ht
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (radialWTerm_bound hd ht) (abs_nonneg _)

theorem seriesJ_continuousOn (d : ℕ) (c : ℕ → ℝ) (hc : Summable fun j => |c j|) :
    ContinuousOn (seriesJ d c) (Icc 0 1) := by
  refine continuousOn_tsum (u:=fun j => |c j| * (2*(d:ℝ)^2)) ?_ (hc.mul_right _) ?_
  · intro j x _
    exact ((radialJTerm_hasDerivAt d j x).const_mul (c j)).continuousAt.continuousWithinAt
  · intro j t ht
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (radialJTerm_bound ht) (abs_nonneg _)

#print axioms seriesJ_hasDerivAt
#print axioms seriesW_continuousOn
#print axioms seriesJ_continuousOn

#print axioms seriesW_hasDerivAt
end
end VarianceShellSeries
