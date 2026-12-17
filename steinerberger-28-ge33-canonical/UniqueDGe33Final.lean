import UniqueDGe33Thick
import UniqueThinGeometric
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal Interval
noncomputable section
set_option maxHeartbeats 500000

namespace VarianceQuantitativeConcavity
open scoped Interval

theorem radial_uniform_first_moment {u : ℝ} (hu : 0 < u) {d : ℕ} (hd : 0 < d) :
    let p : ℝ := (d:ℝ)⁻¹
    let R := (u+1)^p
    let a := u^p
    (∫ x : ℝ in u..u+1, x^p) = ((u+1)*R-u*a)/(p+1) := by
  intro p R a
  have hp : 0 < p := inv_pos.mpr (by exact_mod_cast hd)
  rw [integral_rpow (Or.inl (by linarith : -1 < p))]
  rw [Real.rpow_add (by positivity : 0 < u+1),Real.rpow_add hu,Real.rpow_one,Real.rpow_one]
  unfold R a
  ring

theorem thin_radius_ratios {u : ℝ} (hu : 0 < u) {d : ℕ} (hd : 0 < d) :
    let p : ℝ := (d:ℝ)⁻¹
    let R := (u+1)^p
    let a := u^p
    let t := a/R
    let z := (d:ℝ)*(-Real.log t)/2
    let δ := (R-a)/(R+a)
    δ = Real.sinh (z/(d:ℝ))/Real.cosh (z/(d:ℝ)) ∧
      2*u+1=Real.cosh z/Real.sinh z := by
  intro p R a t z δ
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < p := inv_pos.mpr dp
  have ha : 0 < a := Real.rpow_pos_of_pos hu _
  have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have haR : a < R := Real.rpow_lt_rpow hu.le (by linarith) hp
  have ht : 0 < t := div_pos ha hR
  have ht' : t < 1 := (div_lt_one hR).mpr haR
  have hl : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht ht')
  have hz : 0 < z := by unfold z; positivity
  have hze : z/(d:ℝ)=(-Real.log t)/2 := by unfold z; field_simp
  have δt : δ=(1-t)/(1+t) := by
    unfold δ t
    field_simp [hR.ne',show R+a≠0 by positivity]
  constructor
  · rw [δt,hze,Real.sinh_eq,Real.cosh_eq,Real.exp_neg]
    let E := Real.exp ((-Real.log t)/2)
    have hE : 0 < E := Real.exp_pos _
    have hEq : E^2=t⁻¹ := by
      unfold E
      rw [← Real.exp_nat_mul]
      norm_num only [Nat.cast_ofNat]
      rw [show (2:ℝ)*(-Real.log t/2)=-Real.log t by ring,Real.exp_neg,Real.exp_log ht]
    have htEq : t=(E^2)⁻¹ := by rw [hEq, inv_inv]
    change _ = (E-E⁻¹)/2/((E+E⁻¹)/2)
    rw [htEq]
    field_simp [hE.ne',show E^2+1≠0 by positivity]
  · simp only [Real.cosh_eq,Real.sinh_eq,Real.exp_neg]
    let E := Real.exp z
    have hE : 0 < E := Real.exp_pos _
    have hEs : 1 < E := Real.one_lt_exp_iff.mpr hz
    have hEq : E^2=(u+1)/u := by
      unfold E
      rw [← Real.exp_nat_mul]
      norm_num only [Nat.cast_ofNat]
      have he : (2:ℝ)*z = -((Real.log t)*(d:ℝ)) := by unfold z; ring
      rw [he,Real.exp_neg,← Real.rpow_def_of_pos ht,power_radius_ratio hu hd,inv_div]
    change _ = (E+E⁻¹)/2/((E-E⁻¹)/2)
    have hE' : E^2-1 ≠ 0 := by nlinarith [mul_pos (show 0<E-1 by linarith) (show 0<E+1 by linarith)]
    field_simp [hE.ne',hE']
    rw [hEq]
    field_simp [hu.ne']
    ring

theorem thin_radial_mean_upper {u : ℝ} (hu : 0 < u) {d : ℕ} (hd : 0 < d) :
    let p : ℝ := (d:ℝ)⁻¹
    let R := (u+1)^p
    let a := u^p
    let t := a/R
    let z := (d:ℝ)*(-Real.log t)/2
    2*(∫ x : ℝ in u..u+1, x^p)/(R+a) ≤ 1+z^2/(3*(d:ℝ)) := by
  intro p R a t z
  let δ := (R-a)/(R+a)
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have pp : 0 < p := inv_pos.mpr dp
  have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have ha : 0 < a := Real.rpow_pos_of_pos hu _
  have haR : a < R := Real.rpow_lt_rpow hu.le (by linarith) pp
  have ht : 0 < t := div_pos ha hR
  have ht' : t < 1 := (div_lt_one hR).mpr haR
  have hz : 0 < z := by
    have h := neg_pos.mpr (Real.log_neg ht ht')
    unfold z; positivity
  obtain ⟨hδ,huZ⟩ := thin_radius_ratios hu hd
  change δ=Real.sinh (z/(d:ℝ))/Real.cosh (z/(d:ℝ)) at hδ
  change 2*u+1=Real.cosh z/Real.sinh z at huZ
  have hδ' : δ ≤ z/(d:ℝ) := by
    rw [hδ]
    apply (div_le_iff₀ (Real.cosh_pos _)).mpr
    exact sub_nonneg.mp (zcosh_sub_sinh_nonneg (by positivity))
  have hzt := thin_coth_bound hz
  have hcomp : (2*u+1)*δ ≤ (1+z^2/3)/(d:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hδ' (show 0 ≤ 2*u+1 by positivity)
    rw [huZ] at hh
    have he : Real.cosh z/Real.sinh z*(z/(d:ℝ))=(z*Real.cosh z/Real.sinh z)/(d:ℝ) := by ring
    rw [he] at hh
    rw [huZ]
    exact hh.trans (div_le_div_of_nonneg_right hzt dp.le)
  have hrad := radial_uniform_first_moment hu hd
  change (∫ x : ℝ in u..u+1, x^p) = ((u+1)*R-u*a)/(p+1) at hrad
  rw [hrad]
  have he : 2*(((u+1)*R-u*a)/(p+1))/(R+a)=(1+(2*u+1)*δ)/(p+1) := by
    unfold δ
    field_simp [show p+1≠0 by positivity,show R+a≠0 by positivity]
    ring
  rw [he]
  have hi := div_le_div_of_nonneg_right (add_le_add_right hcomp 1) (show 0≤p+1 by positivity)
  have hJ : (1+(1+z^2/3)/(d:ℝ))/(p+1)=1+z^2/(3*((d:ℝ)+1)) := by
    unfold p
    field_simp [dp.ne',show (d:ℝ)+1≠0 by positivity]
    ring
  rw [hJ] at hi
  exact hi.trans (add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg z)
    (show 0<3*(d:ℝ) by positivity) (by linarith)) 1)

#print axioms radial_uniform_first_moment
#print axioms thin_radius_ratios
#print axioms thin_radial_mean_upper
end VarianceQuantitativeConcavity

namespace VarianceQuantitativeConcavity

theorem thin_angular_square_bound {d δ H : ℝ} (hd : 33 ≤ d) (hδ : 0 ≤ δ)
    (hD : δ ≤ 4/(5*d)) (hH₀ : 0 ≤ H)
    (hH : H ≤ Real.sqrt ((1+δ^2)/2)*
      (1-((1-δ^2)/(1+δ^2))^2/(8*d))) :
    2*H^2 ≤ 1-(49/200-16/825)/d := by
  let c := (1-δ^2)/(1+δ^2)
  have dp : 0 < d := by linarith
  have hδ2 : δ^2 ≤ 16/(825*d) := by
    have hs := pow_le_pow_left₀ hδ hD 2
    have he : (4/(5*d):ℝ)^2=16/(825*d)*(33/d) := by ring
    rw [he] at hs
    exact hs.trans (by
      simpa using mul_le_mul_of_nonneg_left ((div_le_one dp).mpr hd)
        (show (0:ℝ)≤16/(825*d) by positivity))
  have hδsmall : δ^2 ≤ 16/(825*33:ℝ) := hδ2.trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  have hδa : δ^2≤1 := hδsmall.trans (by norm_num)
  have hc₀ : 0 ≤ c := div_nonneg (sub_nonneg.mpr hδa) (by positivity)
  have hc₁ : c ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg δ])
  have hc2hi : c^2 ≤ 1 := by simpa using pow_le_pow_left₀ hc₀ hc₁ 2
  have hc2 : (99/100:ℝ) ≤ c^2 := by
    have he : c^2=1-4*δ^2/(1+δ^2)^2 := by
      unfold c
      field_simp
      ring
    have hh : 4*δ^2/(1+δ^2)^2 ≤ 4*δ^2 := by
      have hden : 1≤(1+δ^2)^2 := by nlinarith [sq_nonneg δ,sq_nonneg (δ^2)]
      simpa using div_le_div_of_nonneg_left (show 0 ≤ 4*δ^2 by positivity)
        (show (0:ℝ)<1 by norm_num) hden
    rw [he]
    norm_num at hδsmall
    linarith
  have hx : 0 ≤ 1-c^2/(8*d) := by
    apply sub_nonneg.mpr ((div_le_one (by positivity)).mpr _)
    linarith
  have hY : 1-c^2/(8*d) ≤ 1-99/(800*d) := by
    have h := div_le_div_of_nonneg_right hc2 (show 0≤8*d by positivity)
    have he : ((99/100:ℝ)/(8*d)) = 99/(800*d) := by ring
    rw [he] at h
    linarith
  have hS : (1-99/(800*d))^2 ≤ 1-49/(200*d) := by
    have hh : 0 ≤ 1600*d-9801 := by linarith
    have he : (1-49/(200*d))-(1-99/(800*d))^2 =
        (1600*d-9801)/(640000*d^2) := by field_simp; ring
    have hp : 0 ≤ (1600*d-9801)/(640000*d^2) := div_nonneg hh (by positivity)
    linarith only [he,hp]
  have hHH := pow_le_pow_left₀ hH₀ hH 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hHH
  change H^2 ≤ (1+δ^2)/2*(1-c^2/(8*d))^2 at hHH
  have h₁ : 2*H^2 ≤ (1+δ^2)*(1-c^2/(8*d))^2 := by linarith only [hHH]
  have h₂ := (pow_le_pow_left₀ hx hY 2).trans hS
  have h₃ : (1+δ^2)*(1-c^2/(8*d))^2 ≤ (1+16/(825*d))*(1-49/(200*d)) :=
    mul_le_mul (by linarith) h₂ (sq_nonneg _) (by positivity)
  have h₄ : (1+16/(825*d))*(1-49/(200*d)) ≤ 1-(49/200-16/825)/d := by
    have hp : 0 ≤ (16/(825*d):ℝ)*(49/(200*d)) := by positivity
    have he : (16/(825*d):ℝ)-(49/(200*d))=(16/825-49/200)/d := by ring
    have he' : (1+16/(825*d))*(1-49/(200*d)) =
        1+(16/(825*d)-49/(200*d))-(16/(825*d))*(49/(200*d)) := by ring
    rw [he',he,show (16/825-49/200:ℝ)/d= -((49/200-16/825)/d) by ring]
    linarith only [hp]
  exact h₁.trans (h₃.trans h₄)

theorem thin_shell_slope_product_lt {d a R H M slope Er δ : ℝ}
    (hd : 33 ≤ d) (ha : 0 ≤ a) (hRa : a < R)
    (hM₀ : 0 ≤ M) (hH₀ : 0 ≤ H) (hEr₀ : 0 ≤ Er)
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 4/(5*d))
    (hM : M ≤ 2*H*Er) (hS : slope ≤ 2*H*(R-a))
    (hEr : 2*Er/(R+a) ≤ 1+16/(75*d))
    (hH : H ≤ Real.sqrt ((1+δ^2)/2)*
      (1-((1-δ^2)/(1+δ^2))^2/(8*d))) :
    M*slope < R^2-a^2 := by
  have hR : 0 < R := ha.trans_lt hRa
  have hv : 0 < R+a := by positivity
  have hgap : 0 < R-a := sub_pos.mpr hRa
  have h1 := (mul_le_mul_of_nonneg_left hS hM₀).trans
      (mul_le_mul_of_nonneg_right hM (by positivity : 0≤2*H*(R-a)))
  have hA := thin_angular_square_bound hd hδ₀ hδ hH₀ hH
  have hB := mul_le_mul hA hEr (by positivity : 0 ≤ 2*Er/(R+a)) ((show 0 ≤ 2*H^2 by positivity).trans hA)
  have hP := mul_lt_mul_of_pos_right (hB.trans_lt (repaired_thin_margin hd))
    (show 0 < (R-a)*(R+a) by positivity)
  have hQ : 2 * H^2 * (2*Er/(R+a))*((R-a)*(R+a)) =
      (2*H*Er)*(2*H*(R-a)) := by field_simp [hv.ne']
  rw [hQ] at hP
  have hE : 1*((R-a)*(R+a))=R^2-a^2 := by ring
  rw [hE] at hP
  exact h1.trans_lt hP

#print axioms thin_angular_square_bound
#print axioms thin_shell_slope_product_lt
end VarianceQuantitativeConcavity

namespace DistanceVariancePolar
open VarianceCut VarianceQuantitativeConcavity Filter Set
open scoped Topology Interval
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Thin exclusion from exact normalized-window geometry. The three
geometric H/mean/slope estimates are deliberately explicit hypotheses. -/
theorem thin_stationary_excluded_of_window_bounds {u H : ℝ} (hu : 0 < u)
    (hd : 33 ≤ Module.finrank ℝ E) (hH₀ : 0 ≤ H)
    (hthin : let p : ℝ := (Module.finrank ℝ E : ℝ)⁻¹
      (Module.finrank ℝ E : ℝ)*(-Real.log (u^p/(u+1)^p))/2 ≤ 4/5)
    (hM : let p : ℝ := (Module.finrank ℝ E : ℝ)⁻¹
      scalarShellMean E u ≤ 2*H*(∫ x : ℝ in u..u+1, x^p))
    (hS : let p : ℝ := (Module.finrank ℝ E : ℝ)⁻¹
      deriv (scalarShellMean E) u ≤ 2*H*((u+1)^p-u^p))
    (hH : let p : ℝ := (Module.finrank ℝ E : ℝ)⁻¹
      let δ := ((u+1)^p-u^p)/((u+1)^p+u^p)
      H ≤ Real.sqrt ((1+δ^2)/2)*(1-((1-δ^2)/(1+δ^2))^2/(8*(Module.finrank ℝ E : ℝ)))) :
    deriv (scalarShellVar E) u ≠ 0 := by
  intro hz
  let n := Module.finrank ℝ E
  let d : ℝ := n
  let p := d⁻¹
  let R := (u+1)^p
  let a := u^p
  let t := a/R
  let z := d*(-Real.log t)/2
  let δ := (R-a)/(R+a)
  let Er := ∫ x : ℝ in u..u+1, x^p
  let K (q : ℝ×ℝ) := angularVolumeKernel E q.1 q.2
  let m := scalarShellMean E u
  let slope := 2*(windowPotential K u (u+1)-windowPotential K u u)
  have npos : 0 < n := by omega
  have dp : 0 < d := by unfold d; exact_mod_cast npos
  have pp : 0 < p := inv_pos.mpr dp
  have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have ha : 0 < a := Real.rpow_pos_of_pos hu _
  have haR : a<R := Real.rpow_lt_rpow hu.le (by linarith) pp
  have ht : 0 < t := div_pos ha hR
  have ht' : t<1 := (div_lt_one hR).mpr haR
  have hδ₀ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr haR.le) (by positivity)
  have hz₀ : 0 < z := by
    have hh := neg_pos.mpr (Real.log_neg ht ht')
    change 0 < d*(-Real.log t)/2
    positivity
  have hz₁ : z ≤ 4/5 := hthin
  obtain ⟨hδ,huZ⟩ := thin_radius_ratios hu npos
  change δ=Real.sinh (z/d)/Real.cosh (z/d) at hδ
  have hδ' : δ ≤ z/d := by
    rw [hδ]
    apply (div_le_iff₀ (Real.cosh_pos _)).mpr
    exact sub_nonneg.mp (zcosh_sub_sinh_nonneg (by positivity))
  have hδ'' : δ ≤ 4/(5*d) := hδ'.trans ((div_le_div_of_nonneg_right hz₁ dp.le).trans_eq (by ring))
  have hEr : 2*Er/(R+a) ≤ 1+16/(75*d) := by
    have h := thin_radial_mean_upper hu npos
    change 2*Er/(R+a) ≤ 1+z^2/(3*d) at h
    refine h.trans (add_le_add_right ?_ 1)
    have hh := pow_le_pow_left₀ hz₀.le hz₁ 2
    exact (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ 3*d)).trans_eq (by ring)
  have hEr₀ : 0 ≤ Er := intervalIntegral.integral_nonneg (by linarith) (fun x hx =>
    Real.rpow_nonneg (hu.le.trans hx.1) _)
  have hm : 0 ≤ m := by
    rw [show m=innerSpaceMean (volumeShellMeasure E u (u+1)) (volumeShellMeasure E u (u+1)) from
      (shell_pair_mean_volume_coordinates E hu.le).symm]
    exact integral_nonneg fun _ => norm_nonneg _
  have hSlopeD : deriv (scalarShellMean E) u=slope := by
    exact (kernelWindow_diagonal_hasDerivAt (continuous_angularVolumeKernel E)
      (angularVolumeKernel_symmetric (E:=E)) u).deriv
  have hM' : m≤2*H*Er := hM
  have hS' : slope≤2*H*(R-a) := hSlopeD ▸ hS
  have hH' : H ≤ Real.sqrt ((1+δ^2)/2)*(1-((1-δ^2)/(1+δ^2))^2/(8*d)) := hH
  have hno := thin_shell_slope_product_lt (show (33:ℝ) ≤ d by unfold d n; exact_mod_cast hd) ha.le haR hm hH₀ hEr₀ hδ₀ hδ'' hM' hS' hEr hH'
  rw [(scalarShellVar_hasDerivAt E u).deriv] at hz
  change 2*(R^2-a^2)-4*m*(windowPotential K u (u+1)-windowPotential K u u)=0 at hz
  unfold slope at hno
  linarith only [hz,hno]

#print axioms thin_stationary_excluded_of_window_bounds
end DistanceVariancePolar

namespace DistanceVariancePolar
open VarianceCut VarianceDGeFive VarianceQuantitativeConcavity Filter Set
open scoped Topology ENNReal

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem uniqueStationary_of_eventual_strict :
    (∀ u > 0, deriv (scalarShellVar E) u=0 →
      ∀ᶠ h : ℝ in 𝓝[≠] (0:ℝ), scalarShellVar E u < scalarShellVar E (u+h)) →
    (Ioi (0:ℝ) ∩ {x | deriv (scalarShellVar E) x=0}).Subsingleton := by
  intro hs
  apply stationary_unique_of_strict_local_min _ (fun u _ => (scalarShellVar_hasDerivAt E u).differentiableAt)
  intro u hu hz
  have h := hs u hu hz
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨ε,hε,hf⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε,hε,?_⟩
  intro y hy hne
  have hh : y-u ∈ Metric.ball (0:ℝ) ε := by simpa [Metric.mem_ball,Real.dist_eq] using hy
  have hm : y-u ∈ ({0}ᶜ : Set ℝ) := sub_ne_zero.mpr hne
  have h' := hf hh hm
  rwa [show u+(y-u)=y by ring] at h'

omit [MeasurableSpace E] [BorelSpace E] in
theorem volumeShell_eq_squaredShell {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volumeShell E ((Real.sqrt a)^(Module.finrank ℝ E)) ((Real.sqrt b)^(Module.finrank ℝ E)) =
      {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b} := by
  have hd : Module.finrank ℝ E ≠ 0 := Module.finrank_pos.ne'
  ext x
  change ((Real.sqrt a)^Module.finrank ℝ E≤‖x‖^Module.finrank ℝ E ∧
      ‖x‖^Module.finrank ℝ E≤(Real.sqrt b)^Module.finrank ℝ E) ↔ _
  rw [pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (norm_nonneg _) hd,
    pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) hd,
    ← sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _),
    ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),Real.sq_sqrt ha,Real.sq_sqrt hb]
  rfl

theorem centered_normalized_optimal_shell {μ : Measure E}
    (hμ : CenteredCappedLaw (unitCap E) μ)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw (unitCap E) ν → pairDistanceVariance μ ≤ pairDistanceVariance ν)
    (hd : 5 ≤ Module.finrank ℝ E) :
    ∃ u > 0, μ=volumeShellMeasure E u (u+1) ∧ deriv (scalarShellVar E) u=0 := by
  obtain ⟨a,b,ha,hab,hm⟩ := centered_minimizer_shell_positive_hole_dim_ge_five
    (unitCap_lt_top (Space:=E)) (unitCap_ne_zero (Space:=E)) hμ hmin hd
  let u := (Real.sqrt a)^(Module.finrank ℝ E)
  let v := (Real.sqrt b)^(Module.finrank ℝ E)
  have hu : 0 < u := by unfold u; positivity
  have hv : u < v := pow_lt_pow_left₀ (Real.sqrt_lt_sqrt ha.le hab) (Real.sqrt_nonneg _) Module.finrank_pos.ne'
  have he : μ=volumeShellMeasure E u v := by
    unfold volumeShellMeasure u v
    rw [volumeShell_eq_squaredShell E ha.le (ha.trans hab).le]
    exact hm
  have hM := volumeShellMeasure_mass E (u:=u) (v:=v) hu.le
  have hMass : μ univ = 1 := hμ.probability.measure_univ
  rw [← he,hMass] at hM
  have hU := congrArg ENNReal.toReal hM
  rw [ENNReal.toReal_one,ENNReal.toReal_ofReal (sub_nonneg.mpr hv.le)] at hU
  have hV : v=u+1 := by linarith
  rw [hV] at he
  refine ⟨u,hu,he,?_⟩
  have hlocal : IsLocalMin (scalarShellVar E) u := by
    filter_upwards [Ioi_mem_nhds hu] with w hw
    change 0 < w at hw
    rw [← shell_variance_eq E hu.le,← shell_variance_eq E hw.le,← he]
    exact hmin _ (volumeShellMeasure_one_centered E hw.le)
  exact hlocal.deriv_eq_zero

theorem unique_centered_normalized_minimizer_of_strict_stationaries
    (hd : 5 ≤ Module.finrank ℝ E)
    (hs : ∀ u > 0, deriv (scalarShellVar E) u=0 →
      ∀ᶠ h : ℝ in 𝓝[≠] (0:ℝ), scalarShellVar E u < scalarShellVar E (u+h)) :
    ∃! μ : Measure E, CenteredCappedLaw (unitCap E) μ ∧
      ∀ ν : Measure E, CenteredCappedLaw (unitCap E) ν → pairDistanceVariance μ ≤ pairDistanceVariance ν := by
  obtain ⟨μ,hμ,hm⟩ := exists_centered_capped_minimizer (by omega : 0 < Module.finrank ℝ E)
    (unitCap_lt_top (Space:=E)) (unitCap_ne_zero (Space:=E))
  refine ⟨μ,⟨hμ,hm⟩,?_⟩
  intro ν hν
  obtain ⟨u,hu,he,hsu⟩ := centered_normalized_optimal_shell E hμ hm hd
  obtain ⟨v,hv,hf,hsv⟩ := centered_normalized_optimal_shell E hν.1 hν.2 hd
  have hu' : u ∈ Ioi (0:ℝ) ∩ {x | deriv (scalarShellVar E) x=0} := ⟨hu,hsu⟩
  have hv' : v ∈ Ioi (0:ℝ) ∩ {x | deriv (scalarShellVar E) x=0} := ⟨hv,hsv⟩
  have huv := uniqueStationary_of_eventual_strict E hs hv' hu'
  rw [hf,he,huv]

#print axioms centered_normalized_optimal_shell
#print axioms unique_centered_normalized_minimizer_of_strict_stationaries
end DistanceVariancePolar

namespace DistanceVariancePolar
open VarianceCut VarianceDGeFive VarianceQuantitativeConcavity Filter Set
open scoped Topology Interval ENNReal
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem thin_stationary_excluded {u : ℝ} (hu : 0 < u)
    (hd : 33 ≤ Module.finrank ℝ E)
    (hthin : let p : ℝ := (Module.finrank ℝ E : ℝ)⁻¹
      (Module.finrank ℝ E : ℝ)*(-Real.log (u^p/(u+1)^p))/2 ≤ 4/5) :
    deriv (scalarShellVar E) u ≠ 0 := by
  let p : ℝ := (Module.finrank ℝ E : ℝ)⁻¹
  let R := (u+1)^p
  let a := u^p
  let δ := (R-a)/(R+a)
  let H := angularGapAverage E δ
  have dp : 0 < (Module.finrank ℝ E : ℝ) := by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℝ E)
  have pp : 0 < p := inv_pos.mpr dp
  have ha : 0 < a := Real.rpow_pos_of_pos hu _
  have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have haR : a<R := Real.rpow_lt_rpow hu.le (by linarith) pp
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr haR.le) (by positivity)
  have hδ' : δ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hH₀ : 0 ≤ H := integral_nonneg fun _ => Real.sqrt_nonneg _
  apply thin_stationary_excluded_of_window_bounds E hu hd hH₀ hthin
  · change scalarShellMean E u ≤ 2*H*unitWindow (fun x => x^p) u
    rw [show scalarShellMean E u =
      innerSpaceMean (volumeShellMeasure E u (u+1)) (volumeShellMeasure E u (u+1)) from
       (shell_pair_mean_volume_coordinates E hu.le).symm]
    exact shell_pair_mean_thin_upper E hu
  · have hEq : (fun v => innerSpaceMean (volumeShellMeasure E v (v+1)) (volumeShellMeasure E v (v+1))) =ᶠ[𝓝 u]
        scalarShellMean E := by
      filter_upwards [eventually_gt_nhds hu] with v hv
      exact shell_pair_mean_volume_coordinates E hv.le
    have h := shell_pair_mean_thin_deriv_upper E hu
    dsimp only at h
    rw [hEq.deriv_eq] at h
    exact h
  · have h := angularGapAverage_upper E hδ hδ' (fun _ hx => pair_sqrt_tangent hx)
    change H ≤ _ at h ⊢
    convert h using 1; ring

theorem shell_stationary_strict_local_dim_ge33 {u : ℝ} (hu : 0 < u)
    (hd : 33 ≤ Module.finrank ℝ E) (hz : deriv (scalarShellVar E) u = 0) :
    ∀ᶠ h : ℝ in 𝓝[≠] 0, scalarShellVar E u < scalarShellVar E (u+h) := by
  let p : ℝ := (Module.finrank ℝ E : ℝ)⁻¹
  let R := (u+1)^p
  let a := u^p
  let z := (Module.finrank ℝ E : ℝ)*(-Real.log (a/R))/2
  by_cases hthin : z ≤ 4/5
  · exact False.elim ((thin_stationary_excluded E hu hd hthin) hz)
  · apply thick_stationary_shell_strict_local E hu hd hz _ (lt_of_not_ge hthin)
    have hΓ := volumeShell_mean_lower_gamma E hu.le (by omega : 2 ≤ Module.finrank ℝ E)
    change R*Steinerberger28.gammaMean (Module.finrank ℝ E) ≤
      innerSpaceMean (volumeShellMeasure E u (u+1)) (volumeShellMeasure E u (u+1)) at hΓ
    rw [shell_pair_mean_volume_coordinates E hu.le] at hΓ
    apply (le_div_iff₀ (show 0<R by unfold R; positivity)).mpr
    change Steinerberger28.gammaMean (Module.finrank ℝ E)*R ≤
      ∫ s : ℝ in u..u+1, ∫ t : ℝ in u..u+1, angularVolumeKernel E s t
    rwa [mul_comm]

theorem unique_centered_normalized_minimizer_dim_ge33 (hd : 33 ≤ Module.finrank ℝ E) :
    ∃! μ : Measure E, CenteredCappedLaw (unitCap E) μ ∧
      ∀ ν : Measure E, CenteredCappedLaw (unitCap E) ν → pairDistanceVariance μ ≤ pairDistanceVariance ν := by
  apply unique_centered_normalized_minimizer_of_strict_stationaries E (by omega)
  intro u hu hz
  exact shell_stationary_strict_local_dim_ge33 E hu hd hz

#print axioms shell_stationary_strict_local_dim_ge33
#print axioms unique_centered_normalized_minimizer_dim_ge33
end DistanceVariancePolar

namespace DistanceVariancePolar
open VarianceCut VarianceDGeFive VarianceQuantitativeConcavity Filter Set
open scoped Topology ENNReal
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- In high dimension the exact normalized moving-window objective has
a unique positive stationary parameter. It attains the optimum over
the full nonnegative window domain. -/
theorem unique_positive_stationary_shell_parameter_dim_ge33 (hd : 33 ≤ Module.finrank ℝ E) :
    ∃! u : ℝ, 0 < u ∧ deriv (scalarShellVar E) u = 0 ∧
      ∀ v : ℝ, 0 ≤ v → scalarShellVar E u ≤ scalarShellVar E v := by
  obtain ⟨μ,hμ,_⟩ := unique_centered_normalized_minimizer_dim_ge33 E hd
  obtain ⟨u,hu,he,hs⟩ := centered_normalized_optimal_shell E hμ.1 hμ.2 (by omega)
  refine ⟨u,⟨hu,hs,?_⟩,?_⟩
  · intro v hv
    rw [← shell_variance_eq E hu.le,← shell_variance_eq E hv,← he]
    exact hμ.2 _ (volumeShellMeasure_one_centered E hv)
  · intro v hv
    have hsub := uniqueStationary_of_eventual_strict E
      (fun w hw hw' => shell_stationary_strict_local_dim_ge33 E hw hd hw')
    exact hsub ⟨hv.1,hv.2.1⟩ ⟨hu,hs⟩

#print axioms unique_positive_stationary_shell_parameter_dim_ge33
end DistanceVariancePolar
