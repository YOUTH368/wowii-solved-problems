
import Dim9SphereHeight
import Dim9Scalar
import Dim7AngularMean
import UniqueSphereIsotropy
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter Metric intervalIntegral
open scoped ENNReal Interval InnerProductSpace RealInnerProductSpace
noncomputable section
namespace VarianceDNine
open DistanceVariancePolar

noncomputable def chordSq (r s t : ℝ) : ℝ := r^2+s^2-2*r*s*t

noncomputable def angularKernel (r s : ℝ) : ℝ :=
  r+4*s^2/(9*r)-2*s^4/(33*r^3)+4*s^6/(429*r^5)-s^8/(1287*r^7)

noncomputable def chordPrimitive (r s t : ℝ) : ℝ :=
  let A := r^2+s^2
  let B := 2*r*s
  let f := 1-A^2/B^2
  let g := 2*A/B^2
  let h := -1/B^2
  let U := chordSq r s t
  (-((f^3)*U^(3/2:ℝ)/(3/2) +
    (3*f^2*g)*U^(5/2:ℝ)/(5/2) +
    (3*f*g^2+3*f^2*h)*U^(7/2:ℝ)/(7/2) +
    (g^3+6*f*g*h)*U^(9/2:ℝ)/(9/2) +
    (3*f*h^2+3*g^2*h)*U^(11/2:ℝ)/(11/2) +
    (3*g*h^2)*U^(13/2:ℝ)/(13/2) +
    (h^3)*U^(15/2:ℝ)/(15/2))/B)

theorem chordSq_nonneg {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : t ≤ 1) :
    0 ≤ chordSq r s t := by
  unfold chordSq
  nlinarith [sq_nonneg (r-s),mul_nonneg (mul_nonneg hr hs) (sub_nonneg.mpr ht)]

theorem chordPrimitive_deriv {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {t : ℝ} (ht : t ≤ 1) :
    HasDerivAt (chordPrimitive r s) ((1-t^2)^3*Real.sqrt (chordSq r s t)) t := by
  let A := r^2+s^2
  let B := 2*r*s
  let f := 1-A^2/B^2
  let g := 2*A/B^2
  let h := -1/B^2
  let U := chordSq r s t
  have hB : B ≠ 0 := by unfold B; positivity
  have hU : 0 ≤ U := chordSq_nonneg hr.le hs.le ht
  have hD : HasDerivAt (chordSq r s) (-B) t := by
    unfold chordSq B
    convert (hasDerivAt_const t (r^2+s^2)).sub ((hasDerivAt_id t).const_mul (2*r*s)) using 1 <;> try rfl
    norm_num
  have hd (j : ℕ) :
      HasDerivAt (fun x => (chordSq r s x)^((j:ℝ)+3/2)/((j:ℝ)+3/2))
        (U^j*Real.sqrt U*(-B)) t := by
    let p := (j:ℝ)+3/2
    have hp : 1 ≤ p := by unfold p; linarith [show (0:ℝ)≤j by positivity]
    have h' := ((Real.hasDerivAt_rpow_const (x:=U) (p:=p) (Or.inr hp)).comp t hD).div_const p
    have he : U^(p-1) = U^j*Real.sqrt U := by
      rw [show p-1=(j:ℝ)+1/2 by unfold p; ring,
        Real.rpow_add_of_nonneg hU (by positivity) (by norm_num),Real.rpow_natCast,← Real.sqrt_eq_rpow]
    change HasDerivAt (fun x => (chordSq r s x)^p/p) _ t at h'
    rw [he] at h'
    have hpn : p ≠ 0 := by unfold p; positivity
    convert h' using 1
    field_simp [hpn]
  have h0 := (hd 0).const_mul (f^3)
  have h1 := (hd 1).const_mul (3*f^2*g)
  have h2 := (hd 2).const_mul (3*f*g^2+3*f^2*h)
  have h3 := (hd 3).const_mul (g^3+6*f*g*h)
  have h4 := (hd 4).const_mul (3*f*h^2+3*g^2*h)
  have h5 := (hd 5).const_mul (3*g*h^2)
  have h6 := (hd 6).const_mul (h^3)
  have H := ((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).neg.div_const B
  have heq : (1-t^2)^3*Real.sqrt U =
      -((f^3)*(U^0*Real.sqrt U*(-B)) +
        (3*f^2*g)*(U^1*Real.sqrt U*(-B)) +
        (3*f*g^2+3*f^2*h)*(U^2*Real.sqrt U*(-B)) +
        (g^3+6*f*g*h)*(U^3*Real.sqrt U*(-B)) +
        (3*f*h^2+3*g^2*h)*(U^4*Real.sqrt U*(-B)) +
        (3*g*h^2)*(U^5*Real.sqrt U*(-B)) +
        (h^3)*(U^6*Real.sqrt U*(-B)))/B := by
    generalize Real.sqrt U = w
    rw [show U=A-B*t from rfl]
    unfold f g h
    field_simp [hB]
    ring
  change HasDerivAt (chordPrimitive r s) ((1-t^2)^3*Real.sqrt U) t
  rw [heq]
  convert H using 1 <;> try rfl
  funext x
  norm_num [chordPrimitive,f,g,h,A,B,Pi.add_apply,Function.comp_def]
  ring

theorem angular_scalar {r s : ℝ} (hs : 0 < s) (hrs : s ≤ r) :
    (35/32:ℝ)*(∫ t in (-1:ℝ)..1, (1-t^2)^3*Real.sqrt (chordSq r s t)) =
      angularKernel r s := by
  have hr := hs.trans_le hrs
  have hh : Continuous (fun t : ℝ => (1-t^2)^3*Real.sqrt (chordSq r s t)) := by
    unfold chordSq; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
      chordPrimitive_deriv hr hs ((uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1) ▸ ht).2))
    (hh.intervalIntegrable (-1) 1)]
  have e₁ : chordSq r s 1 = (r-s)^2 := by unfold chordSq; ring
  have eNeg : chordSq r s (-1) = (r+s)^2 := by unfold chordSq; ring
  have hp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
      (x^2)^((k:ℝ)/2) = x^k := by
    rw [← Real.rpow_natCast_mul hx]
    have h : (2:ℕ)*((k:ℝ)/2) = (k:ℝ) := by push_cast; ring
    rw [h,Real.rpow_natCast]
  have core (x : ℝ) (hx : 0≤x) :
    (x^2)^(3/2:ℝ)=x^3 ∧
    (x^2)^(5/2:ℝ)=x^5 ∧
    (x^2)^(7/2:ℝ)=x^7 ∧
    (x^2)^(9/2:ℝ)=x^9 ∧
    (x^2)^(11/2:ℝ)=x^11 ∧
    (x^2)^(13/2:ℝ)=x^13 ∧
    (x^2)^(15/2:ℝ)=x^15 := by
    exact ⟨by simpa only [Nat.cast_ofNat] using hp hx 3,
      by simpa only [Nat.cast_ofNat] using hp hx 5,
      by simpa only [Nat.cast_ofNat] using hp hx 7,
      by simpa only [Nat.cast_ofNat] using hp hx 9,
      by simpa only [Nat.cast_ofNat] using hp hx 11,
      by simpa only [Nat.cast_ofNat] using hp hx 13,
      by simpa only [Nat.cast_ofNat] using hp hx 15⟩
  obtain ⟨p3,p5,p7,p9,p11,p13,p15⟩ := core _ (sub_nonneg.mpr hrs)
  obtain ⟨q3,q5,q7,q9,q11,q13,q15⟩ := core _ (add_nonneg hr.le hs.le)
  unfold chordPrimitive angularKernel
  dsimp only
  rw [e₁,eNeg,p3,p5,p7,p9,p11,p13,p15,q3,q5,q7,q9,q11,q13,q15]
  field_simp [hr.ne',hs.ne']
  ring

#print axioms angular_scalar
end VarianceDNine


namespace VarianceDNine
open DistanceVariancePolar
noncomputable def axis (r : ℝ) : Space := toSpace (0,r)

theorem norm_axis (r : ℝ) : ‖axis r‖=|r| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),WithLp.prod_norm_sq_eq_of_L2]
  change ‖(0:Transverse)‖^2+‖r‖^2=|r|^2
  simp [Real.norm_eq_abs]

theorem axis_inner (r : ℝ) (y : Space) : ⟪axis r,y⟫_ℝ = r*y.snd := by
  rw [WithLp.prod_inner_apply]
  change ⟪(0:Transverse),y.fst⟫_ℝ + ⟪r,y.snd⟫_ℝ = _
  simp [mul_comm]

noncomputable def symmetricAngularKernel (r s : ℝ) : ℝ :=
  angularKernel (max r s) (min r s)
theorem sphere_average_chord (x : Space) (hx : 0 < ‖x‖) {s : ℝ} (hs : 0 < s) :
    (∫ y : Space, ‖x-s • y‖ ∂(sphereAmbientLaw Space)) =
      symmetricAngularKernel ‖x‖ s := by
  let r := ‖x‖
  let σ := (sphereAmbientLaw Space)
  let e := axis r
  have he : ‖x‖ = ‖e‖ := by rw [show e=axis r from rfl,norm_axis,abs_of_pos hx]
  let L : Space ≃ₗᵢ[ℝ] Space := (Submodule.span ℝ ({x-e} : Set Space)).orthogonal.reflection
  have hL : L x = e := Submodule.reflection_sub he
  have hEq : (∫ y : Space, ‖x-s • y‖ ∂σ) = ∫ y : Space, ‖e-s • y‖ ∂σ := by
    have h (y : Space) : ‖x-s • y‖ = ‖e-s • L y‖ := by
      rw [← hL, ← L.map_smul, ← L.map_sub, L.norm_map]
    simp_rw [h]
    have hc : Continuous (fun y : Space => ‖e-s • y‖) := by fun_prop
    rw [← integral_map L.continuous.measurable.aemeasurable hc.aestronglyMeasurable,
      show σ.map L = σ from sphereAmbientLaw_rotation Space L]
  have hRep : (∫ y : Space, ‖e-s • y‖ ∂σ) =
      ∫ y : Space, Real.sqrt (chordSq r s y.snd) ∂σ := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [sphereAmbientLaw_ae_unit Space] with y hy
    have hsQ : ‖e-s • y‖^2 = chordSq r s y.snd := by
      rw [norm_sub_sq_real, norm_smul, hy, Real.norm_eq_abs, abs_of_pos hs,
        real_inner_smul_right]
      change ‖axis r‖^2 - 2*(s*⟪axis r,y⟫_ℝ) + (s*1)^2 = _
      rw [norm_axis, abs_of_pos hx,axis_inner]
      unfold chordSq
      ring
    rw [← hsQ,Real.sqrt_sq (norm_nonneg _)]
  rw [show (sphereAmbientLaw Space)=σ from rfl, hEq,hRep]
  change (∫ y : Space, Real.sqrt (chordSq r s y.snd) ∂(sphereAmbientLaw Space)) = _
  rw [sphere_nine_height_integral (fun t => Real.sqrt (chordSq r s t))
    (by unfold chordSq; fun_prop)]
  unfold symmetricAngularKernel
  by_cases h : s ≤ r
  · rw [max_eq_left h,min_eq_right h]
    exact angular_scalar hs h
  · have hh : r ≤ s := (lt_of_not_ge h).le
    rw [max_eq_right hh,min_eq_left hh]
    have hc (t : ℝ) : chordSq r s t = chordSq s r t := by unfold chordSq; ring
    simp_rw [hc]
    exact angular_scalar hx hh


theorem angular_volume_kernel_eq {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    angularVolumeKernel Space v w =
      symmetricAngularKernel (v^((9:ℝ)⁻¹)) (w^((9:ℝ)⁻¹)) := by
  let _ := sphereLaw_probability Space
  let r := v^((9:ℝ)⁻¹)
  let s := w^((9:ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos hv _
  have hs : 0 < s := Real.rpow_pos_of_pos hw _
  unfold angularVolumeKernel
  rw [finrank_space]
  let c := symmetricAngularKernel r s
  change (∫ ω : sphere (0:Space) 1, ∫ η : sphere (0:Space) 1, ‖r•ω.1-s•η.1‖
      ∂sphereLaw Space ∂sphereLaw Space)=c
  have he (ω : sphere (0:Space) 1) :
      (∫ η : sphere (0:Space) 1, ‖r•ω.1-s•η.1‖ ∂sphereLaw Space)=c := by
    have hnorm : ‖r•ω.1‖=r := by
      rw [norm_smul,mem_sphere_zero_iff_norm.mp ω.2,mul_one,Real.norm_eq_abs,abs_of_pos hr]
    have h := sphere_average_chord (r•ω.1) (by rwa [hnorm]) hs
    rw [hnorm,sphereAmbientLaw,integral_map measurable_subtype_coe.aemeasurable
      ((by fun_prop : Continuous (fun y : Space => ‖r•ω.1-s•y‖)).aestronglyMeasurable)] at h
    exact h
  simp only [he,MeasureTheory.integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]

#print axioms sphere_average_chord
#print axioms angular_volume_kernel_eq
end VarianceDNine

namespace VarianceDNine
open DistanceVariancePolar VarianceCut
open VarianceDSeven (pairPower pairPower_inner_continuousOn pairPower_inner_splits pairPower_double_integral)

theorem angular_terms_ordered {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    angularKernel (x^((9:ℝ)⁻¹)) (y^((9:ℝ)⁻¹)) =
      x^(1/9:ℝ)*y^(0:ℝ)+(4/9)*x^(-1/9:ℝ)*y^(2/9:ℝ)-
        (2/33)*x^(-3/9:ℝ)*y^(4/9:ℝ)+(4/429)*x^(-5/9:ℝ)*y^(6/9:ℝ)-
        (1/1287)*x^(-7/9:ℝ)*y^(8/9:ℝ) := by
  have hp (a : ℝ) (ha : 0 ≤ a) (k : ℕ) :
      (a^((9:ℝ)⁻¹))^k=a^((k:ℝ)/9) := by
    rw [← Real.rpow_mul_natCast ha]
    congr 1
    ring
  unfold angularKernel
  rw [hp _ hy.le 2,hp _ hy.le 4,hp _ hy.le 6,hp _ hy.le 8,
    hp _ hx.le 3,hp _ hx.le 5,hp _ hx.le 7,Real.rpow_zero,mul_one]
  have hex (t : ℝ) : x^(-t)=(x^t)⁻¹ := Real.rpow_neg hx.le t
  rw [show (-1/9:ℝ)=-(1/9) by norm_num,show (-3/9:ℝ)=-(3/9) by norm_num,
      show (-5/9:ℝ)=-(5/9) by norm_num,show (-7/9:ℝ)=-(7/9) by norm_num,hex,hex,hex,hex]
  norm_num only [Nat.cast_ofNat,one_div]
  ring

theorem angular_volume_terms {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    angularVolumeKernel Space x y =
      pairPower (1/9) 0 x y+(4/9)*pairPower (-1/9) (2/9) x y-
        (2/33)*pairPower (-3/9) (4/9) x y+(4/429)*pairPower (-5/9) (6/9) x y-(1/1287)*pairPower (-7/9) (8/9) x y := by
  rw [angular_volume_kernel_eq hx hy]
  unfold symmetricAngularKernel pairPower
  rcases le_total x y with h|h
  · have hr := Real.rpow_le_rpow hx.le h (by norm_num : 0≤((9:ℝ)⁻¹))
    rw [max_eq_right h,min_eq_left h,max_eq_right hr,min_eq_left hr]
    rw [angular_terms_ordered hy hx]; ring
  · have hr := Real.rpow_le_rpow hy.le h (by norm_num : 0≤((9:ℝ)⁻¹))
    rw [max_eq_left h,min_eq_right h,max_eq_left hr,min_eq_right hr]
    rw [angular_terms_ordered hx hy]; ring

theorem angular_double_integral_terms {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    let I (α β : ℝ) := ∫ x : ℝ in a..b, ∫ y : ℝ in a..b, pairPower α β x y
    (∫ x : ℝ in a..b, ∫ y : ℝ in a..b, angularVolumeKernel Space x y) =
      I (1/9) 0+(4/9)*I (-1/9) (2/9)-
        (2/33)*I (-3/9) (4/9)+(4/429)*I (-5/9) (6/9)-(1/1287)*I (-7/9) (8/9) := by
  intro I
  let J (α β x : ℝ) := ∫ y : ℝ in a..b, pairPower α β x y
  have hcont (p : ℝ) : ContinuousOn (fun x : ℝ => x^p) (Icc a b) :=
    fun x hx => (Real.continuousAt_rpow_const x p (Or.inl (ha.trans_le hx.1).ne')).continuousWithinAt
  have hι (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) :
      IntervalIntegrable (J α β) volume a b := by
    let F (x : ℝ) := (1/(β+1)-1/(α+1))*x^(α+β+1)-
      (a^(β+1)/(β+1))*x^α+(b^(α+1)/(α+1))*x^β
    have hc : ContinuousOn F (Icc a b) :=
      (((hcont _).const_mul _).sub ((hcont _).const_mul _)).add ((hcont _).const_mul _)
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    apply hc.congr
    intro x hx
    exact pairPower_inner_splits ha hx hα hβ
  have he : (∫ x : ℝ in a..b, ∫ y : ℝ in a..b, angularVolumeKernel Space x y) =
      ∫ x : ℝ in a..b, J (1/9) 0 x+(4/9)*J (-1/9) (2/9) x-
        (2/33)*J (-3/9) (4/9) x+(4/429)*J (-5/9) (6/9) x-(1/1287)*J (-7/9) (8/9) x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx₀ := ha.trans_le hx.1
    have hai (α β : ℝ) : IntervalIntegrable (pairPower α β x) volume a b :=
      ((pairPower_inner_continuousOn α β hx₀).mono (fun y hy => ha.trans_le hy.1)).intervalIntegrable_of_Icc hab
    calc
      _ = ∫ y : ℝ in a..b, pairPower (1/9) 0 x y+(4/9)*pairPower (-1/9) (2/9) x y-
        (2/33)*pairPower (-3/9) (4/9) x y+(4/429)*pairPower (-5/9) (6/9) x y-(1/1287)*pairPower (-7/9) (8/9) x y := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le hab] at hy
        exact angular_volume_terms hx₀ (ha.trans_le hy.1)
      _ = _ := by
        rw [intervalIntegral.integral_sub ((((hai _ _).add ((hai _ _).const_mul _)).sub ((hai _ _).const_mul _)).add
          ((hai _ _).const_mul _)) ((hai _ _).const_mul _),
          intervalIntegral.integral_add (((hai _ _).add ((hai _ _).const_mul _)).sub ((hai _ _).const_mul _)) ((hai _ _).const_mul _),
          intervalIntegral.integral_sub ((hai _ _).add ((hai _ _).const_mul _)) ((hai _ _).const_mul _),
          intervalIntegral.integral_add (hai _ _) ((hai _ _).const_mul _)]
        simp only [intervalIntegral.integral_const_mul,J]
  rw [he]
  have h0 := hι (1/9) 0 (by norm_num) (by norm_num)
  have h1 := (hι (-1/9) (2/9) (by norm_num) (by norm_num)).const_mul (4/9)
  have h2 := (hι (-3/9) (4/9) (by norm_num) (by norm_num)).const_mul (2/33)
  have h3 := (hι (-5/9) (6/9) (by norm_num) (by norm_num)).const_mul (4/429)
  have h4 := (hι (-7/9) (8/9) (by norm_num) (by norm_num)).const_mul (1/1287)
  rw [intervalIntegral.integral_sub (((h0.add h1).sub h2).add h3) h4,
    intervalIntegral.integral_add ((h0.add h1).sub h2) h3,
    intervalIntegral.integral_sub (h0.add h1) h2,intervalIntegral.integral_add h0 h1]
  simp only [intervalIntegral.integral_const_mul,J,I]

theorem shell_mean_explicit_nine {u : ℝ} (hu : 0 < u) :
    let R := (u+1)^((9:ℝ)⁻¹)
    let a := u^((9:ℝ)⁻¹)
    innerSpaceMean (volumeShellMeasure Space u (u+1)) (volumeShellMeasure Space u (u+1)) =
      R^19*meanNumeratorNine (a/R) := by
  intro R a
  rw [shell_pair_mean_volume_coordinates Space hu.le,angular_double_integral_terms hu (by linarith)]
  dsimp only
  rw [pairPower_double_integral hu (by linarith) (by norm_num) (by norm_num),
    pairPower_double_integral hu (by linarith) (by norm_num) (by norm_num),
    pairPower_double_integral hu (by linarith) (by norm_num) (by norm_num),
    pairPower_double_integral hu (by linarith) (by norm_num) (by norm_num),
    pairPower_double_integral hu (by linarith) (by norm_num) (by norm_num)]
  norm_num only
  have hp (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : x^((n:ℝ)/9)=(x^((9:ℝ)⁻¹))^n := by
    rw [← Real.rpow_mul_natCast hx]
    congr 1
    ring
  have H (n : ℕ) : (u+1)^((n:ℝ)/9)=R^n := hp _ (by positivity) n
  have J (n : ℕ) : u^((n:ℝ)/9)=a^n := hp _ hu.le n
  have H19 := H 19
  have H10 := H 10
  have H8 := H 8
  have H6 := H 6
  have H4 := H 4
  have H2 := H 2
  have J19 := J 19
  have J17 := J 17
  have J15 := J 15
  have J13 := J 13
  have J11 := J 11
  have J9 := J 9
  have J10 := J 10
  have J8 := J 8
  have J6 := J 6
  have J4 := J 4
  have J2 := J 2
  norm_num at H19 H10 H8 H6 H4 H2 J19 J17 J15 J13 J11 J9 J10 J8 J6 J4 J2 ⊢
  rw [H19,H10,H8,H6,H4,H2,J19,J17,J15,J13,J11,J10,J8,J6,J4,J2,J9]
  unfold meanNumeratorNine
  have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  field_simp [hR.ne']
  ring

#print axioms angular_volume_terms
#print axioms shell_mean_explicit_nine
end VarianceDNine
