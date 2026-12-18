import UniqueMomentBase
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal Pointwise InnerProductSpace BigOperators
noncomputable section
namespace DistanceVariancePolar
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

def rotationSphere (L : E ≃ₗᵢ[ℝ] E) (x : sphere (0:E) 1) : sphere (0:E) 1 :=
  ⟨L x.1, by rw [mem_sphere_zero_iff_norm,L.norm_map]; exact mem_sphere_zero_iff_norm.mp x.2⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem measurable_rotationSphere (L : E ≃ₗᵢ[ℝ] E) : Measurable (rotationSphere E L) :=
  (L.continuous.measurable.comp measurable_subtype_coe).subtype_mk

omit [Nontrivial E] in
theorem sphereLaw_rotation (L : E ≃ₗᵢ[ℝ] E) :
    (sphereLaw E).map (rotationSphere E L) = sphereLaw E := by
  unfold sphereLaw
  rw [Measure.map_smul]
  congr 1
  ext U hU
  rw [Measure.map_apply (measurable_rotationSphere E L) hU,
    Measure.toSphere_apply' volume ((measurable_rotationSphere E L) hU),
    Measure.toSphere_apply' volume hU]
  let A : Set E := Ioo (0:ℝ) 1 • ((Subtype.val : sphere (0:E) 1 → E) '' U)
  have hA : Ioo (0:ℝ) 1 • ((Subtype.val : sphere (0:E) 1 → E) '' (rotationSphere E L ⁻¹' U)) =
      L ⁻¹' A := by
    ext z
    constructor
    · rintro ⟨r,hr,y,⟨x,hx,rfl⟩,rfl⟩
      change L (r • x.1) ∈ A
      exact ⟨r,hr,L x.1,⟨rotationSphere E L x,hx,rfl⟩,by simp⟩
    · intro hz
      change L z ∈ A at hz
      obtain ⟨r,hr,y,⟨x,hx,rfl⟩,hz⟩ := hz
      refine ⟨r,hr,L.symm x.1,⟨rotationSphere E L.symm x,?_,rfl⟩,?_⟩
      · change rotationSphere E L (rotationSphere E L.symm x) ∈ U
        have he : rotationSphere E L (rotationSphere E L.symm x) = x := by ext; simp [rotationSphere]
        rwa [he]
      · change r • L.symm x.1 = z
        change r • x.1 = L z at hz
        rw [← L.symm.map_smul, hz, L.symm_apply_apply]
  rw [hA]
  have he := L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding A
  exact congrArg (fun z : ℝ≥0∞ => (Module.finrank ℝ E : ℝ≥0∞)*z) he

omit [Nontrivial E] in
theorem sphereAmbientLaw_rotation (L : E ≃ₗᵢ[ℝ] E) :
    (sphereAmbientLaw E).map L = sphereAmbientLaw E := by
  unfold sphereAmbientLaw
  rw [Measure.map_map L.continuous.measurable measurable_subtype_coe,
    show L ∘ (Subtype.val : sphere (0:E) 1 → E) =
      Subtype.val ∘ rotationSphere E L from rfl,
    ← Measure.map_map measurable_subtype_coe (measurable_rotationSphere E L),
    sphereLaw_rotation]

omit [Nontrivial E] in
theorem sphere_inner_second_moment_eq {x y : E} (hxy : ‖x‖=‖y‖) :
    (∫ z : E, ⟪x,z⟫_ℝ^2 ∂sphereAmbientLaw E) = ∫ z : E, ⟪y,z⟫_ℝ^2 ∂sphereAmbientLaw E := by
  let L : E ≃ₗᵢ[ℝ] E := (Submodule.span ℝ ({x-y} : Set E)).orthogonal.reflection
  have hL : L x = y := Submodule.reflection_sub hxy
  have h := integral_map (μ := sphereAmbientLaw E) L.continuous.measurable.aemeasurable
    (f := fun z => ⟪L x,z⟫_ℝ^2) ((by fun_prop : Continuous (fun z => ⟪L x,z⟫_ℝ^2)).aestronglyMeasurable)
  rw [sphereAmbientLaw_rotation] at h
  simp_rw [L.inner_map_map] at h
  rw [hL] at h
  exact h.symm

theorem sphere_inner_second_moment {x : E} (hx : ‖x‖=1) :
    (∫ z : E, ⟪x,z⟫_ℝ^2 ∂sphereAmbientLaw E) = ((Module.finrank ℝ E : ℝ)⁻¹) := by
  let d := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let μ := sphereAmbientLaw E
  let _ := sphereAmbientLaw_probability E
  have hs := sphereAmbientLaw_ae_unit E
  have hb (i : Fin d) : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
  have hI (i : Fin d) : Integrable (fun z : E => ⟪b i,z⟫_ℝ^2) μ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [hs] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans_eq (by rw [hb,hz,mul_one])) 2).trans_eq (by norm_num)
  have he (i : Fin d) : (∫ z : E, ⟪b i,z⟫_ℝ^2 ∂μ) =
      ∫ z : E, ⟪x,z⟫_ℝ^2 ∂μ := sphere_inner_second_moment_eq E ((hb i).trans hx.symm)
  have hSum : (∑ i : Fin d, ∫ z : E, ⟪b i,z⟫_ℝ^2 ∂μ) = 1 := by
    rw [← integral_finsetSum _ (fun i _ => hI i)]
    have hQ : (fun z : E => ∑ i : Fin d, ⟪b i,z⟫_ℝ^2) =ᵐ[μ] fun _ => 1 := by
      filter_upwards [hs] with z hz
      rw [b.sum_sq_inner_right,hz,one_pow]
    rw [integral_congr_ae hQ]
    simp
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hSum
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos : 0 < d).ne'
  rw [← one_div]
  apply (eq_div_iff hd).mpr
  linarith only [hSum]

theorem sphere_product_inner_sq :
    (∫ p : E × E, ⟪p.1,p.2⟫_ℝ^2 ∂(sphereAmbientLaw E).prod (sphereAmbientLaw E)) =
      (Module.finrank ℝ E : ℝ)⁻¹ := by
  let μ := sphereAmbientLaw E
  let _ := sphereAmbientLaw_probability E
  have hunit := sphereAmbientLaw_ae_unit E
  have hi : Integrable (fun p : E × E => ⟪p.1,p.2⟫_ℝ^2) (μ.prod μ) := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hunit,
      measurePreserving_snd.quasiMeasurePreserving.ae hunit] with p hp hq
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _)
      ((abs_real_inner_le_norm _ _).trans_eq (by rw [hp,hq,mul_one])) 2).trans_eq (by norm_num)
  change (∫ p : E × E, ⟪p.1,p.2⟫_ℝ^2 ∂μ.prod μ) = _
  rw [integral_prod _ hi]
  have h : (fun x : E => ∫ y : E, ⟪x,y⟫_ℝ^2 ∂μ) =ᵐ[μ]
      fun _ => (Module.finrank ℝ E : ℝ)⁻¹ := by
    filter_upwards [hunit] with x hx
    exact sphere_inner_second_moment E hx
  rw [integral_congr_ae h]
  simp

theorem sphere_product_inner_symmetric :
    ((sphereAmbientLaw E).prod (sphereAmbientLaw E)).map
        (fun p : E × E => -⟪p.1,p.2⟫_ℝ) =
      ((sphereAmbientLaw E).prod (sphereAmbientLaw E)).map
        (fun p : E × E => ⟪p.1,p.2⟫_ℝ) := by
  let σ := sphereAmbientLaw E
  let _ := sphereAmbientLaw_probability E
  let Z : E × E → ℝ := fun p => ⟪p.1,p.2⟫_ℝ
  let T : E × E → E × E := Prod.map id (fun x : E => -x)
  have hneg : σ.map (fun x : E => -x) = σ := by
    unfold σ sphereAmbientLaw
    rw [Measure.map_map measurable_neg measurable_subtype_coe,
      show (fun x : E => -x) ∘ (Subtype.val : sphere (0:E) 1 → E) =
        Subtype.val ∘ antipodalSphere E from rfl,
      ← Measure.map_map measurable_subtype_coe (measurable_antipodalSphere E), sphereLaw_antipodal]
  have hT : (σ.prod σ).map T = σ.prod σ := by
    rw [show T = Prod.map id (fun x : E => -x) from rfl,
      ← Measure.map_prod_map σ σ measurable_id measurable_neg, Measure.map_id, hneg]
  have hZm : Measurable Z := by unfold Z; fun_prop
  have hTm : Measurable T := measurable_id.prodMap measurable_neg
  have he : (fun p => -Z p) = Z ∘ T := by
    funext p
    change -⟪p.1,p.2⟫_ℝ = ⟪p.1,-p.2⟫_ℝ
    rw [inner_neg_right]
  change (σ.prod σ).map (fun p => -Z p) = (σ.prod σ).map Z
  rw [he, ← Measure.map_map hZm hTm, hT]

/-- Apply the scalar paired tangent to the symmetric angular variable.
The scalar lemma is passed explicitly so this module does not depend on the
geometric scaling/margin module that proves it. -/
theorem sphere_product_sqrt_tangent (c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hscalar : ∀ x : ℝ, |x| ≤ 1 →
      (Real.sqrt (1+x)+Real.sqrt (1-x))/2 ≤ 1-x^2/8) :
    (∫ p : E × E, Real.sqrt (1+c*⟪p.1,p.2⟫_ℝ)
          ∂(sphereAmbientLaw E).prod (sphereAmbientLaw E)) ≤
      1-c^2/8*(Module.finrank ℝ E : ℝ)⁻¹ := by
  let μ := sphereAmbientLaw E
  let _ := sphereAmbientLaw_probability E
  let ν := μ.prod μ
  let Z : E × E → ℝ := fun p => ⟪p.1,p.2⟫_ℝ
  let P (p : E × E) := Real.sqrt (1+c*Z p)
  let M (p : E × E) := Real.sqrt (1-c*Z p)
  have hZa : ∀ᵐ p ∂ν, |Z p| ≤ 1 := by
    have hunit := sphereAmbientLaw_ae_unit E
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hunit,
      measurePreserving_snd.quasiMeasurePreserving.ae hunit] with p hp hq
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hp,hq,mul_one])
  have hCZ : ∀ᵐ p ∂ν, |c*Z p| ≤ 1 := by
    filter_upwards [hZa] with p hp
    rw [abs_mul,abs_of_nonneg hc₀]
    exact (mul_le_mul_of_nonneg_left hp hc₀).trans (by simpa using hc₁)
  have hP : Integrable P ν := by
    apply (integrable_const (Real.sqrt 2)).mono' (by unfold P Z; fun_prop)
    filter_upwards [hCZ] with p hp
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith [(abs_le.mp hp).2])
  have hM : Integrable M ν := by
    apply (integrable_const (Real.sqrt 2)).mono' (by unfold M Z; fun_prop)
    filter_upwards [hCZ] with p hp
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith [(abs_le.mp hp).1])
  have hz : Measurable Z := by unfold Z; fun_prop
  have hEq : (∫ p, M p ∂ν) = ∫ p, P p ∂ν := by
    have hh := congrArg (fun ρ : Measure ℝ => ∫ z, Real.sqrt (1+c*z) ∂ρ)
      (sphere_product_inner_symmetric E)
    change (∫ z, Real.sqrt (1+c*z) ∂ν.map (fun p => -Z p)) =
      ∫ z, Real.sqrt (1+c*z) ∂ν.map Z at hh
    have hz' : Measurable (fun p : E × E => -Z p) := hz.neg
    have hGc : Continuous (fun z : ℝ => Real.sqrt (1+c*z)) := by fun_prop
    rw [integral_map (f := fun z : ℝ => Real.sqrt (1+c*z)) hz'.aemeasurable hGc.aestronglyMeasurable,
      integral_map (f := fun z : ℝ => Real.sqrt (1+c*z)) hz.aemeasurable hGc.aestronglyMeasurable] at hh
    simpa only [M,P,mul_neg,sub_eq_add_neg] using hh
  have hZ2 : Integrable (fun p => Z p ^ 2) ν := by
    apply (integrable_const (1:ℝ)).mono' (by unfold Z; fun_prop)
    filter_upwards [hZa] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hp 2).trans_eq (by norm_num)
  have hUp : Integrable (fun p => 1-(c^2/8)*Z p^2) ν :=
    (integrable_const _).sub (hZ2.const_mul _)
  have hL : Integrable (fun p => (P p+M p)/2) ν := (hP.add hM).div_const 2
  have hh := integral_mono_ae hL hUp (by
    filter_upwards [hCZ] with p hp
    have h := hscalar (c*Z p) hp
    rw [mul_pow, show c^2*Z p^2/8 = c^2/8*Z p^2 by ring] at h
    exact h)
  simp only [integral_div, integral_add hP hM, hEq] at hh
  rw [integral_sub (integrable_const _) (hZ2.const_mul _), integral_const_mul,
    sphere_product_inner_sq E] at hh
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hh
  change (∫ p, P p ∂ν) ≤ _
  linarith only [hh]

#print axioms sphere_product_sqrt_tangent
#print axioms sphere_product_inner_symmetric
#print axioms sphere_product_inner_sq
#print axioms sphere_inner_second_moment
end DistanceVariancePolar
