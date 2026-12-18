  simp only [smoothTriangleDeriv, div_eq_zero_iff, mul_eq_zero, ha₀.ne', hd.ne', false_or, or_false]

theorem smoothTriangle_criticalSet (a : ℝ) (ha₀ : 0 < a) (ha₁ : a < 1) :
    {x : ℝ | x ∈ Ico 0 (2 * Real.pi) ∧ smoothTriangleDeriv a x = 0} = {0, Real.pi} := by
  ext x
  change (x ∈ Ico 0 (2 * Real.pi) ∧ smoothTriangleDeriv a x = 0) ↔ x ∈ ({0, Real.pi} : Set ℝ)
  rw [smoothTriangleDeriv_zero_iff _ _ ha₀ ha₁, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx,hz⟩
    by_cases h : x < Real.pi
    · exact Or.inl ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hx.1, Real.pi_pos]) h).mp hz)
    · right
      have h' : Real.sin (x-Real.pi) = 0 := by
        have H := Real.sin_add_pi (x-Real.pi)
        rw [sub_add_cancel, hz, eq_comm, neg_eq_zero] at H
        exact H
      have H := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hx.1, Real.pi_pos])
        (by linarith [hx.2])).mp h'
      linarith
  · rintro (rfl|rfl)
    · exact ⟨⟨le_rfl, by positivity⟩, Real.sin_zero⟩
    · exact ⟨⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, Real.sin_pi⟩

theorem smoothTriangle_variation (a : ℝ) (ha₀ : 0 < a) (ha₁ : a < 1) :
    (∫ x in 0..2 * Real.pi, |smoothTriangleDeriv a x|) = 4 * Real.arcsin a := by
  let f := smoothTriangle a
  let d := smoothTriangleDeriv a
  have h1 : (∫ x in 0..Real.pi, |d x|) = |f Real.pi-f 0| := by
    apply (arc f d 0 0 Real.pi Real.pi_pos.le (smoothTriangleDeriv_continuous a ha₀ ha₁)
      (fun x => smoothTriangle_hasDerivAt a x ha₀ ha₁) ?_).1
    left
    intro x hx
    exact div_nonneg (mul_nonneg ha₀.le (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le)) (Real.sqrt_nonneg _)
  have h2 : (∫ x in Real.pi..2*Real.pi, |d x|) = |f (2*Real.pi)-f Real.pi| := by
    apply (arc f d 0 Real.pi (2*Real.pi) (by linarith [Real.pi_pos])
      (smoothTriangleDeriv_continuous a ha₀ ha₁) (fun x => smoothTriangle_hasDerivAt a x ha₀ ha₁) ?_).1
    right
    intro x hx
    have hs : Real.sin x ≤ 0 := by
      rw [← sub_add_cancel x Real.pi, Real.sin_add_pi]
      exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2]))
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha₀.le hs) (Real.sqrt_nonneg _)
  have hd := (smoothTriangleDeriv_continuous a ha₀ ha₁).abs
  change (∫ x in 0..2*Real.pi, |d x|) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hd.intervalIntegrable 0 Real.pi)
    (hd.intervalIntegrable Real.pi (2*Real.pi)), h1, h2]
  have h₀ : f 0 = -Real.arcsin a := by simp [f, smoothTriangle, Real.arcsin_neg]
  have hπ : f Real.pi = Real.arcsin a := by simp [f, smoothTriangle]
  have h₂π : f (2*Real.pi) = f 0 := by
    simpa using smoothTriangle_periodic a 0
  rw [h₂π, h₀, hπ, abs_sub_comm (-Real.arcsin a), abs_of_nonneg (by
    have := Real.arcsin_nonneg.mpr ha₀.le
    linarith : 0 ≤ Real.arcsin a - -Real.arcsin a)]
  ring

open Filter Topology

private theorem triangle_moment (p : ℝ) (hp : 0 < p) :
    (∫ x in 0..2*Real.pi, |smoothTriangle 1 x|^p) =
      4 * (Real.pi/2)^(p+1)/(p+1) := by
  let R := Real.pi/2
  let F (x : ℝ) := |smoothTriangle 1 x|^p
  let H (x : ℝ) := |x|^p
  have hp0 := Real.pi_pos
  have hc : Continuous F := (Real.continuous_rpow_const hp.le).comp
    ((Real.continuous_arcsin.comp (continuous_const.mul Real.continuous_cos)).abs)
  have hh : Continuous H := (Real.continuous_rpow_const hp.le).comp continuous_abs
  have hshift : (∫ x in (0:ℝ)..Real.pi, F (x+Real.pi)) = ∫ x in Real.pi..2*Real.pi, F x := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, two_mul]
  have hs (x : ℝ) : F (x+Real.pi) = F x := by
    simp [F, smoothTriangle, Real.cos_add_pi, Real.arcsin_neg]
  have ht (x : ℝ) (hx : x ∈ Icc 0 Real.pi) : F x = H (x-R) := by
    have harg : -1 * Real.cos x = Real.sin (x-R) := by
      calc
        _ = -Real.sin (Real.pi/2-x) := by rw [Real.sin_pi_div_two_sub, neg_one_mul]
        _ = Real.sin (x-R) := by rw [← Real.sin_neg, show -(Real.pi/2-x)=x-R by dsimp [R]; ring]
    dsimp [F, H, smoothTriangle]
    rw [harg, Real.arcsin_sin (by dsimp [R]; linarith [hx.1])
      (by dsimp [R]; linarith [hx.2])]
  have h₁ : (∫ x in (0:ℝ)..Real.pi, F x) = ∫ x in (0:ℝ)..Real.pi, H (x-R) := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact ht x (by rwa [uIcc_of_le hp0.le] at hx)
  have h₂ : (∫ x in (0:ℝ)..Real.pi, H (x-R)) = ∫ x in -R..R, H x := by
    rw [intervalIntegral.integral_comp_sub_right, zero_sub, show Real.pi-R = R by dsimp [R]; ring]
  have h₃ : (∫ x in -R..(0:ℝ), H x) = ∫ x in (0:ℝ)..R, H x := by
    rw [← show (∫ x in (0:ℝ)..R, H (0-x)) = ∫ x in -R..(0:ℝ), H x by
      rw [intervalIntegral.integral_comp_sub_left, zero_sub, sub_zero] ]
    simp [H]
  have h₄ : (∫ x in (0:ℝ)..R, H x) = ∫ x in (0:ℝ)..R, x^p := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : 0 ≤ x := (uIcc_of_le (show 0 ≤ R by dsimp [R]; positivity) ▸ hx).1
    simp [H, abs_of_nonneg hx']
  change (∫ x in 0..2*Real.pi, F x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 Real.pi)
    (hc.intervalIntegrable Real.pi (2*Real.pi)), ← hshift]
  simp only [hs, h₁, h₂]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hh.intervalIntegrable (-R) 0)
    (hh.intervalIntegrable 0 R), h₃, h₄, integral_rpow (Or.inl (by linarith : -1 < p)),
    Real.zero_rpow (show p+1 ≠ 0 by linarith), sub_zero]
  dsimp [R]
  ring

theorem smoothTriangle_moment_tendsto (p : ℝ) (hp : 0 < p) :
    Tendsto (fun a => ∫ x in 0..2*Real.pi, |smoothTriangle a x|^p)
      (𝓝[<] (1:ℝ)) (𝓝 (4 * (Real.pi/2)^(p+1)/(p+1))) := by
  rw [← triangle_moment p hp]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => (Real.pi/2)^p) ?_ ?_ (continuous_const.intervalIntegrable _ _) ?_
  · exact Filter.Eventually.of_forall fun a =>
      ((Real.continuous_rpow_const hp.le).comp
        ((Real.continuous_arcsin.comp (continuous_const.mul Real.continuous_cos)).abs)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun a => Filter.Eventually.of_forall fun x _ => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      apply Real.rpow_le_rpow (abs_nonneg _) _ hp.le
      exact abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  · exact Filter.Eventually.of_forall fun x _ => by
      have hcont : Continuous (fun a : ℝ => |smoothTriangle a x|^p) :=
        (Real.continuous_rpow_const hp.le).comp
          ((Real.continuous_arcsin.comp (continuous_neg.mul continuous_const)).abs)
      exact hcont.continuousAt.continuousWithinAt

/-- The coefficient 2/(p+1) cannot be increased for the q=∞ inequality,
even restricted to C¹ periodic functions with exactly two critical points and M=1. -/
theorem periodic_sup_coefficient_optimal (p C : ℝ) (hp : 0 < p)
    (hC : 2/(p+1) < C) :
    ∃ (f d : ℝ → ℝ),
      Function.Periodic f (2*Real.pi) ∧ Continuous d ∧ (∀ x, HasDerivAt f (d x) x) ∧
      (∀ x, |d x| ≤ 1) ∧ {x : ℝ | x ∈ Ico 0 (2*Real.pi) ∧ d x = 0} = {0, Real.pi} ∧
      (∫ x in 0..2*Real.pi, |f x|^p) <
        2*C*((∫ x in 0..2*Real.pi, |d x|)/4)^(p+1) := by
  have hleft := smoothTriangle_moment_tendsto p hp
  have harc : Tendsto Real.arcsin (𝓝[<] (1:ℝ)) (𝓝 (Real.pi/2)) := by
    have H : Tendsto Real.arcsin (𝓝[<] (1:ℝ)) (𝓝 (Real.arcsin 1)) :=
      Real.continuous_arcsin.continuousAt.continuousWithinAt
    simpa only [Real.arcsin_one] using H
  have hright : Tendsto (fun a => 2*C*(Real.arcsin a)^(p+1))
      (𝓝[<] (1:ℝ)) (𝓝 (2*C*(Real.pi/2)^(p+1))) :=
    tendsto_const_nhds.mul (((Real.continuous_rpow_const (show 0 ≤ p+1 by linarith)).continuousAt).tendsto.comp harc)
  have hlim : 4 * (Real.pi/2)^(p+1)/(p+1) < 2*C*(Real.pi/2)^(p+1) := by
    have hP : 0 < (Real.pi/2)^(p+1) := Real.rpow_pos_of_pos (by positivity) _
    have hm := mul_lt_mul_of_pos_right hC (show 0 < 2*(Real.pi/2)^(p+1) by positivity)
    calc
      _ = (2/(p+1))*(2*(Real.pi/2)^(p+1)) := by ring
      _ < C*(2*(Real.pi/2)^(p+1)) := hm
      _ = _ := by ring
  have he := Filter.Tendsto.eventually_lt hleft hright hlim
  have h01 : ∀ᶠ a : ℝ in 𝓝[<] (1:ℝ), 0 < a ∧ a < 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ)<1)),
      self_mem_nhdsWithin (s := Iio (1:ℝ))] with a ha₀ ha₁
    exact ⟨ha₀,ha₁⟩
  obtain ⟨a, ⟨ha₀,ha₁⟩, ha⟩ := (h01.and he).exists
  refine ⟨smoothTriangle a, smoothTriangleDeriv a, smoothTriangle_periodic a,
    smoothTriangleDeriv_continuous a ha₀ ha₁, fun x => smoothTriangle_hasDerivAt a x ha₀ ha₁,
    fun x => smoothTriangleDeriv_bound a x ha₀ ha₁, smoothTriangle_criticalSet a ha₀ ha₁, ?_⟩
  rw [smoothTriangle_variation a ha₀ ha₁, show 4*Real.arcsin a/4 = Real.arcsin a by ring]
  exact ha

#print axioms periodic_sup_coefficient_optimal

private theorem interval_holder (f d : ℝ → ℝ) (a b c p q : ℝ)
    (hp : 0 < p) (hq : 1 < q) (hab : a ≤ b) (hf : Continuous f) (hd : Continuous d) :
    (∫ x in a..b, |f x-c|^(p / Real.conjExponent q) * |d x|) ≤
      (∫ x in a..b, |f x-c|^p) ^ (1 / Real.conjExponent q) *
      (∫ x in a..b, |d x|^q) ^ (1 / q) := by
  let Q := Real.conjExponent q
  let r := p / Q
  have hqQ : q.HolderConjugate Q := Real.HolderConjugate.conjExponent hq
  have hQ : 0 < Q := hqQ.symm.pos
  have hr : 0 < r := div_pos hp hQ
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    change (volume.restrict (Ioc a b)) Set.univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hmem (g : ℝ → ℝ) (hg : Continuous g) (s : ℝ) :
      MemLp g (ENNReal.ofReal s) μ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := g) (s := Icc a b) hg.continuousOn
    exact MemLp.of_bound hg.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => hC x (Ioc_subset_Icc_self hx))
  let g (x : ℝ) := |f x-c|^r
  have hg : Continuous g := (Real.continuous_rpow_const hr.le).comp
    ((hf.sub (continuous_const (y := c))).abs)
  have hh := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hqQ.symm
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg (f x-c)) r :
      0 ≤ᵐ[μ] g)
    (Filter.Eventually.of_forall fun x => abs_nonneg (d x) : 0 ≤ᵐ[μ] fun x => |d x|)
    (hmem g hg Q) (hmem _ hd.abs q)
  have hpow (x : ℝ) : g x ^ Q = |f x-c|^p := by
    dsimp [g]
    rw [← Real.rpow_mul (abs_nonneg (f x-c)), show r * Q = p by exact div_mul_cancel₀ p hQ.ne']
  simp only [hpow, μ, ← intervalIntegral.integral_of_le hab] at hh

  exact hh

/-- Finite derivative exponent on any supplied partition with weakly constant derivative sign. -/
theorem signed_partition_holder (f d : ℝ → ℝ) (a : ℕ → ℝ) (K : ℕ) (c p q : ℝ)
    (hp : 0 < p) (hq : 1 < q) (hK : K ≠ 0)
    (hd : Continuous d) (hf : ∀ x, HasDerivAt f (d x) x)
    (ha : Monotone a)
    (hs : ∀ i < K, (∀ x ∈ Ioo (a i) (a (i+1)), 0 ≤ d x) ∨
      (∀ x ∈ Ioo (a i) (a (i+1)), d x ≤ 0)) :
    let r := p / Real.conjExponent q
    (K : ℝ) * (2 * (((∫ x in a 0..a K, |d x|)/(K : ℝ))/2)^(r+1)/(r+1)) ≤
      (∫ x in a 0..a K, |f x-c|^p) ^ (1 / Real.conjExponent q) *
      (∫ x in a 0..a K, |d x|^q) ^ (1 / q) := by
  have hr : 0 < p / Real.conjExponent q :=
    div_pos hp (Real.HolderConjugate.conjExponent hq).symm.pos
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  exact (signed_partition_weighted f d a K c _ hr hK hd hf ha hs).trans
    (interval_holder f d (a 0) (a K) c p q hp hq (ha (Nat.zero_le K)) hfc hd)

/-- Infinite derivative exponent on any supplied partition with weakly constant derivative sign. -/
theorem signed_partition_sup (f d : ℝ → ℝ) (a : ℕ → ℝ) (K : ℕ) (c p M : ℝ)
    (hp : 0 < p) (hK : K ≠ 0)
    (hd : Continuous d) (hf : ∀ x, HasDerivAt f (d x) x) (ha : Monotone a)
    (hs : ∀ i < K, (∀ x ∈ Ioo (a i) (a (i+1)), 0 ≤ d x) ∨
      (∀ x ∈ Ioo (a i) (a (i+1)), d x ≤ 0))
    (hM : ∀ x ∈ Icc (a 0) (a K), |d x| ≤ M) :
    (K : ℝ) * (2 * (((∫ x in a 0..a K, |d x|)/(K : ℝ))/2)^(p+1)/(p+1)) ≤
      M * ∫ x in a 0..a K, |f x-c|^p := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hg : Continuous (fun x => |f x-c|^p) := (Real.continuous_rpow_const hp.le).comp
    ((hfc.sub (continuous_const (y := c))).abs)
  refine (signed_partition_weighted f d a K c p hp hK hd hf ha hs).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on (ha (Nat.zero_le K))
    ((hg.mul hd.abs).intervalIntegrable _ _) ((continuous_const.mul hg).intervalIntegrable _ _)
    (fun x hx => by
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM x hx) (Real.rpow_nonneg (abs_nonneg _) _))

#print axioms signed_partition_holder
#print axioms signed_partition_sup

/-- A positive continuous periodic clock gives a global order isomorphism and a differentiable inverse. -/
theorem periodic_positive_clock (w : ℝ → ℝ) (L m : ℝ) (hL : 0 < L) (hm : 0 < m)
    (hw : Continuous w) (hwL : Function.Periodic w L) (hwmin : ∀ x, m ≤ w x) :
    ∃ e : ℝ ≃o ℝ, ∃ T : ℝ, 0 < T ∧ e 0 = 0 ∧ e L = T ∧
      (∀ x, e (x+L) = e x + T) ∧ (∀ x, HasDerivAt e (w x) x) ∧
      (∀ y, HasDerivAt e.symm ((w (e.symm y))⁻¹) y) := by
  let t (x : ℝ) := ∫ u in 0..x, w u
  have ht (x : ℝ) : HasDerivAt t (w x) x :=
    intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable _ _)
      hw.aestronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt
  have htc : Continuous t := continuous_iff_continuousAt.mpr fun x => (ht x).continuousAt
  have hwp (x : ℝ) : 0 < w x := hm.trans_le (hwmin x)
  have htm : StrictMono t := strictMono_of_hasDerivAt_pos ht hwp
  have hzero : t 0 = 0 := intervalIntegral.integral_same
  have hle (a b : ℝ) (hab : a ≤ b) : (b-a)*m ≤ ∫ x in a..b, w x := by
    have H : (∫ _ in a..b, m) = (b-a)*m := by rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← H]
    exact intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable _ _)
      (hw.intervalIntegrable _ _) (fun x _ => hwmin x)
  have hsurj : Function.Surjective t := by
    intro y
    let b := (|y|+1)/m
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hbm : b*m = |y|+1 := by dsimp [b]; field_simp
    have h₁ : t (-b) ≤ y := by
      have H := hle (-b) 0 (by linarith)
      rw [intervalIntegral.integral_symm] at H
      change (0-(-b))*m ≤ -(t (-b)) at H
      rw [sub_neg_eq_add, zero_add, hbm] at H
      linarith [neg_abs_le y]
    have h₂ : y ≤ t b := by
      have H := hle 0 b hb
      change (b-0)*m ≤ t b at H
      rw [sub_zero, hbm] at H
      linarith [le_abs_self y]
    obtain ⟨x,hx⟩ := intermediate_value_Icc (show -b ≤ b by linarith)
      htc.continuousOn (show y ∈ Icc (t (-b)) (t b) from ⟨h₁,h₂⟩)
    exact ⟨x,hx.2⟩
  let e := htm.orderIsoOfSurjective t hsurj
  have he : (e : ℝ → ℝ) = t := StrictMono.coe_orderIsoOfSurjective _ _ _
  have hep (x : ℝ) : t (x+L)=t x+t L := by
    calc
      _ = t x + ∫ u in x..x+L, w u :=
        (intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable _ _)
          (hw.intervalIntegrable _ _)).symm
      _ = _ := by rw [hwL.intervalIntegral_add_eq x 0, zero_add]
  refine ⟨e,t L, hzero ▸ htm hL, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrFun he 0 ▸ hzero
  · exact congrFun he L
  · intro x
    change e.toFun (x+L) = e.toFun x + t L
    exact (congrFun he (x+L)).trans ((hep x).trans (congrArg (fun z => z+t L) (congrFun he x).symm))
  · simpa only [he] using ht
  · intro y
    apply HasDerivAt.of_local_left_inverse (f := e) e.symm.continuous.continuousAt
      (by rw [he]; exact ht _) (hwp _).ne'
    exact Filter.Eventually.of_forall e.apply_symm_apply

/-- Reparameterize a periodic C¹ function by a positive clock, changing the
two moment integrals by exact substitution while preserving total variation. -/
theorem periodic_clock_transform (f d w : ℝ → ℝ) (L m p q : ℝ) (hL : 0 < L) (hm : 0 < m)
    (hp : 0 < p) (hq : 0 < q)
    (hf : ∀ x, HasDerivAt f (d x) x) (hd : Continuous d) (hfL : Function.Periodic f L)
    (hw : Continuous w) (hwL : Function.Periodic w L) (hwmin : ∀ x, m ≤ w x) :
    ∃ (e : ℝ ≃o ℝ) (g v : ℝ → ℝ) (T : ℝ), 0 < T ∧
      Function.Periodic g T ∧ Continuous v ∧ (∀ x, HasDerivAt g (v x) x) ∧
      Set.image e {x : ℝ | x ∈ Ico 0 L ∧ d x = 0} =
        {x : ℝ | x ∈ Ico 0 T ∧ v x = 0} ∧
      (∫ x in 0..T, |v x|) = (∫ x in 0..L, |d x|) ∧
      (∫ x in 0..T, |g x|^p) = (∫ x in 0..L, |f x|^p * w x) ∧
      (∫ x in 0..T, |v x|^q) = (∫ x in 0..L, |d x/(w x)|^q * w x) := by
  obtain ⟨e,T,hT,he0,heL,hesh,he,hei⟩ := periodic_positive_clock w L m hL hm hw hwL hwmin
  let g (x : ℝ) := f (e.symm x)
  let v (x : ℝ) := d (e.symm x) / w (e.symm x)
  have hwp (x : ℝ) : 0 < w x := hm.trans_le (hwmin x)
  have hg (x : ℝ) : HasDerivAt g (v x) x := by
    change HasDerivAt (f ∘ e.symm) (d (e.symm x) / w (e.symm x)) x
    rw [div_eq_mul_inv]
    exact (hf (e.symm x)).comp x (hei x)
  have hvc : Continuous v := (hd.comp e.symm.continuous).div (hw.comp e.symm.continuous)
    (fun x => (hwp _).ne')
  have hgL : Function.Periodic g T := by
    intro x
    have hh : e.symm (x+T) = e.symm x + L := by
      apply e.injective
      rw [e.apply_symm_apply, hesh, e.apply_symm_apply]
    exact congrArg f hh |>.trans (hfL (e.symm x))
  have hzero (x : ℝ) : v (e x) = 0 ↔ d x = 0 := by
    simp [v, (hwp x).ne']
  have hcrit : Set.image e {x : ℝ | x ∈ Ico 0 L ∧ d x = 0} =
      {x : ℝ | x ∈ Ico 0 T ∧ v x = 0} := by
    ext x
    constructor
    · rintro ⟨y,⟨hy,hy0⟩,rfl⟩
      exact ⟨⟨by simpa only [he0] using e.monotone hy.1,
        by simpa only [heL] using e.strictMono hy.2⟩, (hzero y).2 hy0⟩
    · rintro ⟨hx,hx0⟩
      refine ⟨e.symm x, ⟨⟨?_,?_⟩, (hzero _).1 (by simpa using hx0)⟩, e.apply_symm_apply _⟩
      · have H := e.symm.monotone hx.1
        rwa [← he0, e.symm_apply_apply] at H
      · have H := e.symm.strictMono hx.2
        rwa [← heL, e.symm_apply_apply] at H
  have cv (F : ℝ → ℝ) (hF : Continuous F) :
      (∫ x in 0..T, F x) = ∫ x in 0..L, F (e x) * w x := by
    simpa only [he0, heL, Function.comp_apply] using
      (intervalIntegral.integral_comp_mul_deriv (a := 0) (b := L)
        (fun x _ => he x) hw.continuousOn hF).symm
  refine ⟨e,g,v,T,hT,hgL,hvc,hg,hcrit,?_,?_,?_⟩
  · rw [cv _ hvc.abs]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [v, e.symm_apply_apply, abs_div, abs_of_pos (hwp x), div_mul_cancel₀ _
      (hwp x).ne']
  · have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
    rw [cv (fun x => |g x|^p) ((Real.continuous_rpow_const hp.le).comp hgc.abs)]
    simp only [g, e.symm_apply_apply]
  · rw [cv (fun x => |v x|^q) ((Real.continuous_rpow_const hq.le).comp hvc.abs)]
    simp only [v, e.symm_apply_apply]

#print axioms periodic_clock_transform

private theorem smoothTriangle_abs_bound (a x : ℝ) :
    |smoothTriangle a x| ≤ Real.pi/2 :=
  abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩

private theorem smoothTriangle_abs_deriv_tendsto (x : ℝ) (hx : Real.sin x ≠ 0) :
    Tendsto (fun a => |smoothTriangleDeriv a x|) (𝓝[<] (1:ℝ)) (𝓝 1) := by
  have he : 1 - (-1 * Real.cos x)^2 = (Real.sin x)^2 := by
    nlinarith [Real.sin_sq_add_cos_sq x]
  have hden : Real.sqrt (1 - (-1 * Real.cos x)^2) ≠ 0 := by
    rw [he, Real.sqrt_sq_eq_abs]
    exact abs_ne_zero.mpr hx
  have hc : ContinuousAt (fun a : ℝ => smoothTriangleDeriv a x) 1 :=
    (continuous_id.mul continuous_const).continuousAt.div
      (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_neg.mul continuous_const).pow 2))).continuousAt
      hden
  have H : Tendsto (fun a => |smoothTriangleDeriv a x|) (𝓝[<] (1:ℝ))
      (𝓝 |smoothTriangleDeriv 1 x|) := hc.abs.continuousWithinAt
  have H' : |smoothTriangleDeriv 1 x| = 1 := by
    rw [smoothTriangleDeriv, he, one_mul, Real.sqrt_sq_eq_abs, abs_div,
      abs_abs, div_self (abs_ne_zero.mpr hx)]
  rwa [H'] at H

private theorem ae_sin_ne_zero : ∀ᵐ x : ℝ, Real.sin x ≠ 0 := by
  have hct : {x : ℝ | Real.sin x = 0}.Countable := by
    apply (Set.countable_range (fun k : ℤ => (k : ℝ) * Real.pi)).mono
    intro x hx
    obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hx
    exact ⟨k,hk⟩
  exact ae_iff.mpr (by simpa only [ne_eq, not_not] using hct.measure_zero (volume : Measure ℝ))

private theorem ae_a_near_one : ∀ᶠ a : ℝ in 𝓝[<] (1:ℝ), 0 < a ∧ a < 1 := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ)<1)),
    self_mem_nhdsWithin (s := Iio (1:ℝ))] with a ha₀ ha₁
  exact ⟨ha₀,ha₁⟩

private noncomputable def regularizedMomentA (p s a ε : ℝ) : ℝ :=
  ∫ x in 0..2*Real.pi, |smoothTriangle a x|^p / (|smoothTriangle a x|+ε)^s

private noncomputable def regularizedMomentB (q r a ε : ℝ) : ℝ :=
  ∫ x in 0..2*Real.pi, |smoothTriangleDeriv a x|^q * (|smoothTriangle a x|+ε)^r

private noncomputable def regularizedMomentBlim (r ε : ℝ) : ℝ :=
  ∫ x in 0..2*Real.pi, (|smoothTriangle 1 x|+ε)^r

private theorem momentA_tendsto_a (p s ε : ℝ) (hp : 0 < p) (hs : 0 < s) (he : 0 < ε) :
    Tendsto (fun a => regularizedMomentA p s a ε) (𝓝[<] (1:ℝ))
      (𝓝 (regularizedMomentA p s 1 ε)) := by
  let P := Real.pi/2
  have hFn (a : ℝ) : Continuous (fun x => |smoothTriangle a x|) :=
    (Real.continuous_arcsin.comp (continuous_const.mul Real.continuous_cos)).abs
  have hFa (x : ℝ) : Continuous (fun a => |smoothTriangle a x|) :=
    (Real.continuous_arcsin.comp (continuous_neg.mul continuous_const)).abs
  have hd (y : ℝ) : 0 < |y|+ε := lt_of_lt_of_le he (le_add_of_nonneg_left (abs_nonneg _))
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => P^p/ε^s) ?_ ?_ (continuous_const.intervalIntegrable _ _) ?_
  · exact Filter.Eventually.of_forall fun a =>
      (((Real.continuous_rpow_const hp.le).comp (hFn a)).div
        ((Real.continuous_rpow_const hs.le).comp ((hFn a).add continuous_const))
        (fun x => (Real.rpow_pos_of_pos (hd _) _).ne')).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun a => Filter.Eventually.of_forall fun x _ => by
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
         (Real.rpow_nonneg (hd _).le _))]
      exact div_le_div₀ (Real.rpow_nonneg (by dsimp [P]; positivity) _)
        (Real.rpow_le_rpow (abs_nonneg _) (smoothTriangle_abs_bound a x) hp.le)
        (Real.rpow_pos_of_pos he _) (Real.rpow_le_rpow he.le (le_add_of_nonneg_left (abs_nonneg _)) hs.le)
  · exact Filter.Eventually.of_forall fun x _ =>
      ((((Real.continuous_rpow_const hp.le).comp (hFa x)).div
        ((Real.continuous_rpow_const hs.le).comp ((hFa x).add continuous_const))
        (fun a => (Real.rpow_pos_of_pos (hd _) _).ne')).continuousAt).continuousWithinAt

private theorem momentB_tendsto_a (q r ε : ℝ) (hq : 0 < q) (hr : 0 < r) (he : 0 < ε) :
    Tendsto (fun a => regularizedMomentB q r a ε) (𝓝[<] (1:ℝ))
      (𝓝 (regularizedMomentBlim r ε)) := by
  let P := Real.pi/2
  have hFn (a : ℝ) : Continuous (fun x => |smoothTriangle a x|) :=
    (Real.continuous_arcsin.comp (continuous_const.mul Real.continuous_cos)).abs
  have hFa (x : ℝ) : Continuous (fun a => |smoothTriangle a x|) :=
    (Real.continuous_arcsin.comp (continuous_neg.mul continuous_const)).abs
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => (P+ε)^r) ?_ ?_ (continuous_const.intervalIntegrable _ _) ?_
  · filter_upwards [ae_a_near_one] with a ha
    exact (((Real.continuous_rpow_const hq.le).comp (smoothTriangleDeriv_continuous a ha.1 ha.2).abs).mul
      ((Real.continuous_rpow_const hr.le).comp ((hFn a).add continuous_const))).aestronglyMeasurable
  · filter_upwards [ae_a_near_one] with a ha
    exact Filter.Eventually.of_forall fun x _ => by
      have hx : 0 ≤ |smoothTriangle a x|+ε := by positivity
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg hx _))]
      refine (mul_le_of_le_one_left (Real.rpow_nonneg hx _) ?_).trans ?_
      · simpa using Real.rpow_le_rpow (abs_nonneg _) (smoothTriangleDeriv_bound a x ha.1 ha.2) hq.le
      · exact Real.rpow_le_rpow hx (add_le_add (smoothTriangle_abs_bound a x) le_rfl) hr.le
  · filter_upwards [ae_sin_ne_zero] with x hx _
    have h₁ := ((Real.continuous_rpow_const hq.le).continuousAt (x := (1:ℝ))).tendsto.comp
      (smoothTriangle_abs_deriv_tendsto x hx)
    have h₂ : Tendsto (fun a => (|smoothTriangle a x|+ε)^r) (𝓝[<] (1:ℝ))
        (𝓝 ((|smoothTriangle 1 x|+ε)^r)) :=
      (((Real.continuous_rpow_const hr.le).comp ((hFa x).add continuous_const)).continuousAt).continuousWithinAt
    simpa only [Function.comp_apply, Real.one_rpow, one_mul] using h₁.mul h₂

private theorem ae_epsilon_small : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < 1 := by
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with ε he₀ he₁
  exact ⟨he₀,he₁⟩

private theorem momentA_tendsto_eps (p s r : ℝ) (hp : 0 < p) (hs : 0 < s)
    (hr : 0 < r) (hps : p-s = r) :
    Tendsto (regularizedMomentA p s 1) (𝓝[>] (0:ℝ)) (𝓝 (4*(Real.pi/2)^(r+1)/(r+1))) := by
  let P := Real.pi/2
  let F (x : ℝ) := |smoothTriangle 1 x|
  have hF : Continuous F :=
    (Real.continuous_arcsin.comp (continuous_const.mul Real.continuous_cos)).abs
  have hF₀ (x : ℝ) : 0 ≤ F x := abs_nonneg _
  rw [← triangle_moment r hr]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => P^r) ?_ ?_ (continuous_const.intervalIntegrable _ _) ?_
  · filter_upwards [ae_epsilon_small] with ε he
    exact (((Real.continuous_rpow_const hp.le).comp hF).div
      ((Real.continuous_rpow_const hs.le).comp (hF.add continuous_const))
      (fun x => (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (hF₀ _) he.1) _).ne')).aestronglyMeasurable
  · filter_upwards [ae_epsilon_small] with ε he
    exact Filter.Eventually.of_forall fun x _ => by
      change ‖F x ^ p / (F x+ε)^s‖ ≤ P^r
      have hpos := add_pos_of_nonneg_of_pos (hF₀ x) he.1
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (hF₀ _) _)
        (Real.rpow_nonneg hpos.le _))]
      by_cases hf : F x = 0
      · rw [hf, Real.zero_rpow hp.ne', zero_div]
        exact Real.rpow_nonneg (by dsimp [P]; positivity) _
      · have hfp := lt_of_le_of_ne (hF₀ x) (Ne.symm hf)
        calc
          _ ≤ F x ^ p / F x ^ s := div_le_div_of_nonneg_left (Real.rpow_nonneg hfp.le _)
              (Real.rpow_pos_of_pos hfp _) (Real.rpow_le_rpow hfp.le (le_add_of_nonneg_right he.1.le) hs.le)
          _ = F x ^ r := by rw [← Real.rpow_sub hfp, hps]
          _ ≤ _ := Real.rpow_le_rpow hfp.le (smoothTriangle_abs_bound 1 x) hr.le
  · exact Filter.Eventually.of_forall fun x _ => by
      change Tendsto (fun ε => F x ^ p / (F x+ε)^s) _ (𝓝 (F x ^ r))
      by_cases hf : F x = 0
      · simp only [hf, Real.zero_rpow hp.ne', Real.zero_rpow hr.ne', zero_div]
        exact tendsto_const_nhds
      · have hfp := lt_of_le_of_ne (hF₀ x) (Ne.symm hf)
        have H : ContinuousAt (fun ε : ℝ => F x ^ p / (F x+ε)^s) 0 :=
          continuous_const.continuousAt.div
            ((Real.continuous_rpow_const hs.le).comp (continuous_const.add continuous_id)).continuousAt
            (by simpa only [add_zero] using (Real.rpow_pos_of_pos hfp s).ne')
        have H' : Tendsto (fun ε => F x ^ p / (F x+ε)^s) (𝓝[>] (0:ℝ))
            (𝓝 (F x ^ p / (F x+0)^s)) := H.continuousWithinAt
        simpa only [add_zero, ← Real.rpow_sub hfp, hps] using H'

private theorem momentB_tendsto_eps (r : ℝ) (hr : 0 < r) :
    Tendsto (regularizedMomentBlim r) (𝓝[>] (0:ℝ)) (𝓝 (4*(Real.pi/2)^(r+1)/(r+1))) := by
  let P := Real.pi/2
  let F (x : ℝ) := |smoothTriangle 1 x|
  have hF : Continuous F :=
    (Real.continuous_arcsin.comp (continuous_const.mul Real.continuous_cos)).abs
  rw [← triangle_moment r hr]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => (P+1)^r) ?_ ?_ (continuous_const.intervalIntegrable _ _) ?_
  · exact Filter.Eventually.of_forall fun ε =>
      ((Real.continuous_rpow_const hr.le).comp (hF.add continuous_const)).aestronglyMeasurable
  · filter_upwards [ae_epsilon_small] with ε he
    exact Filter.Eventually.of_forall fun x _ => by
      change ‖(F x+ε)^r‖ ≤ (P+1)^r
      have hn : 0 ≤ F x+ε := add_nonneg (abs_nonneg _) he.1.le
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hn _)]
      exact Real.rpow_le_rpow hn (add_le_add (smoothTriangle_abs_bound 1 x) he.2.le) hr.le
  · exact Filter.Eventually.of_forall fun x _ => by
      have hh : ContinuousAt (fun ε : ℝ => (F x+ε)^r) 0 :=
        ((Real.continuous_rpow_const hr.le).comp (continuous_const.add continuous_id)).continuousAt
      have hh' : Tendsto (fun ε : ℝ => (F x+ε)^r) (𝓝[>] (0:ℝ)) (𝓝 ((F x+0)^r)) :=
        hh.continuousWithinAt
      simpa only [add_zero] using hh'

/-- Realize the two regularized moments by a C¹ periodic time change, preserving
two and only two critical points and the total variation. -/
private theorem realize_regularized_moments (p q s r a ε : ℝ)
    (hp : 0 < p) (hq : 1 < q) (hs : 0 < s) (hr : r = s * (q-1))
    (ha₀ : 0 < a) (ha₁ : a < 1) (he : 0 < ε) :
    ∃ (T : ℝ) (f d : ℝ → ℝ) (u v : ℝ), 0 < T ∧ u ≠ v ∧
      Function.Periodic f T ∧ Continuous d ∧ (∀ x, HasDerivAt f (d x) x) ∧
      {x : ℝ | x ∈ Ico 0 T ∧ d x = 0} = {u,v} ∧
      (∫ x in 0..T, |d x|) = 4*Real.arcsin a ∧
      (∫ x in 0..T, |f x|^p) = regularizedMomentA p s a ε ∧
      (∫ x in 0..T, |d x|^q) = regularizedMomentB q r a ε := by
  let X (x : ℝ) := |smoothTriangle a x|+ε
  let w (x : ℝ) := (X x ^ s)⁻¹
  let P := Real.pi/2+ε
  have hP : 0 < P := by dsimp [P]; positivity
  have hX (x : ℝ) : 0 < X x := by dsimp [X]; positivity
  have hXc : Continuous X :=
    ((Real.continuous_arcsin.comp (continuous_const.mul Real.continuous_cos)).abs).add continuous_const
  have hw : Continuous w := ((Real.continuous_rpow_const hs.le).comp hXc).inv₀
    (fun x => (Real.rpow_pos_of_pos (hX x) _).ne')
  have hwL : Function.Periodic w (2*Real.pi) := fun x =>
    congrArg (fun y : ℝ => ((|y|+ε)^s)⁻¹) (smoothTriangle_periodic a x)
  have hwmin (x : ℝ) : (P^s)⁻¹ ≤ w x :=
    inv_anti₀ (Real.rpow_pos_of_pos (hX x) _) (Real.rpow_le_rpow (hX x).le
      (add_le_add (smoothTriangle_abs_bound a x) le_rfl) hs.le)
  have hwp (x : ℝ) : 0 < w x := inv_pos.mpr (Real.rpow_pos_of_pos (hX x) _)
  obtain ⟨e,f,d,T,hT,hfp,hd,hf,hcrit,hV,hA,hB⟩ := periodic_clock_transform
    (smoothTriangle a) (smoothTriangleDeriv a) w (2*Real.pi) (P^s)⁻¹ p q
    (by positivity) (inv_pos.mpr (Real.rpow_pos_of_pos hP _)) hp (by linarith)
    (fun x => smoothTriangle_hasDerivAt a x ha₀ ha₁) (smoothTriangleDeriv_continuous a ha₀ ha₁)
    (smoothTriangle_periodic a) hw hwL hwmin
  refine ⟨T,f,d,e 0,e Real.pi,hT,fun h => Real.pi_ne_zero (e.injective h).symm,
    hfp,hd,hf,?_,hV.trans (smoothTriangle_variation a ha₀ ha₁),?_,?_⟩
  · rw [← hcrit, smoothTriangle_criticalSet a ha₀ ha₁, Set.image_insert_eq, Set.image_singleton]
  · rw [hA]
    simp only [regularizedMomentA, w, X, div_eq_mul_inv]
  · rw [hB]
    unfold regularizedMomentB
    apply intervalIntegral.integral_congr
    intro x _
    change |smoothTriangleDeriv a x / w x|^q * w x = |smoothTriangleDeriv a x|^q * X x^r
    rw [abs_div, abs_of_pos (hwp x), Real.div_rpow (abs_nonneg _) (hwp x).le]
    calc
      _ = |smoothTriangleDeriv a x|^q * (w x/(w x)^q) := by ring
      _ = |smoothTriangleDeriv a x|^q * (w x)^(1-q) := by
        rw [Real.rpow_sub (hwp x), Real.rpow_one]
      _ = _ := by
        rw [show w x = X x ^ (-s) by rw [Real.rpow_neg (hX x).le],
          ← Real.rpow_mul (hX x).le, show -s * (1-q) = r by rw [hr]; ring]

/-- The finite-q coefficient cannot be increased for C¹ periodic functions,
already with two critical points per period. -/
theorem periodic_holder_coefficient_optimal (p q C : ℝ) (hp : 0 < p) (hq : 1 < q)
    (hC : 2/(p/Real.conjExponent q+1) < C) :
    let r := p/Real.conjExponent q
    ∃ (T : ℝ) (f d : ℝ → ℝ) (u v : ℝ), 0 < T ∧ u ≠ v ∧
      Function.Periodic f T ∧ Continuous d ∧ (∀ x, HasDerivAt f (d x) x) ∧
      {x : ℝ | x ∈ Ico 0 T ∧ d x = 0} = {u,v} ∧
      (∫ x in 0..T, |f x|^p) ^ (1/Real.conjExponent q) *
      (∫ x in 0..T, |d x|^q) ^ (1/q) <
        2*C*((∫ x in 0..T, |d x|)/4)^(r+1) := by
  dsimp only
  let Q := Real.conjExponent q
  let r := p/Q
  let s := p/q
  let D : ℝ := 4*(Real.pi/2)^(r+1)/(r+1)
  let H : ℝ := 2*C*(Real.pi/2)^(r+1)
  have hqQ : q.HolderConjugate Q := Real.HolderConjugate.conjExponent hq
  have hr : 0 < r := div_pos hp hqQ.symm.pos
  have hs : 0 < s := div_pos hp hqQ.pos
  have hsum : 1/Q+1/q=1 := by simpa only [one_div] using hqQ.symm.inv_add_inv_eq_one
  have hps : p-s = r := by
    change p-p/q = p/Q
    rw [show p-p/q = p*(1-1/q) by ring, show 1-1/q=1/Q by linarith]
    ring
  have hrs : r = s*(q-1) := by
    have hx : s*q=p := div_mul_cancel₀ p hqQ.pos.ne'
    rw [mul_sub,mul_one,hx,hps]
  have hD : 0 < D := by dsimp [D]; positivity
  have hDH : D < H := by
    have hm := mul_lt_mul_of_pos_right hC (show 0 < 2*(Real.pi/2)^(r+1) by positivity)
    calc
      _ = (2/(r+1))*(2*(Real.pi/2)^(r+1)) := by dsimp [D]; ring
      _ < C*(2*(Real.pi/2)^(r+1)) := hm
      _ = _ := by dsimp [H]; ring
  have hpower : D^(1/Q) * D^(1/q) = D := by
    rw [← Real.rpow_add hD, hsum, Real.rpow_one]
  have hε := (((Real.continuous_rpow_const hqQ.symm.one_div_nonneg).continuousAt).tendsto.comp
    (momentA_tendsto_eps p s r hp hs hr hps)).mul
    (((Real.continuous_rpow_const hqQ.one_div_nonneg).continuousAt).tendsto.comp (momentB_tendsto_eps r hr))
  have hε' : Tendsto (fun ε => regularizedMomentA p s 1 ε^(1/Q) *
        regularizedMomentBlim r ε^(1/q)) (𝓝[>] (0:ℝ)) (𝓝 D) := by
    change Tendsto (fun ε => regularizedMomentA p s 1 ε^(1/Q) *
        regularizedMomentBlim r ε^(1/q)) (𝓝[>] (0:ℝ)) (𝓝 (D^(1/Q) * D^(1/q))) at hε
    rwa [hpower] at hε
  obtain ⟨ε,⟨he,_⟩,helt⟩ := (ae_epsilon_small.and
    (Filter.Tendsto.eventually_lt hε' (tendsto_const_nhds (x := H)) hDH)).exists
  have ha := (((Real.continuous_rpow_const hqQ.symm.one_div_nonneg).continuousAt).tendsto.comp
    (momentA_tendsto_a p s ε hp hs he)).mul
    (((Real.continuous_rpow_const hqQ.one_div_nonneg).continuousAt).tendsto.comp (momentB_tendsto_a q r ε hqQ.pos hr he))
  have harc : Tendsto Real.arcsin (𝓝[<] (1:ℝ)) (𝓝 (Real.pi/2)) := by
    have h' : Tendsto Real.arcsin (𝓝[<] (1:ℝ)) (𝓝 (Real.arcsin 1)) :=
      Real.continuous_arcsin.continuousAt.continuousWithinAt
    simpa only [Real.arcsin_one] using h'
  have hb : Tendsto (fun a => 2*C*(Real.arcsin a)^(r+1)) (𝓝[<] (1:ℝ)) (𝓝 H) :=
    tendsto_const_nhds.mul (((Real.continuous_rpow_const (show 0 ≤ r+1 by linarith)).continuousAt).tendsto.comp harc)
  obtain ⟨a,⟨ha₀,ha₁⟩,habt⟩ := (ae_a_near_one.and (Filter.Tendsto.eventually_lt ha hb helt)).exists
  obtain ⟨T,f,d,u,v,hT,huv,hfp,hd,hf,hcrit,hV,hA,hB⟩ :=
    realize_regularized_moments p q s r a ε hp hq hs hrs ha₀ ha₁ he
  refine ⟨T,f,d,u,v,hT,huv,hfp,hd,hf,hcrit,?_⟩
  rw [hA,hB,hV,show 4*Real.arcsin a/4 = Real.arcsin a by ring]
  exact habt

#print axioms periodic_holder_coefficient_optimal

end Steinerberger26
