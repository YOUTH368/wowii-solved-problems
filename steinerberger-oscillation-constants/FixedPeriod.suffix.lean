/-- Sharpness for any prescribed positive period, including the unit circle. -/
theorem periodic_holder_coefficient_optimal_at_period (p q C P : ℝ) (hp : 0 < p) (hq : 1 < q)
    (hP : 0 < P) (hC : 2/(p/Real.conjExponent q+1) < C) :
    let r := p/Real.conjExponent q
    ∃ (f d : ℝ → ℝ) (u v : ℝ), u ≠ v ∧
      Function.Periodic f P ∧ Continuous d ∧ (∀ x, HasDerivAt f (d x) x) ∧
      {x : ℝ | x ∈ Ico 0 P ∧ d x = 0} = {u,v} ∧
      (∫ x in 0..P, |f x|^p) ^ (1/Real.conjExponent q) *
      (∫ x in 0..P, |d x|^q) ^ (1/q) <
        2*C*((∫ x in 0..P, |d x|)/4)^(r+1) := by
  dsimp only
  obtain ⟨T,f,d,u,v,hT,huv,hfp,hd,hf,hcrit,hlt⟩ :=
    periodic_holder_coefficient_optimal p q C hp hq hC
  let A := T/P
  let g (x : ℝ) := f (A*x)
  let k (x : ℝ) := A * d (A*x)
  have hA : 0 < A := div_pos hT hP
  have hAP : A*P=T := div_mul_cancel₀ T hP.ne'
  have hgp : Function.Periodic g P := fun x => by
    change f (A*(x+P)) = f (A*x)
    rw [mul_add, hAP, hfp]
  have hgk (x : ℝ) : HasDerivAt g (k x) x := by
    change HasDerivAt (f ∘ fun y => A*y) (A*d (A*x)) x
    rw [mul_comm A]
    exact (hf (A*x)).comp x (hasDerivAt_const_mul A)
  have hk : Continuous k := continuous_const.mul (hd.comp (continuous_const.mul continuous_id))
  have cx (F : ℝ → ℝ) : (∫ x in 0..P, F (A*x)) = A⁻¹ * ∫ x in 0..T, F x := by
    simpa only [mul_zero, hAP, smul_eq_mul] using
      (intervalIntegral.integral_comp_mul_left (a := 0) (b := P) F hA.ne')
  have hV : (∫ x in 0..P, |k x|) = ∫ x in 0..T, |d x| := by
    simp only [k, abs_mul, abs_of_pos hA, intervalIntegral.integral_const_mul]
    rw [cx (fun x => |d x|), ← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]
  have hI : (∫ x in 0..P, |g x|^p) = A⁻¹ * ∫ x in 0..T, |f x|^p := cx (fun x => |f x|^p)
  have hJ : (∫ x in 0..P, |k x|^q) = A^(q-1) * ∫ x in 0..T, |d x|^q := by
    simp only [k, abs_mul, abs_of_pos hA, Real.mul_rpow hA.le (abs_nonneg _),
      intervalIntegral.integral_const_mul]
    rw [cx (fun x => |d x|^q), ← mul_assoc, ← div_eq_mul_inv]
    rw [Real.rpow_sub hA, Real.rpow_one]
  have hkc : {x : ℝ | x ∈ Ico 0 P ∧ k x = 0} = {u/A,v/A} := by
    ext x
    change (x ∈ Ico 0 P ∧ k x = 0) ↔ x ∈ ({u/A,v/A} : Set ℝ)
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    have hh : (x ∈ Ico 0 P ∧ k x = 0) ↔
        (A*x ∈ Ico 0 T ∧ d (A*x)=0) := by
      simp only [k, mul_eq_zero, hA.ne', false_or, mem_Ico]
      rw [← hAP]
      constructor
      · exact fun h => ⟨⟨mul_nonneg hA.le h.1.1, mul_lt_mul_of_pos_left h.1.2 hA⟩, h.2⟩
      · refine fun h => ⟨⟨?_,lt_of_mul_lt_mul_left h.1.2 hA.le⟩,h.2⟩
        exact nonneg_of_mul_nonneg_right h.1.1 hA
    rw [hh, ← Set.mem_ofPred_eq (p := fun y => y ∈ Ico 0 T ∧ d y=0), hcrit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> rintro (h|h)
    · exact Or.inl ((eq_div_iff hA.ne').2 (by rw [mul_comm]; exact h))
    · exact Or.inr ((eq_div_iff hA.ne').2 (by rw [mul_comm]; exact h))
    · exact Or.inl (by rw [mul_comm]; exact (eq_div_iff hA.ne').1 h)
    · exact Or.inr (by rw [mul_comm]; exact (eq_div_iff hA.ne').1 h)
  refine ⟨g,k,u/A,v/A,fun h => huv (div_left_inj' hA.ne' |>.1 h), hgp,hk,hgk,hkc,?_⟩
  rw [hV,hI,hJ]
  have hi : 0 ≤ ∫ x in 0..T, |f x|^p :=
    intervalIntegral.integral_nonneg hT.le (fun x _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hj : 0 ≤ ∫ x in 0..T, |d x|^q :=
    intervalIntegral.integral_nonneg hT.le (fun x _ => Real.rpow_nonneg (abs_nonneg _) _)
  let Q := Real.conjExponent q
  have hqQ : q.HolderConjugate Q := Real.HolderConjugate.conjExponent hq
  have hQ : - (1/Q) + (q-1)*(1/q) = 0 := by
    rw [sub_mul, one_mul, mul_one_div_cancel hqQ.pos.ne']
    have hSum : 1-(1/q) = 1/Q := by simpa only [one_div] using hqQ.one_sub_inv
    linarith
  have H : (A⁻¹)^(1/Q) * (A^(q-1))^(1/q) = 1 := by
    rw [Real.inv_rpow hA.le, ← Real.rpow_neg hA.le, ← Real.rpow_mul hA.le,
      ← Real.rpow_add hA, hQ, Real.rpow_zero]
  rw [Real.mul_rpow (inv_nonneg.mpr hA.le) hi, Real.mul_rpow (Real.rpow_nonneg hA.le _) hj]
  change ((A⁻¹)^(1/Q) * _) * ((A^(q-1))^(1/q) * _) < _
  rw [mul_mul_mul_comm, H, one_mul]
  exact hlt

#print axioms periodic_holder_coefficient_optimal_at_period

end Steinerberger26
