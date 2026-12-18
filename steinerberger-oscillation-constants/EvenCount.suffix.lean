/- SPDX-License-Identifier: MIT -/
namespace Steinerberger26
open Set MeasureTheory
noncomputable section

/-- Under positive integer frequency dilation, every zero in a half-open
period gives one zero in each of the equal subperiods. -/
theorem periodic_zero_count_nat_dilate (d : ℝ → ℝ) (P : ℝ) (hP : 0 < P)
    (hdp : Function.Periodic d P) (k : ℕ) (hk : 0 < k) :
    Set.ncard {x : ℝ | x ∈ Ico 0 P ∧ d ((k:ℝ)*x) = 0} =
      k * Set.ncard {y : ℝ | y ∈ Ico 0 P ∧ d y = 0} := by
  let S := {y : ℝ | y ∈ Ico 0 P ∧ d y = 0}
  let F : ℕ × ℝ → ℝ := fun z => ((z.1:ℝ)*P + z.2)/(k:ℝ)
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hcell (j : ℕ) (y : ℝ) (hy : y ∈ Ico 0 P) :
      Int.floor (((j:ℝ)*P+y)/P) = (j:ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor
    · apply (le_div_iff₀ hP).mpr
      linarith [hy.1]
    · apply (div_lt_iff₀ hP).mpr
      nlinarith [hy.2]
  have hInj : Set.InjOn F ((Iio k) ×ˢ S) := by
    rintro ⟨i,y⟩ hi ⟨j,z⟩ hj e
    have hy : y ∈ Ico 0 P := hi.2.1
    have hz : z ∈ Ico 0 P := hj.2.1
    have hE : (i:ℝ)*P+y=(j:ℝ)*P+z := (div_left_inj' hkR.ne').mp e
    have hIJ : (i:ℤ) = (j:ℤ) := by
      rw [← hcell i y hy, ← hcell j z hz, hE]
    have hij : i=j := by exact_mod_cast hIJ
    subst j
    have hyz : y=z := by linarith
    subst z
    rfl
  have hS : {x : ℝ | x ∈ Ico 0 P ∧ d ((k:ℝ)*x) = 0} =
      F '' ((Iio k) ×ˢ S) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hx, hdx⟩
      let j : ℤ := Int.floor (((k:ℝ)*x)/P)
      let y : ℝ := (k:ℝ)*x-(j:ℝ)*P
      have hbase : 0 ≤ (k:ℝ)*x/P := div_nonneg (mul_nonneg hkR.le hx.1) hP.le
      have hj : 0 ≤ j := Int.floor_nonneg.mpr hbase
      have hjkR : (j:ℝ) < k := (Int.floor_le _).trans_lt (by
        apply (div_lt_iff₀ hP).mpr
        exact mul_lt_mul_of_pos_left hx.2 hkR)
      have hjk : j < (k:ℤ) := by exact_mod_cast hjkR
      have hJ : (j.toNat:ℤ)=j := Int.toNat_of_nonneg hj
      have hJr : (j.toNat:ℝ)=(j:ℝ) := by exact_mod_cast hJ
      have hjN : j.toNat < k := by
        exact_mod_cast (show (j.toNat:ℤ)<(k:ℤ) by rwa [hJ])
      have hy : y ∈ Ico 0 P := by
        refine ⟨?_,?_⟩
        · exact sub_nonneg.mpr ((le_div_iff₀ hP).mp (Int.floor_le _))
        · have hh := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (((k:ℝ)*x)/P))
          dsimp [j,y] at *
          linarith
      have hz : d y = 0 := by
        have hh := (hdp.zsmul j) y
        rw [zsmul_eq_mul,show y+(j:ℝ)*P = (k:ℝ)*x by dsimp [y]; ring,hdx] at hh
        exact hh.symm
      refine ⟨(j.toNat,y),⟨hjN,hy,hz⟩,?_⟩
      change (((j.toNat:ℝ)*P+y)/(k:ℝ))=x
      rw [hJr]
      apply (div_eq_iff hkR.ne').2
      dsimp [y]
      ring
    · rintro ⟨⟨j,y⟩,⟨hj,hy,hd⟩,rfl⟩
      have hjR : (j:ℝ)<k := by exact_mod_cast (show j<k from hj)
      change (((j:ℝ)*P+y)/(k:ℝ) ∈ Ico 0 P) ∧ d ((k:ℝ)*(((j:ℝ)*P+y)/(k:ℝ)))=0
      refine ⟨⟨div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hP.le) hy.1) hkR.le,
        (div_lt_iff₀ hkR).2 ?_⟩,?_⟩
      · have hj1 : (j:ℝ)+1 ≤ k := by
          exact_mod_cast (Nat.succ_le_of_lt (show j<k from hj))
        calc
          _ < (j:ℝ)*P+P := by linarith [hy.2]
          _ ≤ P*(k:ℝ) := by nlinarith [mul_le_mul_of_nonneg_right hj1 hP.le]
      · rw [mul_div_cancel₀ _ hkR.ne',add_comm]
        simpa only [nsmul_eq_mul, hd] using (hdp.nsmul j) y
  rw [hS,hInj.ncard_image, Set.ncard_prod]
  rw [show Iio k = (↑(Finset.range k) : Set ℕ) by ext n; simp,
    Set.ncard_coe_finset,Finset.card_range]

end
end Steinerberger26
namespace Steinerberger26
open Set MeasureTheory
noncomputable section

lemma periodic_integral_nat_dilate (F : ℝ → ℝ) (hF : Continuous F)
    (P : ℝ) (hp : Function.Periodic F P) (k : ℕ) (hk : 0 < k) :
    (∫ x in (0:ℝ)..P, F ((k:ℝ)*x)) = ∫ x in (0:ℝ)..P, F x := by
  have hi := hp.intervalIntegral_add_zsmul_eq (k:ℤ) 0 (fun x y => hF.intervalIntegrable x y)
  simp only [zero_add,zsmul_eq_mul,Int.cast_natCast] at hi
  have hkR : (k:ℝ)≠0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left F hkR,mul_zero,hi,
    smul_eq_mul,←mul_assoc,inv_mul_cancel₀ hkR,one_mul]

/-- Sharpness in the finite-derivative-exponent case with both the positive
period and the positive even count of critical points prescribed. -/
theorem periodic_holder_coefficient_optimal_even_count (p q C P : ℝ)
    (hp : 0 < p) (hq : 1 < q) (hP : 0 < P) (hC : 2/(p/Real.conjExponent q+1) < C)
    (k : ℕ) (hk : 0 < k) :
    let r := p/Real.conjExponent q
    ∃ (f d : ℝ → ℝ),
      Function.Periodic f P ∧ Continuous d ∧ (∀ x, HasDerivAt f (d x) x) ∧
      Set.ncard {x : ℝ | x ∈ Ico 0 P ∧ d x = 0} = 2*k ∧
      (∫ x in 0..P, |f x|^p) ^ (1/Real.conjExponent q) *
      (∫ x in 0..P, |d x|^q) ^ (1/q) <
        (2*(k:ℝ))*C*((∫ x in 0..P, |d x|)/(4*(k:ℝ)))^(r+1) := by
  dsimp only
  obtain ⟨f,d,u,v,huv,hfp,hd,hf,hcrit,hlt⟩ :=
    periodic_holder_coefficient_optimal_at_period p q C P hp hq hP hC
  let g (x : ℝ) := f ((k:ℝ)*x)
  let e (x : ℝ) := (k:ℝ) * d ((k:ℝ)*x)
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hdp : Function.Periodic d P := by
    intro x
    have hx : HasDerivAt (f ∘ fun y : ℝ => y + P) (d (x+P)*1) x :=
      (hf (x+P)).comp x ((hasDerivAt_id x).add_const P)
    have heq : (f ∘ fun y : ℝ => y+P) = f := funext hfp
    rw [heq,mul_one] at hx
    exact hx.deriv.symm.trans (hf x).deriv
  have hgp : Function.Periodic g P := fun x => by
    change f ((k:ℝ)*(x+P)) = _
    rw [mul_add]
    simpa only [g,nsmul_eq_mul] using ((hfp.nsmul k) ((k:ℝ)*x))
  have hgk (x : ℝ) : HasDerivAt g (e x) x := by
    change HasDerivAt (f ∘ fun y => (k:ℝ)*y) ((k:ℝ)*d ((k:ℝ)*x)) x
    rw [mul_comm (k:ℝ)]
    exact (hf _).comp x (hasDerivAt_const_mul (k:ℝ))
  have he : Continuous e := continuous_const.mul (hd.comp (continuous_const.mul continuous_id))
  have hcnt : Set.ncard {x : ℝ | x ∈ Ico 0 P ∧ e x=0} = 2*k := by
    simp only [e,mul_eq_zero,hkR.ne',false_or]
    rw [periodic_zero_count_nat_dilate d P hP hdp k hk,hcrit,Set.ncard_pair huv,Nat.mul_comm]
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hq0 : 0 ≤ q := by linarith
  have hV : (∫ x in 0..P, |e x|) = (k:ℝ) * ∫ x in 0..P, |d x| := by
    simp only [e,abs_mul,abs_of_pos hkR,intervalIntegral.integral_const_mul]
    rw [periodic_integral_nat_dilate (fun x => |d x|) hd.abs P
      (fun x => congrArg abs (hdp x)) k hk]
  have hI : (∫ x in 0..P, |g x|^p) = ∫ x in 0..P, |f x|^p :=
    periodic_integral_nat_dilate _ ((Real.continuous_rpow_const hp.le).comp hfc.abs) P
      (fun x => congrArg (fun t : ℝ => |t|^p) (hfp x)) k hk
  have hJ : (∫ x in 0..P, |e x|^q) = (k:ℝ)^q * ∫ x in 0..P, |d x|^q := by
    simp only [e,abs_mul,abs_of_pos hkR,Real.mul_rpow hkR.le (abs_nonneg _),
      intervalIntegral.integral_const_mul]
    rw [periodic_integral_nat_dilate (fun x => |d x|^q)
      ((Real.continuous_rpow_const hq0).comp hd.abs) P
      (fun x => congrArg (fun t : ℝ => |t|^q) (hdp x)) k hk]
  refine ⟨g,e,hgp,he,hgk,hcnt,?_⟩
  rw [hV,hI,hJ]
  have hj : 0 ≤ ∫ x in 0..P, |d x|^q :=
    intervalIntegral.integral_nonneg hP.le fun x _ => Real.rpow_nonneg (abs_nonneg _) _
  rw [Real.mul_rpow (Real.rpow_nonneg hkR.le _) hj, ←Real.rpow_mul hkR.le,
    mul_one_div_cancel (ne_of_gt (show 0<q by linarith)),Real.rpow_one]
  rw [show ∀ v : ℝ, (k:ℝ)*v/(4*(k:ℝ))=v/4 by intro v; field_simp]
  linarith only [mul_lt_mul_of_pos_left hlt hkR]

#print axioms periodic_zero_count_nat_dilate
#print axioms periodic_holder_coefficient_optimal_even_count

end
end Steinerberger26
