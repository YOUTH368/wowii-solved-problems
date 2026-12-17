import D6HornerCutoff

open Set
open scoped BigOperators
noncomputable section
namespace Stein28Even

theorem hornerEval_pAdd (p q : List ℚ) (t : ℝ) :
    hornerEval (pAdd p q) t = hornerEval p t + hornerEval q t := by
  induction p generalizing q with
  | nil => simp [hornerEval,pAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [hornerEval,pAdd]
    | cons b q => simp only [pAdd,hornerEval,ih,Rat.cast_add]; ring

theorem hornerEval_pScale (p : List ℚ) (c : ℚ) (t : ℝ) :
    hornerEval (pScale p c) t = (c:ℝ)*hornerEval p t := by
  induction p with
  | nil => simp [pScale,hornerEval]
  | cons a p ih =>
    change (↑(c*a):ℝ)+t*hornerEval (pScale p c) t = _
    rw [Rat.cast_mul,ih,hornerEval]
    ring

theorem hornerEval_pMul (p q : List ℚ) (t : ℝ) :
    hornerEval (pMul p q) t = hornerEval p t * hornerEval q t := by
  induction p with
  | nil => simp [pMul,hornerEval]
  | cons a p ih =>
    rw [pMul,hornerEval_pAdd,hornerEval_pScale,hornerEval,ih,hornerEval]
    simp only [Rat.cast_zero,zero_add]
    ring

theorem hornerEval_append (p q : List ℚ) (t : ℝ) :
    hornerEval (p++q) t = hornerEval p t+t^p.length*hornerEval q t := by
  induction p with
  | nil => simp [hornerEval]
  | cons a p ih => simp only [List.cons_append,hornerEval,ih,List.length_cons,pow_succ]; ring

theorem hornerEval_zero_list {p : List ℚ}
    (h : p.all (fun c => c==0)=true) (t : ℝ) : hornerEval p t=0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    rw [hornerEval,h.1,ih h.2]
    simp

theorem hornerEval_mono6 (n : ℕ) (x : ℚ) (t : ℝ) :
    hornerEval (mono6 n x) t = (x:ℝ)*t^n := by
  unfold mono6
  rw [hornerEval_append,hornerEval_zero_list (by simp),List.length_replicate]
  simp [hornerEval,mul_comm]

def indexedScale (p : List ℚ) (k : ℕ) : List ℚ :=
  (p.zipIdx k).map fun (c,i) => c*(i:ℚ)

theorem indexedScale_cons (a : ℚ) (p : List ℚ) (k : ℕ) :
    indexedScale (a::p) k = (a*(k:ℚ))::indexedScale p (k+1) := by
  simp [indexedScale,List.zipIdx_cons]

theorem indexedScale_succ (p : List ℚ) (k : ℕ) :
    indexedScale p (k+1)=pAdd p (indexedScale p k) := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih =>
    rw [indexedScale_cons,indexedScale_cons,pAdd,ih]
    congr 1
    push_cast
    ring

theorem derivCoeffs_cons (a : ℚ) (p : List ℚ) : derivCoeffs (a::p)=indexedScale p 1 := by
  unfold derivCoeffs indexedScale
  rw [List.drop_succ_cons,List.drop_zero]
  induction p with
  | nil => rfl
  | cons a p ih =>
    -- the shifted index identity can be proved by a local induction starting at arbitrary offsets.
    have H (p : List ℚ) (k : ℕ) :
        ((p.zipIdx k).map fun (c,i) => c*((i:ℚ)+1)) =
          ((p.zipIdx (k+1)).map fun (c,i) => c*(i:ℚ)) := by
      induction p generalizing k with
      | nil => rfl
      | cons b p ih =>
        simp only [List.zipIdx_cons,List.map_cons,ih,Nat.cast_add,Nat.cast_one]
    exact H _ _

theorem hornerEval_deriv (p : List ℚ) (t : ℝ) :
    HasDerivAt (hornerEval p) (hornerEval (derivCoeffs p) t) t := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons a p ih =>
    have h := (hasDerivAt_const t (a:ℝ)).add ((hasDerivAt_id t).mul ih)
    convert h using 1 <;> try rfl
    cases p with
    | nil => simp [derivCoeffs,hornerEval]
    | cons b p =>
      rw [derivCoeffs_cons,derivCoeffs_cons,indexedScale_cons,indexedScale_succ,hornerEval,
        hornerEval_pAdd,hornerEval]
      push_cast
      simp only [id_eq]
      ring

theorem hornerEval_fTrunc_sixF (t : ℝ) : hornerEval fTrunc6 t=hornerEval sixF t := by
  rw [← List.take_append_drop 93 fTrunc6,hornerEval_append,six_polynomial_arithmetic.1,
    hornerEval_zero_list six_polynomial_arithmetic.2.1]
  ring

theorem hornerEval_nTrunc_deriv_drop (t : ℝ) :
    hornerEval (derivCoeffs nTrunc6) t = t^5*hornerEval ((derivCoeffs nTrunc6).drop 5) t := by
  calc
    _ = hornerEval ((derivCoeffs nTrunc6).take 5 ++ (derivCoeffs nTrunc6).drop 5) t := by
      rw [List.take_append_drop]
    _ = _ := by
      rw [hornerEval_append,hornerEval_zero_list six_polynomial_arithmetic.2.2,zero_add]
      have h : 5 ≤ (derivCoeffs nTrunc6).length := by decide +kernel
      rw [List.length_take,min_eq_left h]

theorem hornerEval_wTerm6 (j : ℕ) (t : ℝ) :
    hornerEval (wTerm6 j) t =
      (coeff6 j : ℝ)*(72/(6+2*(j:ℝ)))*
        ((1-t^13)/13-(t^(6+2*j)-t^13)/(7-2*(j:ℝ))) := by
  simp only [wTerm6,hornerEval_pAdd,hornerEval_mono6,Rat.cast_add,Rat.cast_sub,
    Rat.cast_mul,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,pow_zero,mul_one]
  ring

theorem hornerEval_wTrunc6 (t : ℝ) :
    hornerEval wTrunc6 t =
      ∑ j ∈ Finset.range 21, (coeff6 j : ℝ)*(72/(6+2*(j:ℝ)))*
        ((1-t^13)/13-(t^(6+2*j)-t^13)/(7-2*(j:ℝ))) := by
  have h (n : ℕ) : hornerEval ((List.range n).foldl (fun acc j => pAdd acc (wTerm6 j)) [0]) t =
      ∑ j ∈ Finset.range n, hornerEval (wTerm6 j) t := by
    induction n with
    | zero => simp [hornerEval]
    | succ n ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,hornerEval_pAdd,ih,
        Finset.sum_range_succ]
  rw [wTrunc6,h]
  exact Finset.sum_congr rfl fun j _ => hornerEval_wTerm6 j t

theorem hornerEval_nTrunc6 (t : ℝ) :
    hornerEval nTrunc6 t = (3/2)*(1-t^8)*(1-t^6)^3-(hornerEval wTrunc6 t)^2 := by
  simp only [nTrunc6,hornerEval_pAdd,hornerEval_pScale,hornerEval_pMul,hornerEval_mono6,
    hornerEval,Rat.cast_neg,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,mul_zero,add_zero]
  ring

theorem hornerEval_sixF_of_numerator_deriv {t a : ℝ} (ht : t ≠ 0)
    (hN : HasDerivAt (hornerEval nTrunc6) (t^5*a) t) :
    hornerEval sixF t = (1-t^6)*a+26*hornerEval nTrunc6 t := by
  have hD := (hornerEval_deriv nTrunc6 t).deriv.symm.trans hN.deriv
  rw [hornerEval_nTrunc_deriv_drop] at hD
  have hcoeff := mul_left_cancel₀ (pow_ne_zero 5 ht) hD
  rw [← hornerEval_fTrunc_sixF,fTrunc6,hornerEval_pAdd,hornerEval_pMul,hornerEval_pScale,hcoeff]
  simp only [hornerEval_pAdd,hornerEval,hornerEval_mono6,Rat.cast_one,add_zero,mul_zero,
    Rat.cast_neg,Rat.cast_ofNat]
  ring

#print axioms hornerEval_wTrunc6
#print axioms hornerEval_sixF_of_numerator_deriv
#print axioms hornerEval_deriv
#print axioms hornerEval_fTrunc_sixF
#print axioms hornerEval_nTrunc_deriv_drop
end Stein28Even
