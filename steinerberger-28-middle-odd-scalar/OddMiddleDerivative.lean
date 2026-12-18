import OddMiddleWrappers
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
namespace MiddleZ.Odd
open Set
set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem qev_add (p q : List Rat) (x : ℝ) : qev (ratAdd p q) x = qev p x + qev q x := by
  induction p generalizing q with
  | nil => simp [ratAdd,qev]
  | cons a p ih =>
    cases q with
    | nil => simp [ratAdd,qev]
    | cons b q => simp only [ratAdd,qev,Rat.cast_add,ih]; ring

theorem qev_sc (p : List Rat) (a : Rat) (x : ℝ) : qev (ratScale p a) x = (a:ℝ)*qev p x := by
  induction p with
  | nil => simp [ratScale,qev]
  | cons c cs ih =>
    simp only [ratScale,List.map_cons,qev,Rat.cast_mul]
    change (a:ℝ)*(c:ℝ) + x*qev (ratScale cs a) x = _
    rw [ih]
    ring

theorem qev_mul (p q : List Rat) (x : ℝ) : qev (ratMul p q) x = qev p x*qev q x := by
  induction p with
  | nil => simp [ratMul,qev]
  | cons c cs ih =>
    simp only [ratMul,qev_add,qev_sc,qev,ih,Rat.cast_zero]
    ring

theorem qev_mono (n : Nat) (a : Rat) (x : ℝ) : qev (ratMono n a) x = (a:ℝ)*x^n := by
  induction n with
  | zero => simp [ratMono,qev]
  | succ n ih =>
    simp only [ratMono,List.replicate_succ,List.cons_append,qev,Rat.cast_zero,zero_add] at ih ⊢
    rw [ih,pow_succ]
    ring

def ratWeight (p : List Rat) (n : Nat) : List Rat :=
  (p.zipIdx n).map fun (x,k) => (k:Rat)*x

theorem ratWeight_succ (p : List Rat) (n : Nat) : ratWeight p (n+1) = ratAdd p (ratWeight p n) := by
  induction p generalizing n with
  | nil => rfl
  | cons c cs ih =>
    change ((↑(n+1):Rat)*c)::ratWeight cs (n+1+1) =
      (c+(n:Rat)*c)::ratAdd cs (ratWeight cs (n+1))
    rw [ih]
    congr 1
    push_cast
    ring

theorem ratWeight_succ_zip (p : List Rat) (n : Nat) :
    ratWeight p (n+1) = (p.zipIdx n).map fun (x,k) => (k+1 : Nat) * x := by
  induction p generalizing n with
  | nil => rfl
  | cons c cs ih =>
    change ((↑(n+1):Rat)*c)::ratWeight cs (n+1+1) =
      ((↑(n+1):Rat)*c)::((cs.zipIdx (n+1)).map fun (x,k) => (k+1 : Nat) * x)
    rw [ih]

theorem ratDerv_cons (c : Rat) (p : List Rat) : ratDerv (c::p) = ratWeight p 1 := by
  simpa only [ratDerv,List.tail_cons,Nat.zero_add] using (ratWeight_succ_zip p 0).symm

theorem qev_derv_cons (c : Rat) (cs : List Rat) (t : ℝ) :
    qev (ratDerv (c::cs)) t = qev cs t+t*qev (ratDerv cs) t := by
  cases cs with
  | nil => simp [ratDerv,qev]
  | cons d ds =>
    rw [ratDerv_cons,ratDerv_cons]
    change ((↑((1:Rat)*d):ℝ))+t*qev (ratWeight ds 2) t =
         ((d:ℝ)+t*qev ds t)+t*qev (ratWeight ds 1) t
    rw [show (2:Nat) = 1+1 from rfl,ratWeight_succ,qev_add]
    simp
    ring

theorem qev_derv (p : List Rat) (t : ℝ) : HasDerivAt (qev p) (qev (ratDerv p) t) t := by
  induction p with
  | nil => simpa [ratDerv,qev] using (hasDerivAt_const t (0:ℝ))
  | cons c cs ih =>
    have H' : HasDerivAt (fun x : ℝ => x*qev cs x) (1*qev cs t+t*qev (ratDerv cs) t) t :=
      (hasDerivAt_id t).mul ih
    have H := H'.const_add (c:ℝ)
    change HasDerivAt (fun x : ℝ => (c:ℝ)+x*qev cs x) (qev (ratDerv (c::cs)) t) t
    simpa only [qev_derv_cons,one_mul] using H

theorem qev_drop_factor (p : List Rat) (n : Nat) (t : ℝ)
    (h : (p.take n).all (· == 0) = true) :
    qev p t = t^n*qev (p.drop n) t := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    cases p with
    | nil => simp [qev]
    | cons c cs =>
      simp only [List.take_succ_cons,List.all_cons,Bool.and_eq_true] at h
      have hc : c=0 := by simpa using h.1
      simp only [qev,List.drop_succ_cons,hc,Rat.cast_zero,zero_add,pow_succ,ih cs h.2]
      ring

theorem fExact_factor (d : ℕ) (p : List Int) (D : Int) (h : exactOddRow d p D) (t : ℝ) :
    t^(d-1)*qev (fExact d) t =
      (1-t^d)*qev (ratDerv (nExact d)) t+(4*(d:ℝ)+2)*t^(d-1)*qev (nExact d) t := by
  have hsplit := qev_drop_factor (ratDerv (nExact d)) (d-1) t h.2.2
  simp only [fExact,qev_add,qev_sc,qev_mul,qev_mono,Rat.cast_add,Rat.cast_ofNat,Rat.cast_mul,
    Rat.cast_natCast,Rat.cast_neg,Rat.cast_one,qev,mul_zero,add_zero,neg_one_mul]
  rw [hsplit]
  ring

noncomputable def objective (d : Nat) (t : ℝ) : ℝ :=
  qev (nExact d) t * (1-t^d)^(-(4:ℝ)-2/d)

theorem objective_hasDerivAt (d : Nat) (hd : 0<d) (p : List Int) (D : Int)
    (h : exactOddRow d p D) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (objective d) ((1-t^d)^(-(5:ℝ)-2/d) * (t^(d-1)*qev (fExact d) t)) t := by
  have hd' : (d:ℝ) ≠ 0 := by positivity
  have hQ : 0 < 1-t^d := by
    have hh := pow_lt_pow_left₀ ht.2 ht.1.le hd.ne'
    rw [one_pow] at hh
    exact sub_pos.mpr hh
  have hA : HasDerivAt (fun x : ℝ => 1-x^d) (-(d:ℝ)*t^(d-1)) t := by
    convert (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow d) using 1 <;> try rfl
    simp only [id_eq]
    ring
  let a : ℝ := -4-2/d
  have hPow := (Real.hasDerivAt_rpow_const (x:=1-t^d) (p:=a) (Or.inl hQ.ne')).comp t hA
  have hfac : (1-t^d)^a = (1-t^d)^(a-1)*(1-t^d) := by
    calc
      _ = (1-t^d)^(a-1+1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hQ,Real.rpow_one]
  have H := (qev_derv (nExact d) t).mul hPow
  change HasDerivAt (objective d)
    (qev (ratDerv (nExact d)) t*(1-t^d)^a +
      qev (nExact d) t*(a*(1-t^d)^(a-1)*(-(d:ℝ)*t^(d-1)))) t at H
  rw [hfac] at H
  rw [fExact_factor d p D h t,show (-(5:ℝ)-2/d)=a-1 by dsimp [a]; ring]
  have hc : a * (-(d:ℝ)) = 4*(d:ℝ)+2 := by dsimp [a]; field_simp; ring
  convert H using 1
  calc
    _ = (1-t^d)^(a-1)*((1-t^d)*qev (ratDerv (nExact d)) t+
      (a*(-(d:ℝ)))*t^(d-1)*qev (nExact d) t) := by rw [hc]
    _ = _ := by ring

theorem objective_stationary (d : Nat) (hd : 0<d) (p : List Int) (D : Int)
    (h : exactOddRow d p D) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    deriv (objective d) t = 0 ↔ qev (fExact d) t = 0 := by
  rw [(objective_hasDerivAt d hd p D h t ht).deriv]
  have hQ : 0 < 1-t^d := by
    have hh := pow_lt_pow_left₀ ht.2 ht.1.le hd.ne'
    rw [one_pow] at hh
    exact sub_pos.mpr hh
  simp only [mul_eq_zero,(Real.rpow_pos_of_pos hQ _).ne',(pow_pos ht.1 (d-1)).ne',false_or]
theorem objective_unique_stationary (d : Nat) (hd : 0<d) (p : List Int) (D : Int)
    (h : exactOddRow d p D)
    (hr : ∃! t : ℝ, t ∈ Ioo 0 1 ∧ qev (fExact d) t = 0) :
    ∃! t : ℝ, t ∈ Ioo 0 1 ∧ deriv (objective d) t = 0 := by
  obtain ⟨t,⟨ht,hc⟩,hu⟩ := hr
  exact ⟨t,⟨ht,(objective_stationary d hd p D h t ht).mpr hc⟩,
    fun y hy => hu y ⟨hy.1,(objective_stationary d hd p D h y hy.1).mp hy.2⟩⟩
#print axioms objective_stationary
#print axioms objective_unique_stationary

theorem objective_stationary13 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ deriv (objective 13) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, deriv (objective 13) t = 0 →
      t ∈ Ioo (78659715/100000000) (78659716/100000000) := by
  have hpos : 0 < (13:ℕ) := by decide
  refine ⟨objective_unique_stationary 13 hpos _ _ norm13 scalar_root13.1, ?_⟩
  intro t ht ht'
  exact scalar_root13.2 t ht ((objective_stationary 13 hpos _ _ norm13 t ht).mp ht')
#print axioms objective_stationary13

theorem objective_stationary15 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ deriv (objective 15) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, deriv (objective 15) t = 0 →
      t ∈ Ioo (81731501/100000000) (81731502/100000000) := by
  have hpos : 0 < (15:ℕ) := by decide
  refine ⟨objective_unique_stationary 15 hpos _ _ norm15 scalar_root15.1, ?_⟩
  intro t ht ht'
  exact scalar_root15.2 t ht ((objective_stationary 15 hpos _ _ norm15 t ht).mp ht')
#print axioms objective_stationary15

theorem objective_stationary17 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ deriv (objective 17) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, deriv (objective 17) t = 0 →
      t ∈ Ioo (84021818/100000000) (84021819/100000000) := by
  have hpos : 0 < (17:ℕ) := by decide
  refine ⟨objective_unique_stationary 17 hpos _ _ norm17 scalar_root17.1, ?_⟩
  intro t ht ht'
  exact scalar_root17.2 t ht ((objective_stationary 17 hpos _ _ norm17 t ht).mp ht')
#print axioms objective_stationary17

theorem objective_stationary19 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ deriv (objective 19) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, deriv (objective 19) t = 0 →
      t ∈ Ioo (85797683/100000000) (85797684/100000000) := by
  have hpos : 0 < (19:ℕ) := by decide
  refine ⟨objective_unique_stationary 19 hpos _ _ norm19 scalar_root19.1, ?_⟩
  intro t ht ht'
  exact scalar_root19.2 t ht ((objective_stationary 19 hpos _ _ norm19 t ht).mp ht')
#print axioms objective_stationary19

theorem objective_stationary21 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ deriv (objective 21) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, deriv (objective 21) t = 0 →
      t ∈ Ioo (87216046/100000000) (87216047/100000000) := by
  have hpos : 0 < (21:ℕ) := by decide
  refine ⟨objective_unique_stationary 21 hpos _ _ norm21 scalar_root21.1, ?_⟩
  intro t ht ht'
  exact scalar_root21.2 t ht ((objective_stationary 21 hpos _ _ norm21 t ht).mp ht')
#print axioms objective_stationary21

theorem objective_stationary23 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ deriv (objective 23) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, deriv (objective 23) t = 0 →
      t ∈ Ioo (88375542/100000000) (88375543/100000000) := by
  have hpos : 0 < (23:ℕ) := by decide
  refine ⟨objective_unique_stationary 23 hpos _ _ norm23 scalar_root23.1, ?_⟩
  intro t ht ht'
  exact scalar_root23.2 t ht ((objective_stationary 23 hpos _ _ norm23 t ht).mp ht')
#print axioms objective_stationary23

theorem objective_stationary25 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ deriv (objective 25) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, deriv (objective 25) t = 0 →
      t ∈ Ioo (89341412/100000000) (89341413/100000000) := by
  have hpos : 0 < (25:ℕ) := by decide
  refine ⟨objective_unique_stationary 25 hpos _ _ norm25 scalar_root25.1, ?_⟩
  intro t ht ht'
  exact scalar_root25.2 t ht ((objective_stationary 25 hpos _ _ norm25 t ht).mp ht')
#print axioms objective_stationary25

theorem objective_stationary27 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ deriv (objective 27) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, deriv (objective 27) t = 0 →
      t ∈ Ioo (90158587/100000000) (90158588/100000000) := by
  have hpos : 0 < (27:ℕ) := by decide
  refine ⟨objective_unique_stationary 27 hpos _ _ norm27 scalar_root27.1, ?_⟩
  intro t ht ht'
  exact scalar_root27.2 t ht ((objective_stationary 27 hpos _ _ norm27 t ht).mp ht')
#print axioms objective_stationary27

theorem objective_stationary29 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ deriv (objective 29) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, deriv (objective 29) t = 0 →
      t ∈ Ioo (90859051/100000000) (90859052/100000000) := by
  have hpos : 0 < (29:ℕ) := by decide
  refine ⟨objective_unique_stationary 29 hpos _ _ norm29 scalar_root29.1, ?_⟩
  intro t ht ht'
  exact scalar_root29.2 t ht ((objective_stationary 29 hpos _ _ norm29 t ht).mp ht')
#print axioms objective_stationary29

theorem objective_stationary31 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ deriv (objective 31) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, deriv (objective 31) t = 0 →
      t ∈ Ioo (91466202/100000000) (91466203/100000000) := by
  have hpos : 0 < (31:ℕ) := by decide
  refine ⟨objective_unique_stationary 31 hpos _ _ norm31 scalar_root31.1, ?_⟩
  intro t ht ht'
  exact scalar_root31.2 t ht ((objective_stationary 31 hpos _ _ norm31 t ht).mp ht')
#print axioms objective_stationary31
end MiddleZ.Odd
