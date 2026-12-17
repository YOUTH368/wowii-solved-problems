/- SPDX-License-Identifier: MIT -/
import Mathlib

namespace Steinerberger52Lower

open scoped BigOperators

def energy (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2
def form (c s : ℝ) (p : ℝ × ℝ) : ℝ := c * p.1 + s * p.2
def residual (c s : ℝ) (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + (form c s p) ^ 2
def admitted (c s : ℝ) (p : ℝ × ℝ) : Prop := p.1 = 0 ∨ form c s p = 0
def project (c s : ℝ) (j : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  if j then (p.1 - c * form c s p, p.2 - s * form c s p) else (0,p.2)

theorem project_admitted (c s : ℝ) (hu : c^2+s^2=1) (j : Bool) (p : ℝ × ℝ) :
    admitted c s (project c s j p) := by
  rcases p with ⟨u,v⟩
  cases j
  · exact Or.inl rfl
  · right
    simp [project, form]
    linear_combination -(c*u+s*v)*hu

theorem project_loss (c s : ℝ) (hu : c^2+s^2=1) (j : Bool) (p : ℝ × ℝ) :
    energy (project c s j p) =
      energy p - (if j then (form c s p)^2 else p.1^2) := by
  rcases p with ⟨u,v⟩
  cases j
  · simp [project, energy]
  · simp [project, form, energy]
    linear_combination (c*u+s*v)^2*hu

theorem residual_on_lines (c s : ℝ) (hu : c^2+s^2=1) (p : ℝ × ℝ)
    (h : admitted c s p) : residual c s p = s^2 * energy p := by
  rcases p with ⟨u,v⟩
  rcases h with h | h
  · change u = 0 at h
    subst u
    simp [form, residual, energy, mul_pow]
  · change c*u+s*v = 0 at h
    simp [form, residual, energy, h]
    linear_combination -u^2 * hu + (c*u-s*v)*h

theorem residual_bound (c s : ℝ) (hu : c^2+s^2=1) (p : ℝ × ℝ) :
    residual c s p ≤ 2 * energy p := by
  rcases p with ⟨u,v⟩
  have eq : (c*u+s*v)^2 + (s*u-c*v)^2 = u^2+v^2 := by
    linear_combination (u^2+v^2)*hu
  unfold residual form energy
  change u^2 + (c*u+s*v)^2 ≤ 2*(u^2+v^2)
  nlinarith [sq_nonneg v, sq_nonneg (s*u-c*v)]

variable {r : ℕ}

def stateEnergy (p : Fin r → ℝ × ℝ) : ℝ := ∑ i, energy (p i)
def stateResidual (c s : ℝ) (p : Fin r → ℝ × ℝ) : ℝ := ∑ i, residual c s (p i)

def change (c s : ℝ) (j : Fin r × Bool) (p : Fin r → ℝ × ℝ) : Fin r → ℝ × ℝ :=
  Function.update p j.1 (project c s j.2 (p j.1))

def run (c s : ℝ) : List (Fin r × Bool) → (Fin r → ℝ × ℝ) → Fin r → ℝ × ℝ
  | [], p => p
  | j :: w, p => run c s w (change c s j p)

theorem stateResidual_bound (c s : ℝ) (hu : c^2+s^2=1) (p : Fin r → ℝ × ℝ) :
    stateResidual c s p ≤ 2 * stateEnergy p := by
  unfold stateResidual stateEnergy
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => residual_bound c s hu (p i)

theorem change_stateEnergy (c s : ℝ) (j : Fin r × Bool) (p : Fin r → ℝ × ℝ) :
    stateEnergy (change c s j p) =
      stateEnergy p - energy (p j.1) + energy (project c s j.2 (p j.1)) := by
  unfold stateEnergy
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j.1),
      ← Finset.sum_erase_add Finset.univ (fun i => energy (p i)) (Finset.mem_univ j.1)]
  simp only [change, Function.update_self]
  have he :
      ∑ i ∈ Finset.univ.erase j.1, energy (Function.update p j.1 (project c s j.2 (p j.1)) i) =
      ∑ i ∈ Finset.univ.erase j.1, energy (p i) :=
    Finset.sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [he]
  ring

theorem run_invariants (c s : ℝ) (hu : c^2+s^2=1)
    (w : List (Fin r × Bool)) (p : Fin r → ℝ × ℝ)
    (hp : ∀ i, admitted c s (p i)) (hE : ∀ i, energy (p i) ≤ 1) :
    let z := run c s w p
    (∀ i, admitted c s (z i)) ∧ (∀ i, energy (z i) ≤ 1) ∧
      stateEnergy p - (w.length : ℝ) * s^2 ≤ stateEnergy z := by
  induction w generalizing p with
  | nil => simpa [run] using And.intro hp (And.intro hE (le_refl (stateEnergy p)))
  | cons j w ih =>
    let q := change c s j p
    let loss := if j.2 then (form c s (p j.1))^2 else (p j.1).1^2
    have hlf : 0 ≤ loss ∧ loss ≤ residual c s (p j.1) := by
      rcases j with ⟨i,k⟩
      cases k <;> simp [loss, residual, sq_nonneg]
    have hle : loss ≤ s^2 := calc
      _ ≤ residual c s (p j.1) := hlf.2
      _ = s^2 * energy (p j.1) := residual_on_lines c s hu _ (hp _)
      _ ≤ s^2 := by nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr (hE j.1))]
    have hpq : ∀ i, admitted c s (q i) := by
      intro i
      by_cases he : i = j.1
      · subst i
        simpa [q, change] using project_admitted c s hu j.2 (p j.1)
      · simpa [q, change, Function.update_of_ne he] using hp i
    have hEq : ∀ i, energy (q i) ≤ 1 := by
      intro i
      by_cases he : i = j.1
      · subst i
        have hE' := hE j.1
        simp only [q, change, Function.update_self, project_loss c s hu]
        change energy (p j.1) - loss ≤ 1
        linarith [hlf.1]
      · simpa [q, change, Function.update_of_ne he] using hE i
    have ht : stateEnergy p - s^2 ≤ stateEnergy q := by
      simp only [q, change_stateEnergy, project_loss c s hu]
      change stateEnergy p - s^2 ≤ stateEnergy p - energy (p j.1) +
        (energy (p j.1) - loss)
      linarith
    obtain ⟨ha, hb, hc⟩ := ih q hpq hEq
    refine ⟨ha, hb, ?_⟩
    change stateEnergy p - ((List.length (j :: w) : ℕ) : ℝ) * s^2 ≤ stateEnergy (run c s w q)
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- On r independent two-row blocks, whose 2r rows are unit vectors, every
sequence that reaches squared residual 2 eps² r needs at least r/(16 eps²)
row projections. The squared operator norm is at most 2. -/
theorem lower (r : ℕ) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ c s : ℝ, c^2 + s^2 = 1 ∧ 0 < s ∧
      (∀ p : Fin r → ℝ × ℝ, stateResidual c s p ≤ 2 * stateEnergy p) ∧
      ∀ w : List (Fin r × Bool),
        stateResidual c s (run c s w (fun _ => (0,1))) ≤ 2 * ε^2 * r →
        (r : ℝ) / (16 * ε^2) ≤ (w.length : ℝ) := by
  let c := 1-4*ε^2
  let s := Real.sqrt (1-c^2)
  have hc₀ : 0 ≤ c := by
    dsimp [c]
    nlinarith [mul_nonneg (sub_nonneg.mpr hε') (show 0 ≤ 1/2 + ε by positivity)]
  have hc₁ : c < 1 := by dsimp [c]; nlinarith [sq_pos_of_pos hε]
  have harg : 0 < 1-c^2 := by nlinarith [mul_pos (sub_pos.mpr hc₁) (show 0 < 1+c by positivity)]
  have hsp : s^2 = 1-c^2 := Real.sq_sqrt harg.le
  have hu : c^2 + s^2 = 1 := by linarith
  refine ⟨c, s, hu, Real.sqrt_pos.2 harg, stateResidual_bound c s hu, ?_⟩
  intro w hw
  have hs_upper : s^2 ≤ 8*ε^2 := by
    rw [hsp]
    dsimp [c]
    nlinarith [sq_nonneg (ε^2)]
  have hs_lower : 4*ε^2 ≤ s^2 := by
    rw [hsp]
    dsimp [c] at *
    nlinarith [mul_nonneg hc₀ (sq_nonneg ε)]
  let z := run c s w (fun _ => (0,1))
  have hp : ∀ i : Fin r, admitted c s ((fun _ => (0,1)) i) := fun _ => Or.inl rfl
  have hE : ∀ i : Fin r, energy ((fun _ => (0,1)) i) ≤ 1 := by simp [energy]
  obtain ⟨hz, _, hb⟩ := run_invariants c s hu w _ hp hE
  have hstart : stateEnergy (fun _ : Fin r => (0,1)) = r := by simp [stateEnergy, energy]
  rw [hstart] at hb
  have hzres : stateResidual c s z = s^2 * stateEnergy z := by
    unfold stateResidual stateEnergy
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => residual_on_lines c s hu _ (hz i)
  have hznon : 0 ≤ stateEnergy z :=
    Finset.sum_nonneg fun i _ => add_nonneg (sq_nonneg (z i).1) (sq_nonneg (z i).2)
  change stateResidual c s z ≤ _ at hw
  rw [hzres] at hw
  have hmid : stateEnergy z ≤ (r : ℝ) / 2 := by
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn) (sq_pos_of_pos hε),
      mul_nonneg (sub_nonneg.mpr hs_lower) hznon]
  have hn : 0 ≤ (w.length : ℝ) := by positivity
  have hh := mul_le_mul_of_nonneg_left hs_upper hn
  apply (div_le_iff₀ (show 0 < 16*ε^2 by positivity)).2
  change (r : ℝ) - (w.length : ℝ)*s^2 ≤ stateEnergy z at hb
  linarith

end Steinerberger52Lower
#print axioms Steinerberger52Lower.lower

namespace Steinerberger52Matrix

open Steinerberger52Lower
open scoped BigOperators RealInnerProductSpace
open WithLp

abbrev Idx (r k : ℕ) := (Fin r × Bool) ⊕ Fin k
abbrev Vec (r k : ℕ) := EuclideanSpace ℝ (Idx r k)

variable {r k : ℕ}

def pack (p : Fin r → ℝ × ℝ) : Vec r k :=
  toLp 2 (fun i => match i with
   | .inl (j, b) => if b then (p j).2 else (p j).1
   | .inr _ => 0)

def row (c s : ℝ) (i j : Idx r k) : ℝ :=
  match i, j with
  | .inl (a,b), .inl (d,e) =>
    if a = d then if b then (if e then s else c) else (if e then 0 else 1)
    else 0
  | .inr a, .inr b => if a = b then 1 else 0
  | _, _ => 0

def matrix (c s : ℝ) : Matrix (Idx r k) (Idx r k) ℝ := row c s

noncomputable def op (c s : ℝ) : Vec r k →L[ℝ] Vec r k :=
  (Matrix.toEuclideanLin (matrix c s)).toContinuousLinearMap

noncomputable def proj (c s : ℝ) (rhs : Vec r k) (j : Idx r k) (y : Vec r k) : Vec r k :=
  toLp 2 (fun i => y i - (op c s y j - rhs j) * row c s j i)

noncomputable def iterate (c s : ℝ) (rhs : Vec r k) : List (Idx r k) → Vec r k → Vec r k
  | [], y => y
  | j :: js, y => iterate c s rhs js (proj c s rhs j y)

def extract : List (Idx r k) → List (Fin r × Bool)
  | [] => []
  | (.inl j)::js => j :: extract js
  | (.inr _)::js => extract js

theorem extract_length (w : List (Idx r k)) : (extract w).length ≤ w.length := by
  induction w with
  | nil => rfl
  | cons i w ih => cases i <;> simp [extract] <;> omega

lemma sum_bool (f : Bool → ℝ) : ∑ b, f b = f false + f true := by simp [add_comm]

lemma op_apply (c s : ℝ) (z : Vec r k) (i : Idx r k) :
    op c s z i = ∑ j, row c s i j * z j := by
  rfl

lemma op_inl (c s : ℝ) (z : Vec r k) (i : Fin r) (b : Bool) :
    op c s z (.inl (i,b)) =
      if b then c*z (.inl (i,false)) + s*z (.inl (i,true)) else z (.inl (i,false)) := by
  rw [op_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [row, zero_mul, Finset.sum_const_zero, add_zero, sum_bool]
  rw [Finset.sum_eq_single i]
  · cases b <;> simp
  · intro j hj hne
    simp [Ne.symm hne]
  · simp

lemma op_inr (c s : ℝ) (z : Vec r k) (i : Fin k) :
    op c s z (.inr i) = z (.inr i) := by
  rw [op_apply, Fintype.sum_sum_type]
  simp only [row, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hne
    simp [Ne.symm hne]
  · simp

theorem norm_pack_sq (p : Fin r → ℝ × ℝ) :
    ‖(pack p : Vec r k)‖ ^ 2 = stateEnergy p := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [pack, stateEnergy, energy, add_comm]

theorem norm_op_pack_sq (c s : ℝ) (p : Fin r → ℝ × ℝ) :
    ‖op c s (pack p : Vec r k)‖ ^ 2 = stateResidual c s p := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [op_inl, op_inr, pack, stateResidual, Steinerberger52Lower.residual, form, add_comm]

theorem op_bound (c s : ℝ) (hu : c^2+s^2=1) :
    ‖(op c s : Vec r k →L[ℝ] Vec r k)‖ ≤ Real.sqrt 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro z
  apply nonneg_le_nonneg_of_sq_le_sq (by positivity : 0 ≤ Real.sqrt 2 * ‖z‖)
  simp only [← pow_two]
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [sum_bool, op_inl, op_inr, Bool.false_eq_true, ↓reduceIte]
  rw [mul_add, Finset.mul_sum]
  apply add_le_add
  · exact Finset.sum_le_sum fun i _ => residual_bound c s hu
                    (z (.inl (i,false)), z (.inl (i,true)))
  · have h : 0 ≤ ∑ i : Fin k, z (.inr i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith

lemma proj_error (c s : ℝ) (x y : Vec r k) (j : Idx r k) :
    proj c s (op c s x) j (x+y) = x + proj c s 0 j y := by
  ext i
  change x i + y i - ((op c s (x+y)) j - (op c s x) j) * row c s j i =
    x i + (y i - ((op c s y) j - 0) * row c s j i)
  rw [map_add]
  change _ - ((op c s x j + op c s y j) - op c s x j) * _ = _
  ring

lemma proj_pack_inl (c s : ℝ) (p : Fin r → ℝ × ℝ) (j : Fin r × Bool) :
    proj c s 0 (.inl j) (pack p : Vec r k) = pack (change c s j p) := by
  ext i
  rcases j with ⟨j,b⟩
  rcases i with ⟨i,a⟩ | i
  · by_cases h : i = j
    · subst i
      cases a <;> cases b <;>
        simp [proj, pack, op_inl, row, change, project, form, mul_comm]
    · cases a <;> cases b <;>
        simp [proj, pack, row, change, h, Ne.symm h, Function.update_of_ne]
  · simp [proj, pack, row]

lemma proj_pack_inr (c s : ℝ) (p : Fin r → ℝ × ℝ) (j : Fin k) :
    proj c s 0 (.inr j) (pack p : Vec r k) = pack p := by
  ext i
  simp [proj, op_inr, pack]

lemma iterate_add_pack (c s : ℝ) (x : Vec r k) (p : Fin r → ℝ × ℝ)
    (w : List (Idx r k)) :
    iterate c s (op c s x) w (x + pack p) = x + pack (run c s (extract w) p) := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih =>
    simp only [iterate, proj_error]
    cases i with
    | inl j => rw [proj_pack_inl, ih]; rfl
    | inr j => rw [proj_pack_inr, ih]; rfl

end Steinerberger52Matrix

namespace Steinerberger52Matrix

open Steinerberger52Lower
open scoped BigOperators
open WithLp

theorem row_sq (c s : ℝ) (hu : c^2+s^2=1)
    (j : Idx r k) : ∑ i, (row c s j i)^2 = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  cases j with
  | inl j =>
    rcases j with ⟨j,b⟩
    simp only [row, zero_pow (by decide : (2:ℕ) ≠ 0), Finset.sum_const_zero,
      add_zero, sum_bool]
    rw [Finset.sum_eq_single j]
    · cases b <;> simp [hu]
    · intro i hi hn
      simp [Ne.symm hn]
    · simp
  | inr j =>
    simp only [row, zero_pow (by decide : (2:ℕ) ≠ 0), Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hn
      simp [Ne.symm hn]
    · simp

theorem actual_matrix_lower (r k : ℕ) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ c s : ℝ, ∃ x : Vec r k,
      c^2+s^2=1 ∧ 0 < s ∧ (∀ j : Idx r k, ∑ i, (matrix c s j i)^2 = 1) ∧
      ∀ w : List (Idx r k),
        ‖op c s (iterate c s (op c s x) w 0) - op c s x‖ ≤
            ε * ‖(op c s : Vec r k →L[ℝ] Vec r k)‖ * ‖x‖ →
        (r : ℝ) / (16 * ε^2) ≤ (w.length : ℝ) := by
  obtain ⟨c,s,hu,hs,_,hl⟩ := lower r ε hε hε'
  let p : Fin r → ℝ × ℝ := fun _ => (0,1)
  let x : Vec r k := -pack p
  refine ⟨c,s,x,hu,hs,row_sq c s hu,?_⟩
  intro w hw
  have hx : x + pack p = 0 := by simp [x]
  have hres :
      op c s (iterate c s (op c s x) w 0) - op c s x =
        op c s (pack (run c s (extract w) p) : Vec r k) := by
    rw [← hx, iterate_add_pack, map_add, add_sub_cancel_left]
  rw [hres] at hw
  have hsqu := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hxsq : ‖x‖ ^ 2 = r := by
    rw [show x = -pack p from rfl, norm_neg, norm_pack_sq]
    simp [p, stateEnergy, energy]
  have hO := pow_le_pow_left₀ (norm_nonneg _) (op_bound (r:=r) (k:=k) c s hu) 2
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hO
  simp only [mul_pow] at hsqu
  rw [hxsq, norm_op_pack_sq] at hsqu
  have hstop : stateResidual c s (run c s (extract w) p) ≤ 2 * ε ^ 2 * r := calc
    _ ≤ ε^2 * ‖(op c s : Vec r k →L[ℝ] Vec r k)‖^2 * r := hsqu
    _ ≤ ε^2 * 2 * r := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hO (sq_nonneg _)) (by positivity)
    _ = _ := by ring
  exact (hl _ hstop).trans (by exact_mod_cast extract_length w)

/-- With one identity coordinate, the actual Euclidean lower bound survives
in odd dimension, including arbitrary selections of that identity row. -/
theorem actual_odd_lower (r : ℕ) (hr : 1 ≤ r) (ε : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ c s : ℝ, ∃ x : Vec r 1,
      Fintype.card (Idx r 1) = 2*r+1 ∧ c^2+s^2=1 ∧ 0 < s ∧
      (∀ j : Idx r 1, ∑ i, (matrix c s j i)^2 = 1) ∧
      ∀ w : List (Idx r 1),
        ‖op c s (iterate c s (op c s x) w 0) - op c s x‖ ≤
            ε * ‖(op c s : Vec r 1 →L[ℝ] Vec r 1)‖ * ‖x‖ →
        ((2*r+1 : ℕ) : ℝ) / (48 * ε^2) ≤ (w.length : ℝ) := by
  obtain ⟨c,s,x,hu,hs,hrows,hl⟩ := actual_matrix_lower r 1 ε hε hε'
  refine ⟨c,s,x,by simp [Idx, Fintype.card_sum, Fintype.card_prod, mul_comm],
    hu,hs,hrows,?_⟩
  intro w hw
  refine le_trans ?_ (hl _ hw)
  have hr' : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  apply (div_le_div_iff₀ (by positivity : 0 < 48*ε^2)
    (by positivity : 0 < 16*ε^2)).mpr
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sq_nonneg ε)]

end Steinerberger52Matrix
#print axioms Steinerberger52Matrix.op_bound
#print axioms Steinerberger52Matrix.actual_matrix_lower
#print axioms Steinerberger52Matrix.actual_odd_lower

namespace Steinerberger52Matrix

open scoped BigOperators
open WithLp

theorem op_injective (c s : ℝ) (hs : s ≠ 0) :
    Function.Injective (op c s : Vec r k →L[ℝ] Vec r k) := by
  intro a b hh
  ext i
  have hi (j : Idx r k) : op c s a j = op c s b j := congrArg (fun z : Vec r k => z j) hh
  rcases i with ⟨i,j⟩ | i
  · have h0 := hi (.inl (i,false))
    have h1 := hi (.inl (i,true))
    simp only [op_inl, Bool.false_eq_true, ↓reduceIte] at h0 h1
    rw [h0] at h1
    have hm : s * a (.inl (i,true)) = s * b (.inl (i,true)) := by linarith
    have he := mul_left_cancel₀ hs hm
    cases j
    · exact h0
    · exact he
  · simpa only [op_inr] using hi (.inr i)

/-- The update exactly has the usual row projection denominator, which is
one for the realized matrix. -/
theorem proj_standard_row (c s : ℝ) (hu : c^2+s^2=1)
    (b y : Vec r k) (j : Idx r k) (i : Idx r k) :
    proj c s b j y i = y i -
      ((∑ v, matrix c s j v * y v) - b j) /
        (∑ v, (matrix c s j v)^2) * matrix c s j i := by
  change _ = y i - ((∑ v, row c s j v * y v) - b j) /
    (∑ v, (row c s j v)^2) * row c s j i
  rw [row_sq c s hu j, div_one]
  rfl

end Steinerberger52Matrix
#print axioms Steinerberger52Matrix.op_injective
#print axioms Steinerberger52Matrix.proj_standard_row

namespace Steinerberger52Matrix

open scoped BigOperators

/-- The original operator-norm residual criterion, with actual matrix rows,
zero initial iterate and a unique exact solution, requires Ω(n/ε²) steps in
every dimension n ≥ 2. The index type is explicitly finite of cardinality n. -/
theorem actual_every_dimension_lower (n : ℕ) (hn : 2 ≤ n) (ε : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    let r := n / 2
    let k := n % 2
    ∃ c s : ℝ, ∃ x : Vec r k,
      Fintype.card (Idx r k) = n ∧
      Function.Injective (op c s : Vec r k →L[ℝ] Vec r k) ∧
      (∀ j : Idx r k, ∑ i, (matrix c s j i)^2 = 1) ∧
      ∀ w : List (Idx r k),
        ‖op c s (iterate c s (op c s x) w 0) - op c s x‖ ≤
            ε * ‖(op c s : Vec r k →L[ℝ] Vec r k)‖ * ‖x‖ →
        (n : ℝ) / (48 * ε^2) ≤ (w.length : ℝ) := by
  dsimp only
  obtain ⟨c,s,x,_,hs,hrows,hl⟩ := actual_matrix_lower (n/2) (n%2) ε hε hε'
  refine ⟨c,s,x,?_,op_injective c s hs.ne',hrows,?_⟩
  · simp only [Idx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  · intro w hw
    have hnr : n ≤ 3*(n/2) := by omega
    have hnr' : (n : ℝ) ≤ 3*((n/2 : ℕ) : ℝ) := by exact_mod_cast hnr
    refine le_trans ?_ (hl _ hw)
    apply (div_le_div_iff₀ (by positivity : 0 < 48*ε^2)
      (by positivity : 0 < 16*ε^2)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hnr') (sq_nonneg ε)]

end Steinerberger52Matrix
#print axioms Steinerberger52Matrix.actual_every_dimension_lower
