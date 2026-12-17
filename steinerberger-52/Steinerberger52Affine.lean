/- SPDX-License-Identifier: MIT -/
import Mathlib

namespace Steinerberger52

open scoped BigOperators

variable {m n : ℕ}

def dot (a e : Fin n → ℝ) : ℝ := ∑ j, a j * e j

def sq (e : Fin n → ℝ) : ℝ := ∑ j, e j ^ 2

/-- Error after orthogonally projecting the current iterate onto the equation
indexed by a row vector a, when the consistent system has target error zero. -/
noncomputable def step (a e : Fin n → ℝ) : Fin n → ℝ :=
  fun j => e j - (dot a e / sq a) * a j

noncomputable def run (a : Fin m → Fin n → ℝ) : List (Fin m) → (Fin n → ℝ) → Fin n → ℝ
  | [], e => e
  | i :: w, e => run a w (step (a i) e)

def resid (a : Fin m → Fin n → ℝ) (e : Fin n → ℝ) : ℝ :=
  ∑ i, (dot (a i) e) ^ 2

def frob (a : Fin m → Fin n → ℝ) : ℝ := ∑ i, sq (a i)

theorem sq_nonneg' (e : Fin n → ℝ) : 0 ≤ sq e :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem step_energy (a e : Fin n → ℝ) (ha : 0 < sq a) :
    sq (step a e) = sq e - (dot a e)^2 / sq a := by
  let c := dot a e / sq a
  have h : sq (step a e) = sq e - 2*c*dot a e + c^2*sq a := by
    change (∑ j, (e j - c * a j)^2) = sq e - (2*c)*dot a e + c^2*sq a
    unfold sq dot
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  dsimp [c]
  field_simp
  ring

theorem dot_eq_zero_of_sq_eq_zero (a e : Fin n → ℝ) (h : sq a = 0) :
    dot a e = 0 := by
  unfold dot
  apply Finset.sum_eq_zero
  intro j hj
  have hx : a j ^ 2 ≤ sq a :=
    Finset.single_le_sum (f := fun k : Fin n => a k ^ 2) (fun k _ => sq_nonneg (a k)) hj
  have hsq : a j ^ 2 = 0 := le_antisymm (h ▸ hx) (sq_nonneg (a j))
  have hmul : a j * a j = 0 := by simpa [pow_two] using hsq
  rcases mul_eq_zero.mp hmul with hz | hz <;> simp [hz]

theorem improving_row (a : Fin m → Fin n → ℝ) 
    (e : Fin n → ℝ) (B : ℝ) (h : B * frob a < resid a e) :
    ∃ i, 0 < sq (a i) ∧ B < (dot (a i) e)^2 / sq (a i) := by
  by_contra! hh
  apply (not_lt_of_ge ?_) h
  unfold resid frob
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : 0 < sq (a i)
  · exact (div_le_iff₀ hi).mp (hh i hi)
  · have hz : sq (a i) = 0 := le_antisymm (le_of_not_gt hi) (sq_nonneg' _)
    simp [dot_eq_zero_of_sq_eq_zero (a i) e hz, hz]

theorem find_budget (a : Fin m → Fin n → ℝ)
    (B : ℝ) (q : ℕ) (e : Fin n → ℝ) (hE : sq e ≤ ((q : ℝ) + 1) * B) :
    ∃ w : List (Fin m), w.length ≤ q ∧ resid a (run a w e) ≤ B * frob a := by
  induction q generalizing e with
  | zero =>
      by_cases h : resid a e ≤ B * frob a
      · exact ⟨[], Nat.le_refl _, h⟩
      · obtain ⟨i, hpos, hi⟩ := improving_row a e B (lt_of_not_ge h)
        rw [Nat.cast_zero, zero_add, one_mul] at hE
        have hs := step_energy (a i) e hpos
        have hn := sq_nonneg' (step (a i) e)
        linarith
  | succ q ih =>
      by_cases h : resid a e ≤ B * frob a
      · exact ⟨[], Nat.zero_le _, h⟩
      · obtain ⟨i, hpos, hi⟩ := improving_row a e B (lt_of_not_ge h)
        have hs := step_energy (a i) e hpos
        rw [Nat.cast_succ] at hE
        have hnext : sq (step (a i) e) ≤ ((q : ℝ) + 1) * B := by
          linarith
        obtain ⟨w, hw, hr⟩ := ih (step (a i) e) hnext
        exact ⟨i :: w, Nat.succ_le_succ hw, hr⟩

theorem run_energy (a : Fin m → Fin n → ℝ)
    (w : List (Fin m)) (e : Fin n → ℝ) : sq (run a w e) ≤ sq e := by
  induction w generalizing e with
  | nil => exact le_rfl
  | cons i w ih =>
      change sq (run a w (step (a i) e)) ≤ sq e
      refine (ih (step (a i) e)).trans ?_
      by_cases hi : 0 < sq (a i)
      · rw [step_energy (a i) e hi]
        exact sub_le_self _ (div_nonneg (sq_nonneg _) hi.le)
      · have hz : sq (a i) = 0 := le_antisymm (le_of_not_gt hi) (sq_nonneg' _)
        have heq : step (a i) e = e := by
          ext j
          simp [step, hz]
        rw [heq]

/-- Log-free projection bound. An absolute tolerance delta for relative residual
is achieved after at most floor(||A||_F² / delta²) row projections.
The theorem measures all vector magnitudes in squared Euclidean norm. -/
theorem no_log (a : Fin m → Fin n → ℝ)
    (hF : 0 < frob a) (e : Fin n → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ w : List (Fin m), w.length ≤ ⌊frob a / δ^2⌋₊ ∧
      resid a (run a w e) ≤ δ^2 * sq e ∧ sq (run a w e) ≤ sq e := by
  let B := δ^2 * sq e / frob a
  let q := ⌊frob a / δ^2⌋₊
  have hB : 0 ≤ B := div_nonneg (mul_nonneg (sq_nonneg δ) (sq_nonneg' e)) hF.le
  have hq : frob a / δ^2 ≤ (q : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hc : B * frob a = δ^2 * sq e := by
    dsimp [B]
    field_simp
  have hE : sq e ≤ ((q : ℝ) + 1) * B := by
    calc
      sq e = (frob a / δ^2) * B := by
        dsimp [B]
        field_simp
      _ ≤ ((q : ℝ) + 1) * B := mul_le_mul_of_nonneg_right hq hB
  obtain ⟨w, hw, hr⟩ := find_budget a B q e hE
  exact ⟨w, hw, hc ▸ hr, run_energy a w e⟩


/-- Apply the usual affine projection formula to one nonzero equation of
a consistent system; a zero equation has no effect. -/
noncomputable def affineStep (a : Fin n → ℝ) (b : ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun j => y j - ((dot a y - b) / sq a) * a j

noncomputable def affineRun (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    List (Fin m) → (Fin n → ℝ) → Fin n → ℝ
  | [], y => y
  | i :: w, y => affineRun a b w (affineStep (a i) (b i) y)

theorem dot_sub (a x y : Fin n → ℝ) :
    dot a (fun j => y j - x j) = dot a y - dot a x := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem affine_step_sub (a x y : Fin n → ℝ) :
    (fun j => affineStep a (dot a x) y j - x j) = step a (fun j => y j - x j) := by
  funext j
  simp only [affineStep, step, dot_sub]
  ring

theorem affine_run_sub (a : Fin m → Fin n → ℝ) (x y : Fin n → ℝ) (w : List (Fin m)) :
    (fun j => affineRun a (fun i => dot (a i) x) w y j - x j) =
      run a w (fun j => y j - x j) := by
  induction w generalizing y with
  | nil => rfl
  | cons i w ih =>
    rw [affineRun, ih, affine_step_sub, run]

theorem no_log_affine (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (x y₀ : Fin n → ℝ) (hAx : ∀ i, dot (a i) x = b i)
    (hF : 0 < frob a) (δ : ℝ) (hδ : 0 < δ) :
    ∃ w : List (Fin m), w.length ≤ ⌊frob a / δ^2⌋₊ ∧
      let y := affineRun a b w y₀
      sq (fun i => dot (a i) y - b i) ≤ δ^2 * sq (fun j => y₀ j - x j) ∧
      sq (fun j => y j - x j) ≤ sq (fun j => y₀ j - x j) := by
  have hb : b = fun i => dot (a i) x := funext fun i => (hAx i).symm
  subst b
  obtain ⟨w, hw, hr, he⟩ := no_log a hF (fun j => y₀ j - x j) δ hδ
  refine ⟨w, hw, ?_, ?_⟩
  · unfold sq resid at *
    simp only [← dot_sub, affine_run_sub]
    exact hr
  · rw [affine_run_sub]
    exact he

end Steinerberger52

#print axioms Steinerberger52.no_log_affine
