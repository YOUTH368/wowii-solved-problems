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
