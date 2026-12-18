import TreesStructure

namespace CaterpillarTwins.Refined
open Finset
set_option maxHeartbeats 600000

theorem real_structure {s M n : ℕ} (w : Fin s → ℕ) (hs : 0 < s)
    (h : ¬ hasTwins (cat w) (M+1)) (hn : n = s + ∑ i, w i)
    (C r : ℝ) (hc : 1 ≤ C) (hr : 16*C ≤ r) (hrn : r^3 = n)
    (hm : (M : ℝ) ≤ C*r^2) :
    let a := 1/(128*C^2)
    let Q := ⌈a*r^2⌉₊
    (∀ i, i ∈ heavy w Q ↔ a*r^2 ≤ (w i : ℝ)) ∧
    (n : ℝ)/4 ≤ ∑ i ∈ heavy w Q, (w i : ℝ) ∧
    r/(12*C) ≤ ((heavy w Q).card : ℝ) ∧
    ((heavy w Q).card : ℝ) ≤ r/a ∧
    ∀ q, ((pairs w Q q).card : ℝ) ≤ 128*C^3 := by
  intro a Q
  have cp : 0 < C := by linarith
  have rp : 0 < r := by linarith
  have r1 : 1 ≤ r := by linarith
  have a0 : 0 < a := by unfold a; positivity
  have ac : a ≤ C := by
    unfold a
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show 1 ≤ C^3 from one_le_pow₀ hc]
  have ace : a*C^2 = 1/128 := by unfold a; field_simp
  have cr : 1 ≤ C*r^2 := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ r1)
  have hsp : (s-1)/2 ≤ M := Nat.le_of_not_gt fun hgt => h (hasTwins_mono (spine_twins w hs) hgt)
  have sb : (s : ℝ) ≤ 4*C*r^2 := by
    have hh : (s : ℝ) ≤ 2*M+2 := by exact_mod_cast (show s ≤ 2*M+2 by omega)
    linarith
  have hs4 : 4*s ≤ n := by
    have hh : 4*(s : ℝ) ≤ n := by
      rw [← hrn]
      nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg r)]
    exact_mod_cast hh
  have hq := Nat.le_ceil (a*r^2)
  change a*r^2 ≤ (Q : ℝ) at hq
  have hqp : 1 ≤ Q := by
    by_contra! h0
    rw [show Q = 0 by omega,Nat.cast_zero] at hq
    exact not_lt.mpr hq (by positivity)
  have qlo : ((Q-1 : ℕ) : ℝ) ≤ a*r^2 := by
    rw [Nat.cast_sub hqp,Nat.cast_one]
    have hh : (Q : ℝ) < a*r^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have qhi : ((Q-1 : ℕ) : ℝ) ≤ C*r^2 := qlo.trans (by gcongr)
  have bound : 4 * (((Q-1 : ℕ) : ℝ) * (2*s*(2*M+((Q-1 : ℕ) : ℝ)))) < (n : ℝ)^2 := by
    calc
      _ ≤ 4 * ((a*r^2)*(2*(4*C*r^2)*(2*(C*r^2)+C*r^2))) := by gcongr
      _ = 96*(a*C^2)*(r^3)^2 := by ring
      _ < _ := by rw [ace,← hrn]; nlinarith [show 0 < r^6 by positivity]
  have hh := heavy_mass (M := M) (Q := Q) w h hn hs4 (by exact_mod_cast bound)
  obtain ⟨h1,h2,h3,h4⟩ := hh
  have u : (n : ℝ) ≤ 4*(((heavy w Q).card : ℝ)*(2*M+1)) := by exact_mod_cast h2
  have v : ((heavy w Q).card : ℝ)*Q ≤ n := by exact_mod_cast h3
  refine ⟨fun i => by simp [heavy,Q,Nat.ceil_le],?_,?_,?_,?_⟩
  · rw [div_le_iff₀ (by norm_num),mul_comm]
    exact_mod_cast h1
  · rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (show 0 < r^2 by positivity)
    calc
      _ = (n : ℝ) := by rw [← hrn]; ring
      _ ≤ _ := u
      _ ≤ 4*(((heavy w Q).card : ℝ)*(3*(C*r^2))) := by gcongr; linarith
      _ = _ := by ring
  · rw [le_div_iff₀ a0]
    apply le_of_mul_le_mul_right _ (show 0 < r^2 by positivity)
    rw [mul_assoc,show r*r^2 = (n : ℝ) by rw [← hrn]; ring]
    exact le_trans (by gcongr) v
  · intro q
    have hv : ((pairs w Q q).card : ℝ)*Q ≤ M := by exact_mod_cast h4 q
    apply le_of_mul_le_mul_right _ (show 0 < a*r^2 by positivity)
    calc
      _ ≤ _ := (show ((pairs w Q q).card : ℝ)*(a*r^2) ≤ ((pairs w Q q).card : ℝ)*Q by gcongr)
      _ ≤ _ := hv.trans hm
      _ = 128*C^3*(a*r^2) := by unfold a; field_simp

end CaterpillarTwins.Refined
