import AngularActualComparison
import AngularSeriesJets
open Set Filter
open scoped Topology
namespace GenericAngularODE
noncomputable section
/-- Identification of the actual angular integral with the coefficient series,
assuming summability of the absolute value and its first two shifted jets. -/
theorem angular_integral_eq_series {p : ℝ} (hp : 0 ≤ p) (a : ℕ → ℝ)
    (ha : Summable fun n => |a n|)
    (ha₁ : Summable fun n => |angNext a n|)
    (ha₂ : Summable fun n => |angNext (angNext a) n|)
    (ha0 : a 0 = A p 0)
    (h : ∀ n : ℕ, a (n+1) =
      a n * ((n:ℝ)-1/2)*((n:ℝ)-(p+1)) / (((n:ℝ)+1)*((n:ℝ)+(p+3/2)))) :
    EqOn (A p) (fun r => ∑' n : ℕ, a n*(r^2)^n) (Ico (0:ℝ) 1) := by
  let g := fun r : ℝ => angJet a (r^2)
  let g₁ := fun r : ℝ => 2*r*angJet (angNext a) (r^2)
  let g₂ := fun r : ℝ => 2*angJet (angNext a) (r^2)+4*r^2*angJet (angNext (angNext a)) (r^2)
  have hr2 {r : ℝ} (hr : r ∈ Ioo (-1:ℝ) 1) : r^2 ∈ Ioo (-1:ℝ) 1 := by
    refine ⟨by nlinarith [sq_nonneg r], ?_⟩
    nlinarith [mul_pos (show 0 < 1-r by linarith [hr.2])
      (show 0 < 1+r by linarith [hr.1])]
  have hg₁ (r : ℝ) (hr : r ∈ Ioo (-1:ℝ) 1) : HasDerivAt g (g₁ r) r := by
    have hh := (angJet_hasDerivAt a ha ha₁ (hr2 hr)).comp (h := fun x : ℝ => x^2) r (hasDerivAt_pow 2 r)
    convert! hh using 1
    simp [g₁]
    ring
  have hg₂ (r : ℝ) (hr : r ∈ Ioo (-1:ℝ) 1) : HasDerivAt g₁ (g₂ r) r := by
    have hh := ((hasDerivAt_id r).const_mul (2:ℝ)).mul
      ((angJet_hasDerivAt (angNext a) ha₁ ha₂ (hr2 hr)).comp (h := fun x : ℝ => x^2) r (hasDerivAt_pow 2 r))
    convert! hh using 1
    simp [g₂]
    ring
  have h0 : (0:ℝ) ∈ Ioo (-1) 1 := by constructor <;> norm_num
  have inc {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : r ∈ Ioo (-1) 1 := ⟨by linarith [hr.1], hr.2⟩
  have gi : g 0 = A p 0 := by
    have hh : angJet a 0 = a 0 := by
      unfold angJet
      rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
      simp
    simp only [g, zero_pow (by decide : (2:ℕ) ≠ 0), hh, ha0]
  refine angular_integral_eq_of_ode hp (hg₁ 0 h0).continuousAt (hg₂ 0 h0).continuousAt gi
    (fun r hr => hg₁ r (inc hr)) (fun r hr => hg₂ r (inc hr)) ?_
  intro r hr
  let c : ℝ := p+3/2
  have hj := ang_jet_ode (c := c) (by dsimp [c]; linarith)
    a ha ha₁ ha₂ (by simpa only [c, show p+3/2-1/2=p+1 by ring] using h)
    (x := r^2) (abs_lt.mpr (hr2 (inc hr))).le
  dsimp [g, g₁, g₂, c] at *
  unfold angJet at hj ⊢
  linear_combination (4*r)*hj

#print axioms angular_integral_eq_series
end
end GenericAngularODE
open Set
namespace GenericAngularODE
noncomputable section

theorem normalized_angular_integral_eq_series {p : ℝ} (hp : 0 ≤ p) (a : ℕ → ℝ)
    (ha : Summable fun n => |a n|)
    (ha₁ : Summable fun n => |angNext a n|)
    (ha₂ : Summable fun n => |angNext (angNext a) n|)
    (ha0 : a 0 = 1)
    (h : ∀ n : ℕ, a (n+1) =
      a n * ((n:ℝ)-1/2)*((n:ℝ)-(p+1)) / (((n:ℝ)+1)*((n:ℝ)+(p+3/2))))
    {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1) :
    A p r / A p 0 = ∑' n : ℕ, a n*(r^2)^n := by
  let b := fun n : ℕ => A p 0 * a n
  have hb : Summable fun n => |b n| := by
    simpa only [b, abs_mul] using ha.mul_left |A p 0|
  have hb₁ : Summable fun n => |angNext b n| := by
    have he : (fun n => |angNext b n|) =
        (fun n => |A p 0| * |angNext a n|) := by
      funext n
      rw [← abs_mul]
      congr 1
      simp only [b, angNext]
      ring
    rw [he]
    exact ha₁.mul_left _
  have hb₂ : Summable fun n => |angNext (angNext b) n| := by
    have he : (fun n => |angNext (angNext b) n|) =
        (fun n => |A p 0| * |angNext (angNext a) n|) := by
      funext n
      rw [← abs_mul]
      congr 1
      simp only [b, angNext]
      ring
    rw [he]
    exact ha₂.mul_left _
  have hb0 : b 0 = A p 0 := by simp [b,ha0]
  have hrec : ∀ n : ℕ, b (n+1) =
      b n * ((n:ℝ)-1/2)*((n:ℝ)-(p+1)) / (((n:ℝ)+1)*((n:ℝ)+(p+3/2))) := by
    intro n
    unfold b
    rw [h n]
    ring
  have hA := angular_integral_eq_series hp b hb hb₁ hb₂ hb0 hrec hr
  have h0 : A p 0 ≠ 0 := (angular_integral_pos hp (by constructor <;> norm_num)).ne'
  apply (div_eq_iff h0).2
  rw [hA, ← tsum_mul_right]
  apply tsum_congr
  intro n
  unfold b
  ring

#print axioms normalized_angular_integral_eq_series
end
end GenericAngularODE
open Set
namespace GenericAngularODE
noncomputable section

theorem angJets_summable_of_second_moment {a : ℕ → ℝ}
    (h : Summable fun n : ℕ => ((n:ℝ)+1)^2 * |a n|) :
    (Summable fun n => |a n|) ∧
    (Summable fun n => |angNext a n|) ∧
    (Summable fun n => |angNext (angNext a) n|) := by
  have he (n : ℕ) : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨h.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_), ?_, ?_⟩
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ ((n:ℝ)+1)^2 by
      nlinarith [he n, sq_nonneg (n:ℝ)]) (abs_nonneg (a n))
  · have h' := (summable_nat_add_iff 1).2 h
    apply h'.of_nonneg_of_le (fun _ => abs_nonneg _)
    intro n
    rw [angNext, abs_mul, abs_of_nonneg (by positivity)]
    push_cast
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (n:ℝ), he n]) (abs_nonneg _)
  · have h' := (summable_nat_add_iff 2).2 h
    apply h'.of_nonneg_of_le (fun _ => abs_nonneg _)
    intro n
    simp only [angNext, abs_mul, abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity),
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [abs_of_nonneg (by positivity), show n+1+1=n+2 by omega, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (n:ℝ), he n]) (abs_nonneg _)

/-- Once a recurrence factor vanishes, every later coefficient vanishes. -/
theorem angSequence_finite {a : ℕ → ℝ} {k : ℕ} {c : ℝ}
    (h : ∀ n : ℕ, a (n+1) =
      a n * ((n:ℝ)-1/2)*((n:ℝ)-(k:ℝ)) / (((n:ℝ)+1)*((n:ℝ)+c))) :
    ∀ n : ℕ, k < n → a n = 0 := by
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = k+1+i := ⟨n-(k+1),by omega⟩
  clear hn
  induction i with
  | zero =>
    rw [Nat.add_zero, h k]
    simp
  | succ i ih =>
    have hidx : k+1+(i+1)= (k+1+i)+1 := by omega
    rw [hidx,h,ih]
    simp
end
end GenericAngularODE
open Set
namespace GenericAngularODE
noncomputable section

/-- Odd dimensions d=2k+1, k≥1: the actual weighted angular mean is the
finite polynomial generated by the terminating recurrence. -/
theorem odd_angular_integral_eq_finset {k : ℕ} (hk : 1 ≤ k) (a : ℕ → ℝ)
    (ha0 : a 0 = 1)
    (ha : ∀ n : ℕ, a (n+1) = a n * ((n:ℝ)-1/2)*((n:ℝ)-(k:ℝ)) /
       (((n:ℝ)+1)*((n:ℝ)+((k:ℝ)+1/2))))
    {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1) :
    A ((k:ℝ)-1) r / A ((k:ℝ)-1) 0 = ∑ n ∈ Finset.range (k+1), a n*(r^2)^n := by
  have hfin := angSequence_finite ha
  have hs : Summable fun n : ℕ => ((n:ℝ)+1)^2 * |a n| := by
    apply summable_of_ne_finset_zero (s := Finset.range (k+1))
    intro n hn
    rw [Finset.mem_range] at hn
    simp [hfin n (by omega)]
  obtain ⟨h0,h1,h2⟩ := angJets_summable_of_second_moment hs
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hc : 0 ≤ (k:ℝ)-1 := by linarith
  have he := normalized_angular_integral_eq_series hc a h0 h1 h2 ha0
    (by simpa only [show (k:ℝ)-1+1=k by ring,show (k:ℝ)-1+3/2=(k:ℝ)+1/2 by ring] using ha) hr
  rw [he]
  exact tsum_eq_sum (s := Finset.range (k+1)) (fun n hn => by
    rw [Finset.mem_range] at hn
    simp [hfin n (by omega)])

#print axioms odd_angular_integral_eq_finset
end
end GenericAngularODE
