import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

noncomputable section
namespace VarianceEvenMiddle

def distF (d q w j : ℝ) : ℝ := -(4*d+2)*w^2 + 2*q*w*j

def distDF (d q p w j jp : ℝ) : ℝ :=
  2*(3*d+2)*p*w*j - 2*q*p*j^2 + 2*q*w*jp

theorem abs_prod_diff {a b c d A D e f : ℝ}
    (ha : |a| ≤ A) (hd : |d| ≤ D) (he : |a-c| ≤ e) (hf : |b-d| ≤ f) :
    |a*b-c*d| ≤ A*f+e*D := by
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add
    (mul_le_mul ha hf (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul he hd (abs_nonneg _) ((abs_nonneg _).trans he))

theorem abs_sq_diff {a b A B e : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) (he : |a-b| ≤ e) :
    |a^2-b^2| ≤ e*(A+B) := by
  rw [show a^2-b^2=(a-b)*(a+b) by ring, abs_mul]
  exact mul_le_mul he ((abs_add_le _ _).trans (add_le_add ha hb)) (abs_nonneg _)
    ((abs_nonneg _).trans he)

theorem station_error {d q p w j jp w₀ j₀ jp₀ S T : ℝ}
    (hd : 10 ≤ d) (hq : q ∈ Set.Icc (0:ℝ) 1) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hw : |w| ≤ 2) (hw₀ : |w₀| ≤ 3)
    (hj : |j| ≤ 4*d) (hj₀ : |j₀| ≤ 5*d) (hjp : |jp| ≤ 5*d^2)
    (hW : |w-w₀| ≤ S) (hJ : |j-j₀| ≤ 2*d*S)
    (hK : |jp-jp₀| ≤ 2*d^2*S+2*d*T) :
    |distF d q w j-distF d q w₀ j₀| ≤ 41*d*S ∧
      |distDF d q p w j jp-distDF d q p w₀ j₀ jp₀| ≤ 122*d^2*S+12*d*T := by
  have hd0 : 0 ≤ d := by linarith
  have hS : 0 ≤ S := (abs_nonneg _).trans hW
  have hw' := abs_sub_comm w w₀
  have hj' := abs_sub_comm j j₀
  have hK' := abs_sub_comm jp jp₀
  have hwj : |w*j-w₀*j₀| ≤ 10*d*S := by
    rw [abs_sub_comm, show 10*d*S = 3*(2*d*S)+S*(4*d) by ring]
    exact abs_prod_diff hw₀ hj (hw' ▸ hW) (hj' ▸ hJ)
  have hwk : |w*jp-w₀*jp₀| ≤ 11*d^2*S+6*d*T := by
    rw [abs_sub_comm, show 11*d^2*S+6*d*T = 3*(2*d^2*S+2*d*T)+S*(5*d^2) by ring]
    exact abs_prod_diff hw₀ hjp (hw' ▸ hW) (hK' ▸ hK)
  have hww : |w^2-w₀^2| ≤ 5*S := (abs_sq_diff hw hw₀ hW).trans_eq (by ring)
  have hjj : |j^2-j₀^2| ≤ 18*d^2*S := (abs_sq_diff hj hj₀ hJ).trans_eq (by ring)
  have bound {a x M L : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ M) (hx : |x| ≤ L) :
      |a*x| ≤ M*L := by
    rw [abs_mul, abs_of_nonneg ha0]
    exact mul_le_mul ha hx (abs_nonneg _) (ha0.trans ha)
  constructor
  · have h := abs_sub ((2*q)*(w*j-w₀*j₀)) ((4*d+2)*(w^2-w₀^2))
    have h1 := bound (mul_nonneg (by norm_num : (0:ℝ)≤2) hq.1)
      (show 2*q ≤ 2 by linarith [hq.2]) hwj
    have h2 := bound (show 0 ≤ 4*d+2 by positivity) le_rfl hww
    calc
      _ = |(2*q)*(w*j-w₀*j₀)-(4*d+2)*(w^2-w₀^2)| := by unfold distF; ring_nf
      _ ≤ _ := h
      _ ≤ 2*(10*d*S)+(4*d+2)*(5*S) := add_le_add h1 h2
      _ ≤ _ := by nlinarith only [mul_nonneg (show 0 ≤ d-10 by linarith) hS]
  · have hqp : q*p ≤ 1 := by
      calc q*p ≤ 1*1 := mul_le_mul hq.2 hp.2 hp.1 (by norm_num)
           _ = 1 := by norm_num
    have h1 := bound (show 0 ≤ 2*(3*d+2)*p by exact mul_nonneg (by positivity) hp.1)
      (show 2*(3*d+2)*p ≤ 2*(3*d+2) by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hp.2
          (show 0 ≤ 2*(3*d+2) by positivity)) hwj
    have h2 := bound (show 0 ≤ 2*q*p by exact mul_nonneg (mul_nonneg (by norm_num) hq.1) hp.1)
      (show 2*q*p ≤ 2 by nlinarith only [hqp]) hjj
    have h3 := bound (show 0 ≤ 2*q by exact mul_nonneg (by norm_num) hq.1) (show 2*q ≤ 2 by linarith [hq.2]) hwk
    calc
      _ = |(2*(3*d+2)*p*(w*j-w₀*j₀) - 2*q*p*(j^2-j₀^2)) +
          2*q*(w*jp-w₀*jp₀)| := by unfold distDF; ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ (|(2*(3*d+2)*p)*(w*j-w₀*j₀)|+|(2*q*p)*(j^2-j₀^2)|)+
          |2*q*(w*jp-w₀*jp₀)| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ _ := (add_le_add (add_le_add h1 h2) h3).trans (by
        nlinarith only [mul_nonneg (mul_nonneg hd0 (show 0 ≤ d-10 by linarith)) hS])

#print axioms station_error
end VarianceEvenMiddle

namespace VarianceEvenMiddle
open Finset

def ratio (d j : ℝ) : ℝ := (j-1/2)*(j-(d-1)/2)/((j+d/2)*(j+1))

theorem ratio_nonneg_le (d j : ℝ) (hd : 10 ≤ d) (hd' : d ≤ 32) (hj : 24 ≤ j) :
    0 ≤ ratio d j ∧ ratio d j ≤ (j/(j+1))^9 := by
  have hj0 : 0 < j := by linarith
  have hj1 : 0 < j+1 := by positivity
  have hd0 : 0 < d := by linarith
  have h1 : 0 ≤ (j-1/2)/(j+1) := div_nonneg (by linarith) hj1.le
  have h2 : 0 ≤ (j-(d-1)/2)/(j+d/2) := div_nonneg (by linarith) (by positivity)
  have h3 : (j-1/2)/(j+1) ≤ j/(j+1) := div_le_div_of_nonneg_right (by linarith) hj1.le
  have h4 : (j-(d-1)/2)/(j+d/2) ≤ (j-9/2)/(j+5) := by
    apply (div_le_div_iff₀ (show 0 < j+d/2 by positivity) (show 0 < j+5 by positivity)).2
    nlinarith only [mul_nonneg (show 0 ≤ d-10 by linarith) (show 0 ≤ j-9/2 by linarith),
      mul_nonneg (show 0 ≤ d-10 by linarith) (show 0 ≤ j+5 by positivity)]
  have h5 : (j-9/2)/(j+5) ≤ 1-8/(j+1) := by
    apply (div_le_iff₀ (show 0 < j+5 by positivity)).2
    field_simp
    nlinarith
  have h6 : 1-8/(j+1) ≤ (j/(j+1))^8 := by
    have hc : (1:ℝ)/(j+1) ≤ 1 := (div_le_iff₀ hj1).2 (by linarith)
    have z := one_add_mul_le_pow (a := -(1/(j+1))) (show -2 ≤ -(1/(j+1)) by linarith) 8
    have hz : 1 + -(1/(j+1)) = j/(j+1) := by field_simp; ring
    rw [hz] at z
    norm_num at z
    simp only [div_eq_mul_inv] at z ⊢
    linarith
  have he : ratio d j = ((j-1/2)/(j+1))*((j-(d-1)/2)/(j+d/2)) := by
    unfold ratio
    field_simp
  rw [he]
  exact ⟨mul_nonneg h1 h2, (mul_le_mul h3 (h4.trans (h5.trans h6)) h2
    (div_nonneg hj0.le hj1.le)).trans_eq (by ring)⟩

theorem coeff_decay {d : ℝ} (hd : 10 ≤ d) (hd' : d ≤ 32)
    {a : ℕ → ℝ} (ha : ∀ j, a (j+1)=a j*ratio d j) {j : ℕ} (hj : 24 ≤ j) :
    |a j| ≤ (|a 24| *24^9)/(j:ℝ)^9 := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have hj0 : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hj1 : 0 < (j:ℝ)+1 := by positivity
    have hc : (24:ℝ) ≤ j := by exact_mod_cast hj
    obtain ⟨hq0,hq⟩ := ratio_nonneg_le d j hd hd' hc
    rw [ha, abs_mul, abs_of_nonneg hq0]
    refine (mul_le_mul ih hq hq0 (by positivity)).trans_eq ?_
    push_cast
    field_simp

private theorem inv_pow_telescoping (x : ℝ) (hx : 0 < x) (p : ℕ) :
    (p:ℝ)/(x+1)^(p+1) ≤ 1/x^p-1/(x+1)^p := by
  have hxp : 0 < x+1 := by positivity
  have z := one_add_mul_le_pow (a := 1/x) (show -2 ≤ 1/x from (by norm_num : (-2:ℝ) ≤ 0).trans (by positivity)) p
  have he : 1+1/x=(x+1)/x := by field_simp
  rw [he, div_pow] at z
  have z' := (le_div_iff₀ (pow_pos hx p)).mp z
  have hl : (p:ℝ)/(x+1) ≤ (p:ℝ)*(1/x) := by
    rw [← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) hx (by linarith)
  have hh : (1+(p:ℝ)/(x+1))*x^p ≤ (x+1)^p :=
    (mul_le_mul_of_nonneg_right (add_le_add_right hl (1:ℝ)) (pow_nonneg hx.le p)).trans z'
  rw [pow_succ]
  apply (le_sub_iff_add_le).2
  rw [div_mul_eq_div_div_swap, ← add_div, add_comm]
  apply (div_le_div_iff₀ (pow_pos hxp p) (pow_pos hx p)).2
  simpa only [one_mul] using hh

theorem reciprocal_tail_bound (p : ℕ) (hp : 0 < p) :
    (∑' n : ℕ, 1/((n:ℝ)+25)^(p+1)) ≤ 1/((p:ℝ)*24^p) := by
  apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
  intro n
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have step (i : ℕ) : (p:ℝ) * (1/((i:ℝ)+25)^(p+1)) ≤
      1/((i:ℝ)+24)^p-1/((i:ℝ)+25)^p := by
    simpa only [mul_one_div, show ∀ i : ℝ, i+24+1=i+25 by intro; ring]
      using inv_pow_telescoping ((i:ℝ)+24) (by positivity) p
  apply (mul_le_mul_iff_right₀ hp').1
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ range n, (1/((i:ℝ)+24)^p-1/((i:ℝ)+25)^p) :=
      sum_le_sum (fun i _ => step i)
    _ = 1/(24:ℝ)^p-1/((n:ℝ)+24)^p := by
      have hz : ∀ i : ℕ, (i:ℝ)+25=(i+1:ℕ)+24 := by intro; push_cast; ring
      simp_rw [hz]
      simpa only [Nat.cast_zero, zero_add] using
        (Finset.sum_range_sub' (fun i : ℕ => 1/((i:ℝ)+24)^p) n)
    _ ≤ (p:ℝ)*(1/((p:ℝ)*24^p)) := by
      have he : (p:ℝ)*(1/((p:ℝ)*24^p))=1/(24:ℝ)^p := by field_simp
      rw [he]
      exact sub_le_self _ (by positivity)

#print axioms ratio_nonneg_le
#print axioms coeff_decay
#print axioms reciprocal_tail_bound
end VarianceEvenMiddle

namespace VarianceEvenMiddle
open Finset

theorem tail_majorant {g : ℕ → ℝ} {C : ℝ} {p : ℕ} (hp : 0 < p) (hC : 0 ≤ C)
    (hg0 : ∀ n, 0 ≤ g n) (hg : ∀ n, g n ≤ C * (1/((n:ℝ)+25)^(p+1))) :
    Summable g ∧ (∑' n, g n) ≤ C/((p:ℝ)*24^p) := by
  have hs : Summable (fun n : ℕ => 1/((n:ℝ)+25)^(p+1)) := by
    have h := (Real.summable_one_div_nat_pow (p := p+1)).2 (by omega)
    simpa only [Nat.cast_add, Nat.cast_ofNat] using (summable_nat_add_iff 25).2 h
  have hgS := Summable.of_nonneg_of_le hg0 hg (hs.mul_left C)
  have h := Summable.tsum_le_tsum hg hgS (hs.mul_left C)
  rw [tsum_mul_left] at h
  exact ⟨hgS, h.trans (by
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left (reciprocal_tail_bound p hp) hC)⟩

theorem coeff_tails {d : ℝ} (hd : 10 ≤ d) (hd' : d ≤ 32)
    {a : ℕ → ℝ} (ha : ∀ j, a (j+1)=a j*ratio d j) :
    (Summable (fun n : ℕ => |a (n+25)|) ∧
      (∑' n : ℕ, |a (n+25)|) ≤ 24 * |a 24| / 8) ∧
    (Summable (fun n : ℕ => 2*((n:ℝ)+25)* |a (n+25)|) ∧
      (∑' n : ℕ, 2*((n:ℝ)+25)* |a (n+25)|) ≤ 2*24^2* |a 24|/7) := by
  have h (n : ℕ) : |a (n+25)| ≤ |a 24| * 24^9 * (1/((n:ℝ)+25)^9) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat, mul_one_div] using
      (coeff_decay hd hd' ha (j := n+25) (by omega))
  constructor
  · obtain ⟨hs,hb⟩ := tail_majorant (p := 8) (C := |a 24| * 24^9) (by decide) (by positivity)
      (g := fun n => |a (n+25)|) (fun n => abs_nonneg _) h
    refine ⟨hs,hb.trans_eq ?_⟩
    norm_num
    ring
  · have hw (n : ℕ) : 2*((n:ℝ)+25)* |a (n+25)| ≤
        (2* |a 24| * 24^9)*(1/((n:ℝ)+25)^8) := by
      refine (mul_le_mul_of_nonneg_left (h n) (by positivity)).trans_eq ?_
      have hn : 0 < (n:ℝ)+25 := by positivity
      field_simp
    obtain ⟨hs,hb⟩ := tail_majorant (p := 7) (C := 2* |a 24| * 24^9) (by decide)
      (by positivity) (g := fun n => 2*((n:ℝ)+25)* |a (n+25)|) (fun n => by positivity) hw
    refine ⟨hs,hb.trans_eq ?_⟩
    norm_num
    ring

#print axioms coeff_tails
end VarianceEvenMiddle

namespace VarianceEvenMiddle
open Finset

theorem tsum_sub_trunc_bound {f g : ℕ → ℝ} {K : ℝ} (hg : Summable g)
    (hf : ∀ n, |f (n+25)| ≤ g n) (hK : (∑' n, g n) ≤ K) :
    Summable f ∧ |(∑' n, f n) - ∑ n ∈ range 25, f n| ≤ K := by
  have hsN : Summable (fun n : ℕ => ‖f (n+25)‖) :=
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) (by simpa [Real.norm_eq_abs] using hf)
  have hs := (summable_nat_add_iff 25).1 hsN.of_norm
  refine ⟨hs, ?_⟩
  rw [← hs.sum_add_tsum_nat_add 25, add_sub_cancel_left]
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hsN).trans
    ((hsN.tsum_le_tsum (by simpa [Real.norm_eq_abs] using hf) hg).trans hK)

theorem angular_jet_truncation {d : ℝ} (hd : 10 ≤ d) (hd' : d ≤ 32)
    {a : ℕ → ℝ} (ha : ∀ j, a (j+1)=a j*ratio d j) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((Summable fun j : ℕ => a j*x^(2*j)) ∧
      |(∑' j : ℕ, a j*x^(2*j)) - ∑ j ∈ range 25, a j*x^(2*j)| ≤ 24 * |a 24| / 8) ∧
    ((Summable fun j : ℕ => (2*(j:ℝ))*a j*x^(2*j-1)) ∧
      |(∑' j : ℕ, (2*(j:ℝ))*a j*x^(2*j-1)) -
        ∑ j ∈ range 25, (2*(j:ℝ))*a j*x^(2*j-1)| ≤ 2*24^2* |a 24| / 7) := by
  have hp (k : ℕ) : |x^k| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hx0 _)]
    simpa only [one_pow] using pow_le_pow_left₀ hx0 hx1 k
  rcases coeff_tails hd hd' ha with ⟨⟨hs,hS⟩,⟨ht,hT⟩⟩
  constructor
  · apply tsum_sub_trunc_bound hs _ hS
    intro j
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hp _)
  · apply tsum_sub_trunc_bound ht _ hT
    intro j
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*((j+25:ℕ):ℝ))]
    push_cast
    exact mul_le_of_le_one_right (by positivity) (hp _)

#print axioms angular_jet_truncation
end VarianceEvenMiddle
