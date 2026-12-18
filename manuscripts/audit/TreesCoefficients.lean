/-
SPDX-License-Identifier: MIT
Integer certificates for the asymptotic coefficients. The upper implication
uses as input a near-optimal ruler, supplied in the paper by Singer and PNT.
-/
import TreesLower
import TreesUpper
open scoped BigOperators
namespace CaterpillarTwins.Refined

private theorem square_sum {p q a b y : ℕ}
    (hp : p^2 ≤ a^2*y) (hq : q^2 ≤ b^2*y) :
    (p+q)^2 ≤ (a+b)^2*y := by
  have hcross : p*q ≤ a*b*y := by
    by_contra h
    have hneg := Nat.mul_lt_mul_of_lt_of_lt (not_le.mp h) (not_le.mp h)
    have hprod := Nat.mul_le_mul hp hq
    linarith only [hneg,hprod]
  linarith only [hp,hq,hcross]

/-- For fixed t ≥ 1 the right coefficient tends to 4 as t increases,
i.e. the lower coefficient for M/n^(2/3) tends to 4^(-1/3). -/
theorem lower_coefficient {s M t n : ℕ} (w : Fin s → ℕ) (hs : 0<s)
    (h : ¬ hasTwins (cat w) (M+1)) (hn : n = s + ∑ i, w i)
    (ht : 1 ≤ t) (hn' : 2*(t^2+1)*t + 5*t^2+3 < n) :
    (t*n)^2 ≤ (2*t+10)^2*M^3 := by
  have hbound := strong_lower_bound w hs h
  rw [← hn] at hbound
  have htM : t^2 ≤ M := by
    by_contra hh
    have hm := not_le.mp hh
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm.le)
      (Nat.pow_le_pow_left (Nat.add_le_add_right hm.le 1) 2)
    have h2 : 2*(t^2+1)*t < n-(5*M+3) := by omega
    have h3 := Nat.mul_lt_mul_of_lt_of_lt h2 h2
    linarith only [h3,h1,hbound]
  have htm : t ≤ M := by nlinarith
  have hU : (t*(n-(5*M+3)))^2 ≤ (2*(t+1))^2*M^3 := by
    rw [mul_pow]
    have haux : t*(M+1) ≤ (t+1)*M := by linarith
    calc
      _ ≤ t^2 * (4*M*(M+1)^2) := Nat.mul_le_mul_left _ hbound
      _ = 4*M*(t*(M+1))^2 := by ring
      _ ≤ 4*M*((t+1)*M)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left haux 2)
      _ = _ := by ring
  have hV : (t*(5*M+3))^2 ≤ 8^2*M^3 := by
    rw [mul_pow]
    calc
      _ ≤ M*(8*M)^2 := Nat.mul_le_mul htM (Nat.pow_le_pow_left (by omega) 2)
      _ = _ := by ring
  have hstep : t*n ≤ t*(n-(5*M+3)) + t*(5*M+3) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have hresult := square_sum hU hV
  rw [show 2*(t+1)+8=2*t+10 by omega] at hresult
  exact (Nat.pow_le_pow_left hstep 2).trans hresult

/-- A ruler with p+1 marks, spine size p²+p+1, and
n^(1/3) ≤ p ≤ (1+1/t)n^(1/3) gives the upper coefficient
((3t+5)(t+1)^2)/(2t^3), tending to 3/2. -/
theorem upper_coefficient {n p t : ℕ} (ht : 1 ≤ t) (htp : t ≤ p)
    (hs : p^2+p+1 ≤ n) (hn : n ≤ p^3)
    (hnear : t^3*p^3 ≤ (t+1)^3*n)
    (e : Fin (p+1) ↪ Fin (p^2+p+1)) (hu : Rulers.UniqueDistances e) :
    ∃ w : Fin (p^2+p+1) → ℕ, p^2+p+1+(∑ i, w i) = n ∧
      ∀ m, hasTwins (cat w) m →
        (2*t^3*m)^3 ≤ ((3*t+5)*(t+1)^2)^3*n^2 := by
  obtain ⟨w,hw,hm⟩ := Rulers.distribute_on_ruler (by omega) hs e hu
  refine ⟨w,hw,?_⟩
  intro m h
  have hq : (n-(p^2+p+1)+(p+1)-1)/(p+1) ≤ p^2 := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have h1 : n-(p^2+p+1)+(p+1)-1 ≤ p^3+p := by omega
    nlinarith
  have h0 := hm m h
  have h1 : 2*m ≤ 3*p^2 + p + 4 := by omega
  have h2 : 2*t*m ≤ (3*t+5)*p^2 := by
    have h3 := Nat.mul_le_mul_left t h1
    have h4 := Nat.mul_le_mul_right p htp
    nlinarith
  calc
    _ = (2*t*m)^3 * (t^3)^2 := by ring
    _ ≤ ((3*t+5)*p^2)^3 * (t^3)^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 3)
    _ = (3*t+5)^3 * (t^3*p^3)^2 := by ring
    _ ≤ (3*t+5)^3 * ((t+1)^3*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnear 2)
    _ = _ := by ring

#print axioms lower_coefficient
#print axioms upper_coefficient
end CaterpillarTwins.Refined

