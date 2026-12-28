/- SPDX-License-Identifier: MIT -/
import Mathlib.Algebra.Ring.Parity
namespace ThreeMCapacity

def crossCount (q δ : ℕ) : ℕ := (q-3*δ)/2
def unitCost (c q δ : ℕ) : ℕ := (c+q)/2-crossCount q δ

theorem cross_bounds (q δ : ℕ) :
    2*crossCount q δ≤q ∧
    2*crossCount q δ≤q-δ ∧ q≤2*crossCount q δ+1+3*δ := by
  unfold crossCount
  omega

theorem cost_formula {c q δ : ℕ} (hq : q≤c) (hpar : c%2=q%2) :
    2*unitCost c q δ + 2*crossCount q δ = c+q ∧ unitCost c q δ≤c := by
  unfold unitCost
  have h:= (cross_bounds q δ).1
  omega

/-- All capacity constraints in the paper. -/
theorem capacities {m k F Q A0 B0 C0 a b c u q δ : ℕ}
    (hn : 3*m=4*k+1) (hF : 4*m<5*F) (hQ : 4*m+2*Q≤5*F+2)
    (hA : 2*A0=F) (hB : B0+F=m) (hC : 2*C0+F+1=m)
    (ha : a≤A0) (hb : b≤B0) (hc : c≤C0)
    (hx : a+b+c+u=k) (hδ : δ+a+c=A0+C0)
    (hq : q≤c) (hqQ : q+c≤Q+C0) (hpar : c%2=q%2) :
    unitCost c q δ≤u ∧
    a≤2*(b+(u-unitCost c q δ)) ∧ b≤a+(u-unitCost c q δ) := by
  obtain ⟨h1,h2⟩:=cost_formula (δ:=δ) hq hpar
  obtain ⟨_,_,h3⟩:=cross_bounds q δ
  omega

#print axioms cross_bounds
#print axioms cost_formula
#print axioms capacities
end ThreeMCapacity
