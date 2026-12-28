/- SPDX-License-Identifier: MIT -/
import Mathlib.Tactic

namespace ThreeSupportCounts

/-- Eight support-type multiplicities on a three-element prime universe.
The letters a,b,c are singleton types, d,e,f are AB,AC,BC,
g is ABC and u is empty. -/
def total (a b c d e f g u : ℕ) : ℕ := a+b+c+d+e+f+g+u

def Multi (d e f g : ℕ) : ℕ := d+e+f+g

def Deficit (a b c d e f g : ℕ) : ℕ := g+(d-c)+(e-b)+(f-a)

def Residual (a b c d e f g u : ℕ) : ℕ := u-Deficit a b c d e f g

def ResidualSingles (a b c d e f : ℕ) : ℕ := (a-f)+(b-e)+(c-d)

/-- The exact unit requirement after pairing each double support with as
many complementary singleton supports as possible. -/
theorem deficit_le_units (a b c d e f g u t : ℕ)
    (hA : 2*(a+d+e+g)+t≤total a b c d e f g u)
    (hB : 2*(b+d+f+g)+t≤total a b c d e f g u)
    (hC : 2*(c+e+f+g)+t≤total a b c d e f g u)
    (hM : 2*Multi d e f g+t≤total a b c d e f g u)
    (hg : g+t≤u) :
    Deficit a b c d e f g+t≤u := by
  unfold total Multi Deficit at *
  by_cases hd : c≤d <;> by_cases he : b≤e <;> by_cases hf : a≤f <;> omega

/-- All multis are consumed, together with exactly one partner each. -/
theorem residual_card (a b c d e f g u t : ℕ)
    (hu : Deficit a b c d e f g+t≤u) :
    ResidualSingles a b c d e f + Residual a b c d e f g u =
      total a b c d e f g u-2*Multi d e f g := by
  unfold ResidualSingles Residual Deficit total Multi at *
  by_cases hd : c≤d <;> by_cases he : b≤e <;> by_cases hf : a≤f <;> omega

/-- Each residual singleton class meets the same half-cardinality bound
by the original prime capacities. -/
theorem residual_class_caps (a b c d e f g u t : ℕ)
    (hA : 2*(a+d+e+g)+t≤total a b c d e f g u)
    (hB : 2*(b+d+f+g)+t≤total a b c d e f g u)
    (hC : 2*(c+e+f+g)+t≤total a b c d e f g u)
    (hM : 2*Multi d e f g+t≤total a b c d e f g u) :
    2*(a-f)+t≤total a b c d e f g u-2*Multi d e f g ∧
    2*(b-e)+t≤total a b c d e f g u-2*Multi d e f g ∧
    2*(c-d)+t≤total a b c d e f g u-2*Multi d e f g := by
  unfold total Multi at *
  omega

/-- The residual has the correct parity reserve. -/
theorem residual_parity (a b c d e f g u : ℕ)
    (hu : Deficit a b c d e f g+total a b c d e f g u%2≤u) :
    ∃ m, ResidualSingles a b c d e f + Residual a b c d e f g u =
      2*m+total a b c d e f g u%2 ∧
      total a b c d e f g u%2≤Residual a b c d e f g u := by
  have he := residual_card a b c d e f g u _ hu
  refine ⟨(total a b c d e f g u-2*Multi d e f g)/2,?_⟩
  unfold ResidualSingles Residual Deficit total Multi at *
  by_cases hd : c≤d <;> by_cases he' : b≤e <;> by_cases hf : a≤f <;> omega

#print axioms deficit_le_units
#print axioms residual_card
#print axioms residual_class_caps
#print axioms residual_parity
end ThreeSupportCounts
