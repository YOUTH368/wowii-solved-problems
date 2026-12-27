/- SPDX-License-Identifier: MIT -/
import Std
namespace Problem14

def dot2 (a b u v : Bool) : Bool := (a && u) != (b && v)
def Nonsingular2 (a b c d : Bool) : Prop :=
  ∀ u v : Bool, dot2 a b u v=false → dot2 c d u v=false → u=false ∧ v=false

/-- In the two-odd-vertices hard case, equal row and column
parities are forced by the complete incidence of positive even vertices.
A nonsingular 2x2 Boolean adjacency with these equalities is one of the
two permutation matrices; in particular both row/column parities are odd. -/
theorem nonsingular2_equal_parities (a b c d : Bool)
    (h : Nonsingular2 a b c d)
    (hr : (a != b)=(c != d)) (hc : (a != c)=(b != d)) :
    a=d ∧ b=c ∧ (a != b)=true := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [Nonsingular2,dot2] <;>
    first
      | exact False.elim (by have H := h true true <;> simp_all)
      | exact False.elim (by have H := h true false <;> simp_all)
      | exact False.elim (by have H := h false true <;> simp_all)

#print axioms nonsingular2_equal_parities
end Problem14
