/- SPDX-License-Identifier: MIT -/
import CompositeOddGridParameters
import CompositeGridLiftPair

namespace CompositeOddNonzeroGrid
open CompositeColoredGrid CompositeAllNonzeroBase CompositeGridLiftPair

/-- The nonzero twist case closes for all odd row and column counts
at least 3, by one general seam expansion of a tagged one-row base. -/
theorem odd_nonzero_grid (A m : ℕ) (hA : 3 ≤ A) (hAo : A%2=1)
    (hm : 3 ≤ m) (hmo : m%2=1) (c : Fin m) (hc0 : c.val≠0) :
    ∃ P : ColoredPair A m c,HasHSeam P.first ∧ HasHSeam P.second := by
  let : NeZero m := ⟨by omega⟩
  obtain ⟨P,hP⟩ := odd_nonzero_colored_base m hm hmo c hc0
  let R := A-1
  have hR : R%2=0 := by dsimp [R]; omega
  have hR0 : 0 < R := by dsimp [R]; omega
  obtain ⟨Q,hQ,_,_⟩ := lift_colored_pair (A:=1) (by decide) hm P (by omega) hP R hR hR0
  have he : 1+R=A := by dsimp [R]; omega
  exact he ▸ (show ∃ Q : ColoredPair (1+R) m c,HasHSeam Q.first ∧ HasHSeam Q.second from ⟨Q,hQ⟩)

#print axioms odd_nonzero_grid
end CompositeOddNonzeroGrid
