/- SPDX-License-Identifier: MIT -/
import CompositeNonparallelBase
import CompositeParallelBase

namespace CompositeAllNonzeroBase
open CompositeColoredGrid CompositeNonparallelBase CompositeParallelBase

/-- Every odd-order nonzero twist admits a tagged one-row Hamilton pair
with a nonempty horizontal seam set in each cycle. This includes
geometrically parallel copies with separate edge tags. The zero twist
requires a Cartesian base instead. -/
theorem odd_nonzero_colored_base (m : ℕ) [NeZero m] (hm : 3 ≤ m) (hodd : m%2=1)
    (c : Fin m) (hc0 : c.val≠0) :
    ∃ P : ColoredPair 1 m c,HasHSeam P.first ∧ HasHSeam P.second := by
  by_cases hc1 : c.val=1
  · exact ⟨parallelBase m hm c false hc1,parallelBothSeams m hm c false hc1⟩
  by_cases hcn : c.val+1=m
  · exact ⟨parallelBase m hm c true hcn,parallelBothSeams m hm c true hcn⟩
  have hn0 : (c.val:ZMod m)≠0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt c.isLt,ZMod.val_zero] at hv
    exact hc0 hv
  have hn1 : (c.val:ZMod m)≠1 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt c.isLt,ZMod.val_one'' (by omega)] at hv
    exact hc1 hv
  have hnn1 : (c.val:ZMod m)≠ -1 := by
    intro h
    have he : ((c.val+1:ℕ):ZMod m)=0 := by rw [Nat.cast_add,Nat.cast_one,h,neg_add_cancel]
    have hh := (ZMod.natCast_eq_zero_iff (c.val+1) m).mp he
    have hle : m≤c.val+1 := Nat.le_of_dvd (by omega) hh
    exact hcn (by have := c.isLt; omega)
  exact odd_base_nonparallel m hm hodd c hn0 hn1 hnn1

#print axioms odd_nonzero_colored_base
end CompositeAllNonzeroBase
