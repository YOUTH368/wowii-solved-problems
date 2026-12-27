/- SPDX-License-Identifier: MIT -/
import CompositeOddSnakeCover
import CompositeSnakeEdges

namespace CompositeOddDivisorPair
open Finset EPGOrbit EPGGeneral CompositeOddPairPrimitives CompositeSnakePermutations CompositeSnakeEdges CompositeOddSnakeCover
abbrev V (k : ℕ) := ZMod (k+1)

/-- Both closed formulas give actual bijective enumerations of ZMod n. -/
theorem snake_cycle_bijective (k A M : ℕ) (hA : 0<A) (hM : 0<M)
    (hn : k+1=A*M) :
    Function.Bijective (fun z : V k => (snakeIndex A M z.val : V k)) := by
  apply Finite.injective_iff_bijective.mp
  intro x y he
  have hx : x.val<A*M := by rw [←hn]; exact x.val_lt
  have hy : y.val<A*M := by rw [←hn]; exact y.val_lt
  have hxb : snakeIndex A M x.val<k+1 := lt_of_lt_of_le (snake_index_bound hA hM hx) hn.ge
  have hyb : snakeIndex A M y.val<k+1 := lt_of_lt_of_le (snake_index_bound hA hM hy) hn.ge
  have hv := congrArg ZMod.val he
  simp only [ZMod.val_natCast_of_lt hxb,ZMod.val_natCast_of_lt hyb] at hv
  exact (ZMod.val_injective _) (snake_index_injective hA hM hx hy hv)

theorem other_cycle_bijective (k L T : ℕ) (hT : 2*L<T)
    (hn : k+1=T+2*L+1) :
    Function.Bijective (fun z : V k => (otherIndex L T z.val : V k)) := by
  apply Finite.injective_iff_bijective.mp
  intro x y he
  have hx : x.val<T+2*L+1 := by rw [←hn]; exact x.val_lt
  have hy : y.val<T+2*L+1 := by rw [←hn]; exact y.val_lt
  have hxb : otherIndex L T x.val<k+1 := lt_of_lt_of_le (other_index_bound hT hx) hn.ge
  have hyb : otherIndex L T y.val<k+1 := lt_of_lt_of_le (other_index_bound hT hy) hn.ge
  have hv := congrArg ZMod.val he
  simp only [ZMod.val_natCast_of_lt hxb,ZMod.val_natCast_of_lt hyb] at hv
  exact (ZMod.val_injective _) (other_index_injective hT hx hy hv)

/-- Explicit infinite normalized divisor-direction Hamilton decomposition.
The two cycles are the snake and complement closed formulas, with no
external BFM hypothesis. -/
theorem divisor_pair_decomposition (k A M : ℕ)
    (hn : k+1=A*M) (hA : 3≤A) (hM : 3≤M) (hAodd : A%2=1) :
    PairDecomp k (A:V k) 1 := by
  let L := (A-1)/2
  let T := A*(M-1)
  have hL : 0<L := by dsimp [L]; omega
  have hAeq : A=2*L+1 := by dsimp [L]; omega
  have hT : 2*A≤T := by
    have h := Nat.mul_le_mul_left A (show 2≤M-1 by omega)
    simpa [T,mul_comm] using h
  have hN : k+1=T+A := by
    rw [hn]
    dsimp [T]
    have he : M-1+1=M := by omega
    have hh := congrArg (fun x => A*x) he
    rw [Nat.mul_succ] at hh
    exact hh.symm
  have hTL : 2*L<T := by omega
  have hTL' : 2*L+1<T := by omega
  have hn' : k+1=T+2*L+1 := by omega
  refine natural_cover_pair k A T hA hT hN (snakeIndex A M) (otherIndex L T)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have hh : i<A*M := by omega
    exact lt_of_lt_of_le (snake_index_bound (by omega) (by omega) hh) hn.ge
  · intro i hi
    have hh : i<T+2*L+1 := by omega
    exact lt_of_lt_of_le (other_index_bound hTL hh) hn'.ge
  · exact snake_cycle_bijective k A M (by omega) (by omega) hn
  · exact other_cycle_bijective k L T hTL hn'
  · intro i hi
    exact snake_edge_class A M T (k+1) i (by omega) hAodd (by omega) rfl hn hi
  · intro i hi
    rw [hAeq]
    exact other_edge_class L T (k+1) i hL hTL' (by omega) hi


#print axioms snake_cycle_bijective
#print axioms other_cycle_bijective
#print axioms divisor_pair_decomposition
end CompositeOddDivisorPair
