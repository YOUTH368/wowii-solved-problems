import CompositeSnakePermutations
import CompositeSnakeEdges
import CompositeSnakeCover

namespace CompositeDivisorPair
open CompositeUnitNormalize CompositeSnakePermutations CompositeSnakeEdges
open CompositeSnakeCover

/-- Explicit infinite normalized divisor-direction Hamilton decomposition.
The two cycles are the snake and complement closed formulas, with no
external BFM hypothesis. -/
theorem divisor_pair_decomposition (k A M : ℕ)
    (hn : 4*k+1=A*M) (hA : 3≤A) (hM : 3≤M) (hAodd : A%2=1) :
    PairDecomp k (A:CompositeUnitNormalize.V k) 1 := by
  let L := (A-1)/2
  let T := A*(M-1)
  have hL : 0<L := by dsimp [L]; omega
  have hAeq : A=2*L+1 := by dsimp [L]; omega
  have hT : 2*A≤T := by
    have h := Nat.mul_le_mul_left A (show 2≤M-1 by omega)
    simpa [T,mul_comm] using h
  have hN : 4*k+1=T+A := by
    rw [hn]
    dsimp [T]
    have he : M-1+1=M := by omega
    have hh := congrArg (fun x => A*x) he
    rw [Nat.mul_succ] at hh
    exact hh.symm
  have hTL : 2*L<T := by omega
  have hTL' : 2*L+1<T := by omega
  have hn' : 4*k+1=T+2*L+1 := by omega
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
    exact snake_edge_class A M T (4*k+1) i (by omega) hAodd (by omega) rfl hn hi
  · intro i hi
    rw [hAeq]
    exact other_edge_class L T (4*k+1) i hL hTL' (by omega) hi

/-- The oddness of the divisor follows automatically from the actual EPG
modulus n=4k+1. -/
theorem divisor_pair_decomposition_auto (k A M : ℕ)
    (hn : 4*k+1=A*M) (hA : 3≤A) (hM : 3≤M) :
    PairDecomp k (A:CompositeUnitNormalize.V k) 1 := by
  have hAo : A%2=1 := by
    have hm := congrArg (fun n : ℕ => n%2) hn
    change (4*k+1)%2=(A*M)%2 at hm
    rw [Nat.mul_mod,show (4*k+1)%2=1 by omega] at hm
    by_contra hne
    have hz : A%2=0 := by omega
    rw [hz,zero_mul,Nat.zero_mod] at hm
    exact Nat.one_ne_zero hm
  exact divisor_pair_decomposition k A M hn hA hM hAo

/-- Scaling the explicit normalized pair by any unit gives the corresponding
actual two-orbit decomposition. This is an infinite non-conditional Lean
subclass of the one-unit pair property. -/
theorem divisor_pair_scaled (k A M : ℕ)
    (hn : 4*k+1=A*M) (hA : 3≤A) (hM : 3≤M) (hAodd : A%2=1)
    (u : (CompositeUnitNormalize.V k)ˣ) :
    PairDecomp k ((A:CompositeUnitNormalize.V k)*(u:CompositeUnitNormalize.V k)) u := by
  have h := pair_mulUnit u (divisor_pair_decomposition k A M hn hA hM hAodd)
  simpa only [one_mul] using h

#print axioms divisor_pair_decomposition
#print axioms divisor_pair_decomposition_auto
#print axioms divisor_pair_scaled

end CompositeDivisorPair
