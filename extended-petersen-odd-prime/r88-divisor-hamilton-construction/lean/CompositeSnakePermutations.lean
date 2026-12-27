import CompositeUnitNormalize

namespace CompositeSnakePermutations
open Finset EPGGeneral EPGOrbit CompositeUnitNormalize
abbrev V (k : ℕ) := ZMod (4*k+1)

/-- Column order alternates with row parity in the snake cycle. -/
def snakeIndex (A M i : ℕ) : ℕ :=
  i/M + A*(if (i/M)%2=0 then i%M else M-1-i%M)

/-- Complement cycle: consecutive quadruples along top/bottom rows, then
the long middle interval. A=2L+1, T=(M−1)A. -/
def otherIndex (L T i : ℕ) : ℕ :=
  if i<4*L then
    if i%4=0 then 2*(i/4)
    else if i%4=1 then 2*(i/4)+1
    else if i%4=2 then T+2*(i/4)+1
    else T+2*(i/4)+2
  else 2*L+(i-4*L)

theorem snake_index_bound {A M i : ℕ} (_hA : 0<A) (hM : 0<M)
    (hi : i<A*M) : snakeIndex A M i<A*M := by
  have hr : i/M<A := (Nat.div_lt_iff_lt_mul hM).mpr hi
  have hc := Nat.mod_lt i hM
  let j := if (i/M)%2=0 then i%M else M-1-i%M
  have hj : j<M := by dsimp [j]; split <;> omega
  change i/M+A*j<A*M
  have h1 : A*(j+1) ≤ A*M := Nat.mul_le_mul_left A (by omega)
  rw [Nat.mul_succ] at h1
  omega

theorem snake_index_injective {A M i j : ℕ} (hA : 0<A) (hM : 0<M)
    (hi : i<A*M) (hj : j<A*M)
    (he : snakeIndex A M i=snakeIndex A M j) : i=j := by
  have hri : i/M<A := (Nat.div_lt_iff_lt_mul hM).mpr hi
  have hrj : j/M<A := (Nat.div_lt_iff_lt_mul hM).mpr hj
  have hci := Nat.mod_lt i hM
  have hcj := Nat.mod_lt j hM
  let c := fun x => if (x/M)%2=0 then x%M else M-1-x%M
  change i/M+A*c i=j/M+A*c j at he
  have hmod := congrArg (fun x => x%A) he
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hri,Nat.mod_eq_of_lt hrj] at hmod
  have hcv : c i=c j := Nat.eq_of_mul_eq_mul_left hA (by omega : A*c i=A*c j)
  have hcol : i%M=j%M := by
    dsimp only [c] at hcv
    rw [hmod] at hcv
    split at hcv <;> omega
  have h1 := Nat.mod_add_div i M
  have h2 := Nat.mod_add_div j M
  rw [hmod,hcol] at h1
  omega

theorem other_index_bound {L T i : ℕ} (_hT : 2*L<T) (hi : i<T+2*L+1) :
    otherIndex L T i<T+2*L+1 := by
  unfold otherIndex
  split <;> rename_i h
  · split <;> try omega
    split <;> try omega
    split <;> omega
  · omega

theorem other_index_injective {L T i j : ℕ} (hT : 2*L<T)
    (hi : i<T+2*L+1) (hj : j<T+2*L+1)
    (he : otherIndex L T i=otherIndex L T j) : i=j := by
  have ri : i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3 := by omega
  have rj : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
  by_cases hip : i<4*L <;> by_cases hjp : j<4*L <;>
    rcases ri with ri|ri|ri|ri <;> rcases rj with rj|rj|rj|rj <;>
    simp [otherIndex,hip,hjp,ri,rj] at he <;> omega

/-- Both closed formulas give actual bijective enumerations of ZMod n. -/
theorem snake_cycle_bijective (k A M : ℕ) (hA : 0<A) (hM : 0<M)
    (hn : 4*k+1=A*M) :
    Function.Bijective (fun z : V k => (snakeIndex A M z.val : V k)) := by
  apply Finite.injective_iff_bijective.mp
  intro x y he
  have hx : x.val<A*M := by rw [←hn]; exact x.val_lt
  have hy : y.val<A*M := by rw [←hn]; exact y.val_lt
  have hxb : snakeIndex A M x.val<4*k+1 := lt_of_lt_of_le (snake_index_bound hA hM hx) hn.ge
  have hyb : snakeIndex A M y.val<4*k+1 := lt_of_lt_of_le (snake_index_bound hA hM hy) hn.ge
  have hv := congrArg ZMod.val he
  simp only [ZMod.val_natCast_of_lt hxb,ZMod.val_natCast_of_lt hyb] at hv
  exact (ZMod.val_injective _) (snake_index_injective hA hM hx hy hv)

theorem other_cycle_bijective (k L T : ℕ) (hT : 2*L<T)
    (hn : 4*k+1=T+2*L+1) :
    Function.Bijective (fun z : V k => (otherIndex L T z.val : V k)) := by
  apply Finite.injective_iff_bijective.mp
  intro x y he
  have hx : x.val<T+2*L+1 := by rw [←hn]; exact x.val_lt
  have hy : y.val<T+2*L+1 := by rw [←hn]; exact y.val_lt
  have hxb : otherIndex L T x.val<4*k+1 := lt_of_lt_of_le (other_index_bound hT hx) hn.ge
  have hyb : otherIndex L T y.val<4*k+1 := lt_of_lt_of_le (other_index_bound hT hy) hn.ge
  have hv := congrArg ZMod.val he
  simp only [ZMod.val_natCast_of_lt hxb,ZMod.val_natCast_of_lt hyb] at hv
  exact (ZMod.val_injective _) (other_index_injective hT hx hy hv)

#print axioms snake_index_bound
#print axioms snake_index_injective
#print axioms other_index_bound
#print axioms other_index_injective
#print axioms snake_cycle_bijective
#print axioms other_cycle_bijective
end CompositeSnakePermutations
