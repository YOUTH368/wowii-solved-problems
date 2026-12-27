/- SPDX-License-Identifier: MIT -/
import CompositeAllNonzeroBase
import CompositeColoredTransport
import CompositeOddGridCoordinates

namespace CompositeOddGridParameters
open CompositeOddPairPrimitives CompositeColoredGrid CompositeColoredTransport CompositeOddGridCoordinates

/-- For a connected pair of folded directions, division by the gcd
of the first gives an odd row count and a coprime column generator.
The second direction is necessarily coprime to the row count. -/
theorem connected_grid_parameters (k a b : ℕ) (hodd : (k+1)%2=1)
    (ha : 0 < a) (hfold : 2*a < k+1) (hnu : ¬(k+1).Coprime a)
    (hg : (k+1).gcd (a.gcd b)=1) :
    ∃ A m d : ℕ, 3 ≤ A ∧ A%2=1 ∧ 3 ≤ m ∧ m%2=1 ∧
      0 < d ∧ 2*d < m ∧ k+1=A*m ∧ a=A*d ∧ m.Coprime d ∧ A.Coprime b := by
  let n:=k+1
  let A:=n.gcd a
  let m:=n/A
  let d:=a/A
  have hAp : 0<A := Nat.gcd_pos_of_pos_left _ (by dsimp [n]; omega)
  have hA1 : A≠1 := hnu
  have hn : k+1=A*m := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n a)).symm
  have he : a=A*d := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n a)).symm
  have hmod := congrArg (fun z : ℕ=>z%2) hn
  rw [Nat.mul_mod,hodd] at hmod
  have hAo : A%2=1 := by
    by_contra h
    rw [show A%2=0 by omega,zero_mul,Nat.zero_mod] at hmod
    omega
  have hmo : m%2=1 := by
    by_contra h
    rw [show m%2=0 by omega,mul_zero,Nat.zero_mod] at hmod
    omega
  have hd : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,mul_zero] at he
    omega
  have hdm : 2*d < m := (Nat.mul_lt_mul_left hAp).mp (by
    calc
      A*(2*d)=2*(A*d) := by ring
      _=2*a := by rw [←he]
      _ < k+1 := hfold
      _=A*m := hn)
  have hAb : A.Coprime b := by
    change (n.gcd a).gcd b=1
    rw [Nat.gcd_assoc]
    exact hg
  exact ⟨A,m,d,by omega,hAo,by omega,hmo,hd,hdm,hn,he,
    Nat.coprime_div_gcd_div_gcd hAp,hAb⟩

theorem grid_twist_parameters (k a b : ℕ) (hodd : (k+1)%2=1)
    (ha : 0 < a) (hfold : 2*a < k+1) (hnu : ¬(k+1).Coprime a)
    (hg : (k+1).gcd (a.gcd b)=1) :
    ∃ A m d : ℕ, ∃ c : Fin m, 3 ≤ A ∧ A%2=1 ∧ 3 ≤ m ∧ m%2=1 ∧
      0 < d ∧ 2*d < m ∧ k+1=A*m ∧ a=A*d ∧ m.Coprime d ∧ A.Coprime b ∧ d*c.val ≡ b [MOD m] := by
  obtain ⟨A,m,d,hA,hAo,hm,hmo,hd,hdm,hn,he,hco,hAb⟩ := connected_grid_parameters k a b hodd ha hfold hnu hg
  obtain ⟨c,hc⟩ := general_twist_exists m d b (by omega) hco
  exact ⟨A,m,d,c,hA,hAo,hm,hmo,hd,hdm,hn,he,hco,hAb,hc⟩

#print axioms connected_grid_parameters
#print axioms grid_twist_parameters
end CompositeOddGridParameters
