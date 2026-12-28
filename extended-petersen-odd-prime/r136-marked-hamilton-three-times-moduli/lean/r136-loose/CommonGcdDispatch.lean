/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Ring.Parity
namespace CommonGcdDispatch

theorem odd_factor {n d L:ℕ} (hn:n=d*L) (ho:n%2=1) : d%2=1∧L%2=1 := by
  rw [hn,Nat.mul_mod] at ho
  by_cases hd:d%2=0
  · simp [hd] at ho
  · have hd':d%2=1:=by omega
    simp [hd'] at ho
    exact ⟨hd',ho⟩

theorem gcd_cases {L a:ℕ} (ho:L%2=1) :
    a.gcd L=L ∨ a.gcd L=1 ∨ a.gcd L=3 ∨
      (5≤a.gcd L ∧ 3*a.gcd L≤L ∧ (a.gcd L)%2=1) := by
  let g:=a.gcd L
  have hg:g∣L:=Nat.gcd_dvd_right _ _
  obtain ⟨t,ht⟩:=hg
  have hpar:=odd_factor ht ho
  by_cases h:g=L
  · exact Or.inl h
  by_cases h1:g=1
  · exact Or.inr (Or.inl h1)
  by_cases h3:g=3
  · exact Or.inr (Or.inr (Or.inl h3))
  have ht':3≤t:=by
    by_contra! hlt
    have ht1:t=1:=by omega
    exact h (by simpa [ht1] using ht.symm)
  have hprod:3*g≤L:=by
    rw [ht]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left g ht'
  exact Or.inr (Or.inr (Or.inr ⟨by omega,hprod,hpar.1⟩))

/-- Division by the common folded gcd yields two distinct generating
row directions, and the row size must be at least five. -/
theorem normalize {n a b c d:ℕ} (hn:0<n) (ho:n%2=1)
    (hb:0<b) (hc:0<c) (hbf:2*b<n) (hcf:2*c<n) (hbc:b≠c)
    (hdb:n.gcd b=d) (hdc:n.gcd c=d) (ha:a.Coprime d) :
    ∃L B C:ℕ,n=d*L ∧ b=d*B ∧ c=d*C ∧
      0<d ∧ d%2=1 ∧ 5≤L ∧ L%2=1 ∧
      d.Coprime a ∧ B.Coprime L ∧ C.Coprime L ∧
      0<B ∧ 0<C ∧ 2*B<L ∧ 2*C<L ∧ B≠C := by
  have hd:0<d:=by rw [←hdb];exact Nat.gcd_pos_of_pos_left b hn
  obtain ⟨L,hL⟩:d∣n:=hdb ▸ Nat.gcd_dvd_left n b
  obtain ⟨B,hB⟩:d∣b:=hdb ▸ Nat.gcd_dvd_right n b
  obtain ⟨C,hC⟩:d∣c:=hdc ▸ Nat.gcd_dvd_right n c
  have hpar:=odd_factor hL ho
  have hBp:0<B:=by
    by_contra! h
    have he:B=0:=by omega
    rw [he,Nat.mul_zero] at hB
    omega
  have hCp:0<C:=by
    by_contra! h
    have he:C=0:=by omega
    rw [he,Nat.mul_zero] at hC
    omega
  have hBf:2*B<L:=by
    rw [hL,hB,←Nat.mul_assoc,Nat.mul_comm 2 d,Nat.mul_assoc] at hbf
    exact Nat.lt_of_mul_lt_mul_left hbf
  have hCf:2*C<L:=by
    rw [hL,hC,←Nat.mul_assoc,Nat.mul_comm 2 d,Nat.mul_assoc] at hcf
    exact Nat.lt_of_mul_lt_mul_left hcf
  have hBC:B≠C:=by intro he;exact hbc (by rw [hB,hC,he])
  have hLc:5≤L:=by omega
  have hBcop:B.Coprime L:=by
    rw [hL,hB,Nat.gcd_mul_left] at hdb
    have hh:d*(L.gcd B)=d*1:=by simpa using hdb
    exact Nat.Coprime.symm (Nat.eq_of_mul_eq_mul_left hd hh)
  have hCcop:C.Coprime L:=by
    rw [hL,hC,Nat.gcd_mul_left] at hdc
    have hh:d*(L.gcd C)=d*1:=by simpa using hdc
    exact Nat.Coprime.symm (Nat.eq_of_mul_eq_mul_left hd hh)
  exact ⟨L,B,C,hL,hB,hC,hd,hpar.1,hLc,hpar.2,ha.symm,hBcop,hCcop,hBp,hCp,hBf,hCf,hBC⟩

#print axioms odd_factor
#print axioms gcd_cases
#print axioms normalize
end CommonGcdDispatch
