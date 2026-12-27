/- SPDX-License-Identifier: MIT -/
import CompositeExactParityCapacity
import Mathlib.RingTheory.Radical.NatInt

namespace CompositeFixedRadicalCapacity
open Finset CompositeExactParityCapacity
def radical (n : ℕ) := ∏ p∈n.primeFactors,p
def totientRadical (n : ℕ) := ∏ p∈n.primeFactors,(p-1)

theorem radical_dvd (n : ℕ) : radical n ∣ n := Nat.prod_primeFactors_dvd n

theorem radical_pos (n : ℕ) : 0 < radical n := by
  unfold radical
  exact prod_pos (fun p hp=> (Nat.prime_of_mem_primeFactors hp).pos)

theorem radical_totient (n : ℕ) : n.totient * radical n = n * totientRadical n := by
  obtain ⟨M,hM⟩ := radical_dvd n
  have hφ : n.totient=M*totientRadical n := by
    rw [Nat.totient_eq_div_primeFactors_mul]
    change n / radical n * totientRadical n = _
    have hh : n / radical n=M := by
      calc
        n / radical n = (radical n*M)/radical n := congrArg (fun x=>x/radical n) hM
        _ = M := Nat.mul_div_cancel_left M (radical_pos n)
    rw [hh]
  calc
    n.totient*radical n = M*totientRadical n*radical n := by rw [hφ]
    _ = (radical n*M)*totientRadical n := by ring
    _ = n*totientRadical n := by exact congrArg (fun x=>x*totientRadical n) hM.symm

theorem imbalance_le_radical (n : ℕ) : imbalance n ≤ radical n := by
  unfold imbalance radical
  split
  · omega
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun p hp=>(Nat.prime_of_mem_primeFactors hp).two_le)

theorem radical_coprime (n a D : ℕ) ( _hn : 0<n) (hodd : n%2=1)
    (hD : D=radical n) (ha : a%D=1 ∨ a%D=2) : n.Coprime a := by
  by_contra! hnc
  obtain ⟨p,hp,hdn,hda⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hm := Nat.mem_primeFactors.mpr ⟨hp,hdn,by omega⟩
  have hpD : p∣D := by
    rw [hD,radical]
    exact Finset.dvd_prod_of_mem _ hm
  have hpd : p∣a%D := by
    rw [Nat.mod_eq_sub_mul_div]
    exact Nat.dvd_sub hda (dvd_mul_of_dvd_left hpD _)
  rcases ha with h|h
  · rw [h] at hpd
    exact hp.not_dvd_one hpd
  · rw [h] at hpd
    have he : p=2 := (Nat.dvd_prime Nat.prime_two).mp hpd |>.resolve_left hp.ne_one
    subst p
    have hz := Nat.mod_eq_zero_of_dvd hdn
    omega

theorem radical_capacity (k D : ℕ) (hD : D=radical (4*k+1))
    (hk : D*D≤k) (hdensity : D<2*totientRadical (4*k+1)) :
    2*k+2*(k/(16*D))+imbalance (4*k+1) ≤ (4*k+1).totient := by
  have hDp : 0<D := hD ▸ radical_pos _
  obtain ⟨M,hM⟩ := hD.symm ▸ radical_dvd (4*k+1)
  have hφ : (4*k+1).totient=M*totientRadical (4*k+1) := by
    rw [Nat.totient_eq_div_primeFactors_mul]
    change (4*k+1)/radical (4*k+1)*totientRadical (4*k+1) = _
    rw [←hD]
    have hh : (4*k+1)/D=M := by
      calc
        (4*k+1)/D = (D*M)/D := congrArg (fun x=>x/D) hM
        _ = M := Nat.mul_div_cancel_left M hDp
    rw [hh]
  have hins := imbalance_le_radical (4*k+1)
  rw [←hD] at hins
  have hslack : 4*k+1+M ≤ 2*(4*k+1).totient := by
    rw [hφ, ←mul_assoc, mul_comm 2 M, mul_assoc]
    calc
      4*k+1+M = M*(D+1) := by rw [hM]; ring
      _ ≤ M*(2*totientRadical (4*k+1)) := Nat.mul_le_mul_left _ (by omega)
  have hdiv : k/(16*D)*(16*D) ≤ k := Nat.div_mul_le_self _ _
  have hL : 8*(k/(16*D)) ≤ M := by
    apply Nat.le_of_mul_le_mul_right (c:=D) 
    · nlinarith [hM,hdiv]
    · exact hDp
  have hB : 4*D ≤ M := by
    apply Nat.le_of_mul_le_mul_right (c:=D)
    · nlinarith [hM,hk]
    · exact hDp
  omega

#print axioms radical_dvd
#print axioms radical_pos
#print axioms radical_totient
#print axioms imbalance_le_radical
#print axioms radical_coprime
#print axioms radical_capacity
end CompositeFixedRadicalCapacity
