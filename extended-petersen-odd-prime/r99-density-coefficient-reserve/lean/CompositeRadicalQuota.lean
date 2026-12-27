/- SPDX-License-Identifier: MIT -/
import CompositeHighRankBlocks
import CompositeFixedRadicalCapacity

namespace CompositeRadicalQuota
open Finset CompositeHighRankBlocks CompositeFixedRadicalCapacity CompositeExactParityCapacity

def adjacentMass (n : ℕ) : ℕ := ∏ p∈n.primeFactors,(p-2)

def reserveCapacity (k : ℕ) : ℕ := ((4*k+1).totient-2*k-imbalance (4*k+1))/2

def reserveQuota (k : ℕ) : ℕ :=
   min (blockCount (radical (4*k+1)) k*adjacentMass (4*k+1)) (reserveCapacity k)

def densityNumerator (n : ℕ) : ℕ :=
   min (adjacentMass n) (8*(2*totientRadical n-radical n))

theorem adjacentMass_le_radical (n : ℕ) : adjacentMass n≤radical n := by
  unfold adjacentMass radical
  exact Finset.prod_le_prod' (fun p _=>by omega)

theorem quota_capacity (k : ℕ)
    (hbase : 2*k+imbalance (4*k+1)≤(4*k+1).totient) :
    2*k+2*reserveQuota k+imbalance (4*k+1)≤(4*k+1).totient := by
  have h : reserveQuota k≤reserveCapacity k := Nat.min_le_right _ _
  unfold reserveCapacity at h
  omega

theorem rank_mass_lower (k D C : ℕ) (hD : 0<D) (hC : C≤D) :
    (4*k+1)*C/(32*D)-2*D≤blockCount D k*C := by
  have hdiv : k<8*D*(k/(8*D)+1) := by
    have h := Nat.mod_add_div k (8*D)
    have hh := Nat.mod_lt k (show 0<8*D by omega)
    nlinarith
  have hQ : k/(8*D)+1≤blockCount D k+2 := by unfold blockCount; omega
  have hb := Nat.mul_le_mul_left (8*D) hQ
  have hn : 4*k+1≤32*D*(blockCount D k+2) := by nlinarith
  have hn' := Nat.mul_le_mul_right C hn
  have hbound : (4*k+1)*C≤32*D*(blockCount D k*C+2*D) := by
    have hh := Nat.mul_le_mul_left (64*D) hC
    nlinarith
  have hh := Nat.div_le_of_le_mul hbound
  omega

theorem reserve_capacity_lower (k : ℕ)
    (hbase : 2*k+imbalance (4*k+1)≤(4*k+1).totient)
    (hdensity : radical (4*k+1)<2*totientRadical (4*k+1)) :
    (4*k+1)*(8*(2*totientRadical (4*k+1)-radical (4*k+1)))/
      (32*radical (4*k+1))-2*radical (4*k+1)≤reserveCapacity k := by
  let n := 4*k+1
  let D := radical n
  let A := totientRadical n
  let I := imbalance n
  let B := reserveCapacity k
  have hD : 0<D := radical_pos n
  have hI : I≤D := imbalance_le_radical n
  have hφ : n.totient*D=n*A := radical_totient n
  have hA : D<2*A := hdensity
  have hB : n.totient≤2*k+I+2*B+1 := by
    change 2*k+I≤n.totient at hbase
    change n.totient≤2*k+I+2*((n.totient-2*k-I)/2)+1
    omega
  have hb := Nat.mul_le_mul_right D hB
  have hsub : (2*A-D)+D=2*A := Nat.sub_add_cancel (by omega)
  have hsub' := congrArg (fun x=>n*x) hsub
  have htarget : n*(8*(2*A-D))≤32*D*(B+2*D) := by
    have hn : n*D=(4*k+1)*D := rfl
    have hI' := Nat.mul_le_mul_left D hI
    have hD' := Nat.mul_le_mul_left D (show 1≤D by omega)
    nlinarith
  have hh := Nat.div_le_of_le_mul htarget
  change n*(8*(2*A-D))/(32*D)-2*D≤B
  omega

/-- Finite error bound with the natural minimum of safe-rank density and
same-parity supply density as the asymptotic exponent coefficient. -/
theorem quota_density_lower (k : ℕ)
    (hbase : 2*k+imbalance (4*k+1)≤(4*k+1).totient)
    (hdensity : radical (4*k+1)<2*totientRadical (4*k+1)) :
    (4*k+1)*densityNumerator (4*k+1)/(32*radical (4*k+1))-
      2*radical (4*k+1)≤reserveQuota k := by
  let n:=4*k+1
  let D:=radical n
  let C:=adjacentMass n
  let E:=8*(2*totientRadical n-D)
  have hD : 0<D := radical_pos n
  have hC : C≤D := adjacentMass_le_radical n
  have h₁ := rank_mass_lower k D C hD hC
  change n*C/(32*D)-2*D≤blockCount D k*C at h₁
  have h₂ := reserve_capacity_lower k hbase hdensity
  change n*E/(32*D)-2*D≤reserveCapacity k at h₂
  change n*(min C E)/(32*D)-2*D ≤ min (blockCount D k*C) (reserveCapacity k)
  rcases le_total C E with h|h
  · rw [min_eq_left h]
    have hh := Nat.div_le_div_right (c:=32*D) (Nat.mul_le_mul_left n h)
    exact le_min h₁ ((Nat.sub_le_sub_right hh _).trans h₂)
  · rw [min_eq_right h]
    have hh := Nat.div_le_div_right (c:=32*D) (Nat.mul_le_mul_left n h)
    exact le_min ((Nat.sub_le_sub_right hh _).trans h₁) h₂

#print axioms adjacentMass_le_radical
#print axioms quota_capacity
#print axioms rank_mass_lower
#print axioms reserve_capacity_lower
#print axioms quota_density_lower
end CompositeRadicalQuota
