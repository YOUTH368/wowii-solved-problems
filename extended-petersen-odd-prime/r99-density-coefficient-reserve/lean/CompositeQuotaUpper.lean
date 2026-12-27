/- SPDX-License-Identifier: MIT -/
import CompositeRadicalQuota
namespace CompositeQuotaUpper
open CompositeRadicalQuota CompositeFixedRadicalCapacity CompositeHighRankBlocks CompositeExactParityCapacity

theorem rank_mass_upper (k D C : ℕ) (hD : 0<D) :
    blockCount D k*C ≤ (4*k+1)*C/(32*D) := by
  have h1 : blockCount D k≤k/(8*D) := by unfold blockCount; exact Nat.sub_le _ _
  have h2 := Nat.mul_le_mul_right (8*D) h1
  have h3 := Nat.div_mul_le_self k (8*D)
  have h4 : blockCount D k*(8*D)≤k := h2.trans h3
  have h5 := Nat.mul_le_mul_right C h4
  apply (Nat.le_div_iff_mul_le (by omega : 0<32*D)).mpr
  nlinarith

theorem reserve_capacity_upper (k : ℕ)
    (hbase : 2*k+imbalance (4*k+1)≤(4*k+1).totient)
    (hdensity : radical (4*k+1)<2*totientRadical (4*k+1)) :
    reserveCapacity k ≤ (4*k+1)*(8*(2*totientRadical (4*k+1)-radical (4*k+1)))/
      (32*radical (4*k+1))+1 := by
  let n:=4*k+1
  let D:=radical n
  let A:=totientRadical n
  let B:=reserveCapacity k
  have hD : 0<D := radical_pos n
  have hφ : n.totient*D=n*A := radical_totient n
  have hA : D<2*A := hdensity
  have he : n=4*k+1 := rfl
  have hcap : 2*k+2*B≤n.totient := by
    change 2*k+imbalance n≤n.totient at hbase
    change 2*k+2*((n.totient-2*k-imbalance n)/2)≤n.totient
    omega
  have hmul := Nat.mul_le_mul_right D hcap
  have hsub := congrArg (fun x=>n*x) (Nat.sub_add_cancel (by omega : D≤2*A))
  have hu : 32*D*B≤n*(8*(2*A-D))+8*D := by
    nlinarith [he]
  have hrem := Nat.mod_add_div (n*(8*(2*A-D))) (32*D)
  have hlt := Nat.mod_lt (n*(8*(2*A-D))) (by omega : 0<32*D)
  have hdiv : n*(8*(2*A-D))≤(n*(8*(2*A-D))/(32*D))*(32*D)+32*D := by
    nlinarith
  change B≤n*(8*(2*A-D))/(32*D)+1
  by_contra! hgt
  have hgt' := Nat.mul_le_mul_left (32*D) (show n*(8*(2*A-D))/(32*D)+2≤B by omega)
  nlinarith

/-- The selected quota has this leading density, but this upper bound
is only an upper bound for this explicit construction, not for all class-1 graphs. -/
theorem quota_density_upper (k : ℕ)
    (hbase : 2*k+imbalance (4*k+1)≤(4*k+1).totient)
    (hdensity : radical (4*k+1)<2*totientRadical (4*k+1)) :
    reserveQuota k≤(4*k+1)*densityNumerator (4*k+1)/(32*radical (4*k+1))+1 := by
  let n:=4*k+1
  let D:=radical n
  let C:=adjacentMass n
  let E:=8*(2*totientRadical n-D)
  have h₁ := rank_mass_upper k D C (radical_pos n)
  change blockCount D k*C ≤ n*C/(32*D) at h₁
  have h₂ := reserve_capacity_upper k hbase hdensity
  change reserveCapacity k ≤ n*E/(32*D)+1 at h₂
  change min (blockCount D k*C) (reserveCapacity k) ≤ n*(min C E)/(32*D)+1
  rcases le_total C E with h|h
  · rw [min_eq_left h]
    exact (Nat.min_le_left _ _).trans (h₁.trans (Nat.le_add_right _ _))
  · rw [min_eq_right h]
    exact (Nat.min_le_right _ _).trans h₂

#print axioms rank_mass_upper
#print axioms reserve_capacity_upper
#print axioms quota_density_upper
end CompositeQuotaUpper
