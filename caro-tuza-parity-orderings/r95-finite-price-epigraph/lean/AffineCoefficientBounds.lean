/- SPDX-License-Identifier: MIT -/
import PriceCoefficientBounds
import FinitePriceEpigraph
namespace AssignmentPrices
variable {V C : Type} [DecidableEq C]

theorem sum_abs_bound (xs : List V) (f : V→Int) (M : Nat)
    (hm : ∀ v∈xs,(f v).natAbs≤M) : ((xs.map f).sum).natAbs≤xs.length*M := by
  induction xs with
  | nil=>simp
  | cons v vs ih=>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    exact Nat.le_trans (Int.natAbs_add_le _ _)
      (by have hv:=hm v List.mem_cons_self
          have ht:=ih (fun u hu=>hm u (List.mem_cons_of_mem _ hu))
          omega)

omit [DecidableEq C] in theorem minOffset_abs_bound (cost : V→C→Int) (price : C→Int) (cs : List C)
    (v : V) (H W : Nat) (hc : ∀ c∈cs,(cost v c).natAbs≤H)
    (hp : ∀ c∈cs,(price c).natAbs≤W) :
    (minOffset cost price cs v).natAbs≤H+W := by
  cases hs : cs with
  | nil=>simp [minOffset,intMin]
  | cons c rest=>
    have hm : (cs.map (fun d=>cost v d-price d))≠[] := by simp [hs]
    obtain ⟨d,hd,he⟩:=List.mem_map.mp (intMin_mem _ hm)
    unfold minOffset
    rw [hs] at he
    rw [←he]
    exact Nat.le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add (hc d hd) (hp d hd))

/-- Every affine row's constant is bounded by m(H+2dH); prices by 2dH.
The binary length is therefore polynomial in the input cost length. -/
theorem universal_affine_constant_bound (cost : V→C→Int) (vs : List V) (cs : List C)
    (H : Nat) (hcost : ∀ v∈vs,∀ c∈cs,(cost v c).natAbs≤H)
    (p : C→Int) (hp : p∈universalPriceCandidates cost vs cs) :
    ((vs.map (minOffset cost p cs)).sum).natAbs≤vs.length*(H+cs.length*(2*H)) := by
  apply sum_abs_bound
  intro v hv
  exact minOffset_abs_bound cost p cs v H (cs.length*(2*H)) (hcost v hv)
    (fun c _=>universalPriceCandidates_abs_bound cost vs cs H hcost p hp c)

#print axioms sum_abs_bound
#print axioms minOffset_abs_bound
#print axioms universal_affine_constant_bound
end AssignmentPrices
