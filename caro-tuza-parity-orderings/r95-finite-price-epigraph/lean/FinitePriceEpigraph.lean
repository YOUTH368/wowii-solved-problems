/- SPDX-License-Identifier: MIT -/
import TightPredecessors
import PriceParentEnumeration
namespace AssignmentPrices
open DirectedEuler
variable {V C : Type} [DecidableEq C]

/-- Finite reduction of the vertex-specific charge for a given price.
For an empty category universe the value is immaterial (no assignments
on nonempty vertex lists exist). -/
def intMin : List Int → Int
  | []=>0
  | [x]=>x
  | x::y::ys=>min x (intMin (y::ys))

theorem intMin_le (xs : List Int) (x : Int) (hx : x∈xs) : intMin xs≤x := by
  induction xs with
  | nil=>simp at hx
  | cons y ys ih=>
    cases ys with
    | nil=>
      have he : x=y := by simpa using hx
      subst x
      simp [intMin]
    | cons z zs=>
      rcases List.mem_cons.mp hx with rfl|hm
      · exact Int.min_le_left _ _
      · exact Int.le_trans (Int.min_le_right _ _) (ih hm)

theorem intMin_mem (xs : List Int) (hn : xs≠[]) : intMin xs∈xs := by
  induction xs with
  | nil=>contradiction
  | cons x xs ih=>
    cases xs with
    | nil=>simp [intMin]
    | cons y ys=>
      by_cases h : x≤intMin (y::ys)
      · simp [intMin,Int.min_eq_left h]
      · have h' : intMin (y::ys)≤x := by omega
        rw [intMin,Int.min_eq_right h']
        exact List.mem_cons_of_mem _ (ih (by simp))

def minOffset (cost : V→C→Int) (price : C→Int) (cs : List C) (v : V) : Int :=
  intMin (cs.map (fun c=>cost v c-price c))

omit [DecidableEq C] in
theorem minOffset_lower (cost : V→C→Int) (price : C→Int) (cs : List C)
    (v : V) (c : C) (hc : c∈cs) :
    minOffset cost price cs v+price c≤cost v c := by
  have h:=intMin_le (cs.map (fun c=>cost v c-price c)) (cost v c-price c)
    (List.mem_map.mpr ⟨c,hc,rfl⟩)
  unfold minOffset
  omega

omit [DecidableEq C] in
theorem minOffset_exact (cost : V→C→Int) (price : C→Int) (cs : List C)
    (v : V) (a : C) (ha : a∈cs)
    (hred : ∀ c∈cs,cost v a-price a≤cost v c-price c) :
    minOffset cost price cs v=cost v a-price a := by
  have hlo:=minOffset_lower cost price cs v a ha
  have hn : cs.map (fun c=>cost v c-price c)≠[] := by
    intro h
    have hm : cost v a-price a∈cs.map (fun c=>cost v c-price c) :=
      List.mem_map.mpr ⟨a,ha,rfl⟩
    rw [h] at hm
    contradiction
  obtain ⟨c,hc,he⟩:=List.mem_map.mp (intMin_mem _ hn)
  have hh:=hred c hc
  unfold minOffset at hlo ⊢
  omega

def affinePrice (cost : V→C→Int) (price : C→Int) (cs : List C)
    (vs : List V) (q : C→Nat) : Int :=
  dual price (minOffset cost price cs) q cs vs

theorem affinePrice_lower (cost : V→C→Int) (price : C→Int) (cs : List C)
    (vs : List V) (a : V→C) (hc : cs.Nodup) (ha : ∀ v∈vs,a v∈cs) :
    affinePrice cost price cs vs (quota a vs)≤charge cost a vs :=
  dual_lower cost price (minOffset cost price cs) a cs vs (quota a vs) hc ha
    (fun _=>rfl) (fun v _ c hcm=>minOffset_lower cost price cs v c hcm)

theorem affinePrice_exact (cost : V→C→Int) (price : C→Int) (cs : List C)
    (vs : List V) (a : V→C) (hc : cs.Nodup) (ha : ∀ v∈vs,a v∈cs)
    (hred : ∀ v∈vs,∀ c∈cs, price c≤price (a v)+cost v c-cost v (a v)) :
    affinePrice cost price cs vs (quota a vs)=charge cost a vs := by
  apply dual_exact cost price (minOffset cost price cs) a cs vs (quota a vs) hc ha (fun _=>rfl)
  intro v hv
  have h:=minOffset_exact cost price cs v (a v) (ha v hv)
    (fun c hc=>by have hh:=hred v hv c hc;omega)
  omega

#print axioms intMin_le
#print axioms intMin_mem
#print axioms minOffset_lower
#print axioms minOffset_exact
#print axioms affinePrice_lower
#print axioms affinePrice_exact
end AssignmentPrices
