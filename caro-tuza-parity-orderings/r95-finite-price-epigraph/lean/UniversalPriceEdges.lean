/- SPDX-License-Identifier: MIT -/
import PriceParentEnumeration
namespace AssignmentPrices
variable {V C : Type} [DecidableEq C]

abbrev PriceEdge (V C : Type) := V×C×C

def priceSrc (e : PriceEdge V C) : C := e.2.1
def priceDst (e : PriceEdge V C) : C := e.2.2
def priceWeight (cost : V→C→Int) (e : PriceEdge V C) : Int :=
  cost e.1 (priceDst e)-cost e.1 (priceSrc e)

def incomingPriceEdges (vs : List V) (cs : List C) (c : C) : List (PriceEdge V C) :=
  vs.flatMap (fun v=>(cs.filter (fun d=>decide (d≠c))).map (fun d=>(v,d,c)))

def universalPriceEdges (vs : List V) (cs : List C) : List (PriceEdge V C) :=
  cs.flatMap (incomingPriceEdges vs cs)

theorem universalPriceEdges_mem (vs : List V) (cs : List C) (e : PriceEdge V C) :
    e∈universalPriceEdges vs cs ↔ e.1∈vs ∧ priceSrc e∈cs ∧ priceDst e∈cs ∧ priceSrc e≠priceDst e := by
  rcases e with ⟨v,d,c⟩
  simp [universalPriceEdges,incomingPriceEdges,priceSrc,priceDst,List.mem_flatMap,List.mem_map,List.mem_filter,
    and_comm,and_left_comm,and_assoc]

theorem incomingPriceEdges_length (vs : List V) (cs : List C) (c : C) :
    (incomingPriceEdges vs cs c).length=vs.length*(cs.filter (fun d=>decide (d≠c))).length := by
  induction vs with
  | nil=>simp [incomingPriceEdges]
  | cons v vs ih=>simp [incomingPriceEdges,Nat.add_mul,Nat.add_comm] at ih ⊢; exact ih

theorem incomingPriceEdges_filter (vs : List V) (cs : List C) (c d : C) :
    (incomingPriceEdges vs cs d).filter (fun e=>decide (priceDst e=c)) =
    if d=c then incomingPriceEdges vs cs d else [] := by
  have hm : ∀ e∈incomingPriceEdges vs cs d,priceDst e=d := by
    intro e he
    obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
    rfl
  by_cases h : d=c
  · subst d
    rw [if_pos rfl]
    apply List.filter_eq_self.mpr
    intro e he
    exact decide_eq_true (hm e he)
  · rw [if_neg h]
    apply List.filter_eq_nil_iff.mpr
    intro e he
    rw [hm e he]
    simp [h]

theorem universal_incoming_exact (vs : List V) (cs : List C) (c : C)
    (hn : cs.Nodup) (hc : c∈cs) :
    (universalPriceEdges vs cs).filter (fun e=>decide (priceDst e=c))=incomingPriceEdges vs cs c := by
  let F := incomingPriceEdges vs cs
  have aux : ∀ ds : List C,ds.Nodup →
      (ds.flatMap F).filter (fun e=>decide (priceDst e=c)) =
          if c∈ds then F c else [] := by
    intro ds hd
    induction ds with
    | nil=>simp
    | cons d ds ih=>
      obtain ⟨hn',ht⟩:=List.nodup_cons.mp hd
      rw [List.flatMap_cons,List.filter_append,incomingPriceEdges_filter,ih ht]
      by_cases h : d=c
      · subst d
        simp [hn',F]
      · simp [h,Ne.symm h]
  unfold universalPriceEdges
  rw [aux cs hn,if_pos hc]

theorem filter_ne_length (cs : List C) (c : C) (hc : c∈cs) :
    (cs.filter (fun d=>decide (d≠c))).length≤cs.length-1 := by
  induction cs with
  | nil=>simp at hc
  | cons d ds ih=>
    by_cases h : d=c
    · subst d
      simpa only [List.filter_cons,decide_eq_true_eq,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,if_false,List.length_cons,Nat.add_sub_cancel_right] using (List.length_filter_le (fun d=>decide (d≠c)) ds)
    · have hd : c∈ds := by simpa [Ne.symm h] using hc
      have hh := ih hd
      have hlen : ds.length>0 := List.length_pos_of_mem hd
      rw [List.filter_cons,if_pos (decide_eq_true h),List.length_cons,List.length_cons]
      omega

theorem universal_incoming_bound (vs : List V) (cs : List C) (c : C)
    (hn : cs.Nodup) (hc : c∈cs) :
    ((universalPriceEdges vs cs).filter (fun e=>decide (priceDst e=c))).length≤vs.length*(cs.length-1) := by
  rw [universal_incoming_exact vs cs c hn hc,incomingPriceEdges_length]
  exact Nat.mul_le_mul_left _ (filter_ne_length cs c hc)

def universalPriceCandidates (cost : V→C→Int) (vs : List V) (cs : List C) : List (C→Int) :=
  parentPrices priceSrc priceDst (priceWeight cost) cs (universalPriceEdges vs cs)

theorem universalPriceCandidates_bound (cost : V→C→Int) (vs : List V) (cs : List C)
    (hn : cs.Nodup) :
    (universalPriceCandidates cost vs cs).length≤(1+(cs.length-1)*vs.length)^cs.length := by
  unfold universalPriceCandidates
  have h := parentPrices_bound priceSrc priceDst (priceWeight cost) cs
    (universalPriceEdges vs cs) (vs.length*(cs.length-1))
    (fun c hc=>universal_incoming_bound vs cs c hn hc)
  simpa [Nat.mul_comm,Nat.add_comm] using h

#print axioms universalPriceEdges_mem
#print axioms incomingPriceEdges_filter
#print axioms universal_incoming_exact
#print axioms universal_incoming_bound
#print axioms universalPriceCandidates_bound
end AssignmentPrices
