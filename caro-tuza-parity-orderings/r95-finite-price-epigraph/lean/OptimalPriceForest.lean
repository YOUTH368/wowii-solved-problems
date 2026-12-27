/- SPDX-License-Identifier: MIT -/
import FinitePriceEpigraph
import UniversalPriceEdges
namespace AssignmentPrices
open DirectedEuler
variable {V C : Type} [DecidableEq V] [DecidableEq C]

/-- A genuine optimal assignment induces an attaining candidate from a
universal finite list depending on costs only, not on its quota. -/
theorem optimal_price_candidate (cost : V→C→Int) (a : V→C)
    (vs : List V) (cs : List C) (hn : vs.Nodup) (hc : cs.Nodup)
    (hall : ∀ c,c∈cs)
    (hopt : ∀ b : V→C, (∀ v∈vs,b v∈cs) →
      (∀ c,quota a vs c=quota b vs c) → charge cost a vs≤charge cost b vs) :
    ∃ price∈universalPriceCandidates cost vs cs,
      affinePrice cost price cs vs (quota a vs)=charge cost a vs := by
  have ha : ∀ v∈vs,a v∈cs := fun v _=>hall (a v)
  have hnc := optimal_no_negative_closed cost a vs cs hn ha hopt
  obtain ⟨price,rank,p,hprice,hrank,hpred⟩ :=
    tight_predecessors (exchangeSrc a) Prod.snd (exchangeWeight cost a)
      (exchangeArcs vs cs) cs hall hnc
  let conv : V×C→PriceEdge V C := fun e=>(e.1,a e.1,e.2)
  let pred : C→Option (PriceEdge V C) := fun c=>(p c).map conv
  have hspec (c : C) : match pred c with
      | none=>price c=0
      | some e=>e∈universalPriceEdges vs cs ∧ priceDst e=c ∧ rank (priceSrc e)<rank c ∧
        price c=price (priceSrc e)+priceWeight cost e := by
    have h:=hpred c
    cases he : p c with
    | none=>simpa [pred,he] using h
    | some e=>
      rw [he] at h
      obtain ⟨hm,hd,hr,hval⟩:=h
      have hu:=(exchangeArcs_mem vs cs e).mp hm
      have hne : a e.1≠e.2 := by
        intro he
        change rank (a e.1)<rank c at hr
        rw [he,hd] at hr
        omega
      have hmem : conv e∈universalPriceEdges vs cs :=
        (universalPriceEdges_mem vs cs _).mpr ⟨hu.1,ha _ hu.1,hu.2,hne⟩
      simp only [pred,he,Option.map_some]
      exact ⟨hmem,hd,hr,hval⟩
  have hp : ∀ c e,pred c=some e→e∈universalPriceEdges vs cs ∧ priceDst e=c := by
    intro c e he
    have hh:=hspec c
    rw [he] at hh
    exact ⟨hh.1,hh.2.1⟩
  have hdepth : ∀ c e,pred c=some e→rank (priceSrc e)<rank c := by
    intro c e he
    have hh:=hspec c
    rw [he] at hh
    exact hh.2.2.1
  have hval : ∀ c,price c=match pred c with |none=>0 |some e=>price (priceSrc e)+priceWeight cost e := by
    intro c
    have h:=hspec c
    cases he : pred c with
    | none=>simpa [he] using h
    | some e=>rw [he] at h; exact h.2.2.2
  have hm : price∈universalPriceCandidates cost vs cs :=
    parentPrices_complete priceSrc priceDst (priceWeight cost) cs (universalPriceEdges vs cs)
      hall pred price rank hp (by intro c; cases he : pred c <;> simpa only [he] using hval c) hdepth hrank
  refine ⟨price,hm,affinePrice_exact cost price cs vs a hc ha ?_⟩
  intro v hv c hcm
  have hp':=hprice (v,c) ((exchangeArcs_mem vs cs (v,c)).mpr ⟨hv,hcm⟩)
  change price c≤price (a v)+(cost v c-cost v (a v)) at hp'
  omega

/-- All finitely enumerated affine inequalities are exactly the epigraph
of the minimum physical quota assignment cost. Requires an optimal
assignment witness, whose existence is separately finite. -/
theorem finite_price_epigraph_optimal (cost : V→C→Int) (a : V→C)
    (vs : List V) (cs : List C) (hn : vs.Nodup) (hc : cs.Nodup)
    (hall : ∀ c,c∈cs)
    (hopt : ∀ b : V→C, (∀ v∈vs,b v∈cs) →
      (∀ c,quota a vs c=quota b vs c) → charge cost a vs≤charge cost b vs)
    (z : Int) :
    charge cost a vs≤z ↔
      ∀ price∈universalPriceCandidates cost vs cs,
        affinePrice cost price cs vs (quota a vs)≤z := by
  constructor
  · intro h price _
    exact Int.le_trans (affinePrice_lower cost price cs vs a hc (fun v _=>hall (a v))) h
  · intro h
    obtain ⟨price,hm,he⟩:=optimal_price_candidate cost a vs cs hn hc hall hopt
    rw [←he]
    exact h price hm

#print axioms optimal_price_candidate
#print axioms finite_price_epigraph_optimal
end AssignmentPrices
