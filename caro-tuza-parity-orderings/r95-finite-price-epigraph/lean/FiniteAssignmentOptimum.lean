/- SPDX-License-Identifier: MIT -/
import OptimalPriceForest
namespace AssignmentPrices
variable {V C : Type} [DecidableEq V] [DecidableEq C]

def decodeAssignment (default : V→C) : List V→List C→V→C
  | v::vs,c::cs,x => if x=v then c else decodeAssignment default vs cs x
  | _,_,x=>default x

omit [DecidableEq C] in
theorem decodeAssignment_map (a default : V→C) (vs : List V) (v : V) (hm : v∈vs) :
    decodeAssignment default vs (vs.map a) v=a v := by
  induction vs with
  | nil=>simp at hm
  | cons x xs ih=>
    by_cases he : v=x
    · subst x; simp [decodeAssignment]
    · simp only [List.mem_cons,he,false_or] at hm
      simp [decodeAssignment,he,ih hm]

def assignmentCandidates (default : V→C) (vs : List V) (cs : List C) : List (V→C) :=
  (boundedWords cs vs.length).map (decodeAssignment default vs)

omit [DecidableEq C] in
theorem assignmentCandidates_lift (default a : V→C) (vs : List V) (cs : List C)
    (hm : ∀ v∈vs,a v∈cs) :
    ∃ b∈assignmentCandidates default vs cs,∀ v∈vs,b v=a v := by
  have hsub : vs.map a⊆cs := by
    intro c hc
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hc
    exact hm v hv
  refine ⟨decodeAssignment default vs (vs.map a),List.mem_map.mpr
    ⟨vs.map a,boundedWords_complete cs vs.length _ hsub (by simp),rfl⟩,?_⟩
  exact fun v hv=>decodeAssignment_map a default vs v hv

omit [DecidableEq V] in
theorem assignment_agree_quota (a b : V→C) (vs : List V) (h : ∀ v∈vs,a v=b v) :
    ∀ c,quota a vs c=quota b vs c := by
  intro c
  unfold quota
  apply List.countP_congr
  intro v hv
  rw [h v hv]

omit [DecidableEq V] [DecidableEq C] in
theorem assignment_agree_charge (cost : V→C→Int) (a b : V→C) (vs : List V)
    (h : ∀ v∈vs,a v=b v) : charge cost a vs=charge cost b vs := by
  unfold charge
  congr 1
  apply List.map_congr_left
  intro v hv
  rw [h v hv]

/-- A feasible quota always has a minimum physical assignment. The
finite search here proves existence only, not efficient assignment. -/
theorem finite_assignment_optimum (cost : V→C→Int) (a : V→C)
    (vs : List V) (cs : List C) (ha : ∀ v∈vs,a v∈cs) :
    ∃ b : V→C, (∀ v∈vs,b v∈cs) ∧ (∀ c,quota a vs c=quota b vs c) ∧
      ∀ b' : V→C,(∀ v∈vs,b' v∈cs) →
        (∀ c,quota b vs c=quota b' vs c) → charge cost b vs≤charge cost b' vs := by
  let P := fun b : V→C => (∀ v∈vs,b v∈cs) ∧ (∀ c,quota a vs c=quota b vs c)
  obtain ⟨b,hbm,hbe⟩:=assignmentCandidates_lift a a vs cs ha
  have hb : P b := ⟨fun v hv=>by rw [hbe v hv];exact ha v hv,
    fun c=>(assignment_agree_quota b a vs hbe c).symm⟩
  obtain ⟨opt,_,ho,hmin⟩:=finite_min_witness (assignmentCandidates a vs cs) P
    (fun b=>charge cost b vs) ⟨b,hbm,hb⟩
  refine ⟨opt,ho.1,ho.2,?_⟩
  intro b' hb' hq
  obtain ⟨s,hsm,hse⟩:=assignmentCandidates_lift a b' vs cs hb'
  have hs : P s := ⟨fun v hv=>by rw [hse v hv];exact hb' v hv,
    fun c=>(ho.2 c).trans ((hq c).trans ((assignment_agree_quota s b' vs hse c).symm))⟩
  have h:=hmin s hsm hs
  rw [assignment_agree_charge cost s b' vs hse] at h
  exact h

/-- The quota epigraph of the physical assignment problem is exactly
the finitely enumerated affine inequalities. No previously optimal
assignment is assumed, only feasibility of the specified quota. -/
theorem finite_price_epigraph (cost : V→C→Int) (a : V→C)
    (vs : List V) (cs : List C) (hn : vs.Nodup) (hc : cs.Nodup)
    (hall : ∀ c,c∈cs) (z : Int) :
    (∃ b : V→C,(∀ c,quota a vs c=quota b vs c) ∧ charge cost b vs≤z) ↔
      ∀ price∈universalPriceCandidates cost vs cs,
        affinePrice cost price cs vs (quota a vs)≤z := by
  constructor
  · rintro ⟨b,hq,hb⟩ price _
    have hq' : quota a vs=quota b vs:=funext hq
    rw [hq']
    exact Int.le_trans (affinePrice_lower cost price cs vs b hc (fun v _=>hall (b v))) hb
  · intro h
    obtain ⟨b,_,hq,hopt⟩:=finite_assignment_optimum cost a vs cs (fun v _=>hall (a v))
    refine ⟨b,hq,(finite_price_epigraph_optimal cost b vs cs hn hc hall hopt z).mpr ?_⟩
    intro price hm
    have hq' : quota a vs=quota b vs:=funext hq
    rw [←hq']
    exact h price hm

#print axioms assignmentCandidates_lift
#print axioms assignment_agree_quota
#print axioms finite_assignment_optimum
#print axioms finite_price_epigraph
end AssignmentPrices
