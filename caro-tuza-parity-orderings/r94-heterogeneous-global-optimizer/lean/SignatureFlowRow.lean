/- SPDX-License-Identifier: MIT -/
import AssignmentFromOrder
import FiniteRowFlow
namespace ParityAutomaton
open AssignmentPrices _root_.DirectedEuler

def signatureUniverse : List Signature :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
    (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

theorem signatureUniverse_all (s : Signature) : s∈signatureUniverse := by
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

def categoryUniverse (n : Nat) : List (Nat×Signature) :=
  cross (List.range n) signatureUniverse

theorem categoryUniverse_mem (n : Nat) (a : Nat×Signature) :
    a∈categoryUniverse n ↔ a.1<n := by
  rcases a with ⟨l,s⟩
  rw [categoryUniverse,cross_mem]
  simp [signatureUniverse_all]

/-- Count-plus-assignment feasible model. The integer-flow part has zero
cost, since the actual cost is computed on the quota assignment. -/
def signatureFlowRow {k m t : Nat}
    (base : Fin m→Fin t) (B : Fin k→Fin k→Bool) (X : Fin m→Fin k→Bool)
    (D : Fin t→Fin t→Bool) (cost : LocalVertex k m→SixSignatureDP.Flag→Nat)
    (desired : List (Fin k)) (c : Nat) (prof : CoverProfile) : Prop :=
  let n := labelBound k t
  let H := refinedAdj k t B D
  let cover := coverLabel k
  let L := neighborLists n H
  let K := neighborLists n (restrictedAdj cover H)
  prof.map Prod.fst=desired.map Fin.val ∧
  ∃ assigned : LocalVertex k m→Signature,
    charge (fun v s=>(cost v (flagFromSignature s):Int)) assigned (localVertices k m)=(c:Int) ∧
    ∃ P x, finiteFeasibleOnSupport TraceArc.src TraceArc.dst (arcFullCategory L)
      (fun _=>0) (allowedArcs n cover K prof) P
      (cursorStates n prof.length) (categoryUniverse n) x
      (startFinite n (rowLabel base X),0)
      (terminalFinite n (rowLabel base X),prof.length)
      (quota (fun v=>(refinedLabel base X v,assigned v)) (localVertices k m)) 0

def signaturePhysicalRow {k m t : Nat}
    (base : Fin m→Fin t) (B : Fin k→Fin k→Bool) (X : Fin m→Fin k→Bool)
    (E : Fin m→Fin m→Bool) (cost : LocalVertex k m→SixSignatureDP.Flag→Nat)
    (desired : List (Fin k)) (c : Nat) (prof : CoverProfile) : Prop :=
  ∃ ord, (localVertices k m).Perm ord ∧ ord.filter localCover=desired.map Sum.inl ∧
    physical_cost_nat cost (localAdj B X E) [] ord=c ∧
    physicalCoverProfile (refinedLabel base X) (localAdj B X E) (coverLabel k) [] ord=prof

theorem quota_zero_outside_categories {k m t : Nat}
    (base : Fin m→Fin t) (X : Fin m→Fin k→Bool) (assigned : LocalVertex k m→Signature)
    (a : Nat×Signature) (ha : a∉categoryUniverse (labelBound k t)) :
    quota (fun v=>(refinedLabel base X v,assigned v)) (localVertices k m) a=0 := by
  unfold quota
  apply List.countP_eq_zero.mpr
  intro v _ he
  have e : (refinedLabel base X v,assigned v)=a := of_decide_eq_true he
  apply ha
  rw [←e,categoryUniverse_mem]
  exact refined_label_bound base X v

theorem signatureFlowRow_iff {k m t : Nat}
    (base : Fin m→Fin t) (B : Fin k→Fin k→Bool) (X : Fin m→Fin k→Bool)
    (E : Fin m→Fin m→Bool) (D : Fin t→Fin t→Bool)
    (hbase : ∀ u v,u≠v→E u v=D (base u) (base v))
    (cost : LocalVertex k m→SixSignatureDP.Flag→Nat)
    (desired : List (Fin k)) (c : Nat) (prof : CoverProfile) :
    signatureFlowRow base B X D cost desired c prof ↔
    signaturePhysicalRow base B X E cost desired c prof := by
  let n := labelBound k t
  let lab := refinedLabel base X
  let A := localAdj B X E
  let H := refinedAdj k t B D
  let cover := coverLabel k
  let L := neighborLists n H
  let K := neighborLists n (restrictedAdj cover H)
  let C := fun a=>!(cover a)
  let costI := fun v s=>(cost v (flagFromSignature s):Int)
  let types := allowedArcs n cover K prof
  let sv : AugState n := (startFinite n (rowLabel base X),0)
  let tv : AugState n := (terminalFinite n (rowLabel base X),prof.length)
  have hH := refined_homogeneous base B X E D hbase
  have hL := refined_exactLists k t B D
  have hK := refined_restrictedLists k t B D
  have hN := localVertices_nodup k m
  have flowEquiv (assigned : LocalVertex k m→Signature) :
      (∃ P x, finiteFeasibleOnSupport TraceArc.src TraceArc.dst (arcFullCategory L)
        (fun _=>0) types P (cursorStates n prof.length) (categoryUniverse n) x sv tv
        (quota (fun v=>(lab v,assigned v)) (localVertices k m)) 0) ↔
      ∃ es, (∀ e∈es,e∈types) ∧ Walk TraceArc.src TraceArc.dst sv tv es ∧
        (∀ a,labelCount (arcFullCategory L) a es=
          quota (fun v=>(lab v,assigned v)) (localVertices k m) a) ∧
          weighted (fun _=>0) es=0 := by
    exact finiteSupportFlow_exists_iff TraceArc.src TraceArc.dst (arcFullCategory L)
      (fun _=>0) types (allowedArcs_nodup _ _ _ _) _ _ sv tv _ 0
      ((cursorStates_mem _ _ _).mpr (by simp [sv]))
      ((cursorStates_mem _ _ _).mpr (by simp [tv]))
      (fun e he=>allowedArc_endpoint_membership _ _ _ e he)
      (fun e _=>(categoryUniverse_mem _ _).mpr e.emit.isLt)
      (quota_zero_outside_categories base X assigned)
  constructor
  · rintro ⟨hprof,assigned,hcharge,hflow⟩
    obtain ⟨es,hmem,hw,hm,_⟩ := (flowEquiv assigned).mp hflow
    have ha := fun e he=>((allowedArcs_mem cover K prof e).mp (hmem e he)).2
    have hwalk := DirectedEuler.Walk.augmented hw
    let x := fun e=>edgeCount e es
    have hperm : (expandCounts types x).Perm es := by
      apply (expand_perm_iff types x (allowedArcs_nodup _ _ _ _) es).mpr
      intro e
      by_cases he : e∈types
      · simp [he,x]
      · rw [if_neg he]
        apply List.countP_eq_zero.mpr
        intro f hf hh
        have hfe : f=e := of_decide_eq_true hh
        exact he (hfe ▸ hmem f hf)
    have hq : ∀ a,quota (fun v=>(lab v,assigned v)) (localVertices k m) a=
        linearLabelCount (arcFullCategory L) types x a := by
      intro a
      rw [←hm a,←labelCount_perm _ _ hperm,labelCount_expand]
    letI : BEq (LocalVertex k m) := ⟨fun u v=>decide (u=v)⟩
    letI : LawfulBEq (LocalVertex k m) := {eq_of_beq := of_decide_eq_true, rfl := by simp}
    obtain ⟨ord,hp,he,_,hcost⟩ := actual_assignment_lift lab A H hH costI assigned
      cover L K hL (rowLabel base X) prof types es x (localVertices k m) hN hwalk ha hperm hq
    have hor := hp.nodup_iff.mp hN
    have ht := hwalk.finiteTrace C cover false L K prof ha (terminalFinite_dead _ _) rfl
    have hprofile : physicalCoverProfile lab A cover [] ord=prof := by
      rw [physical_profile_exact lab A H cover hH [] ord (by simpa using hor),he]
      exact (ht.coverTrace.profile H hK [] (start_fresh _ _)).symm
    have hcover : ord.filter localCover=desired.map Sum.inl := by
      rw [←refined_cover_filter base X ord]
      apply physical_cover_order_exact lab A cover (localVertices k m) ord (desired.map Sum.inl)
        hp (fun u _ v _ hu hv he=>cover_refined_inj base X u v hu hv he)
      · intro v hv
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
        exact ⟨localVertices_all _,coverLabel_refined base X _⟩
      · rw [hprofile,hprof,mapped_cover_labels base X desired]
    refine ⟨ord,hp,hcover,?_,hprofile⟩
    have hc := (physical_cost_int_eq cost A [] ord).trans (hcost.trans hcharge)
    change physical_cost_nat cost A [] ord=c
    omega
  · rintro ⟨ord,hp,hcover,hcost,hprof⟩
    let assigned := assignedFromOrder A [] ord
    have hor := hp.nodup_iff.mp hN
    let w := ord.map lab
    have hm : ∀ a,rowLabel base X a=count a w := by
      intro a
      exact (hp.map lab).countP_eq _
    let c0 := physicalObjective C false A lab [] ord
    have hword : ∀ a∈w,a<n := by
      intro a ha
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
      exact refined_label_bound base X v
    have ht := (finite_typed_cover_acceptance lab A H hH C cover false L K hL hK
      (localVertices k m) n w hN c0 prof hword).mpr ⟨ord,hp,rfl,rfl,hprof⟩
    obtain ⟨es,hw,ha,he,_⟩ := finite_trace_walk C cover false L K (rowLabel base X) w c0 prof hm ht.2
    have hcat := arc_physical_full_categories lab A H hH cover L K hL
      (rowLabel base X) prof es ord hw ha hor he.symm
    have hcat' := (full_categories_assigned lab A [] ord hor).symm.trans hcat
    have hq (a : Nat×Signature) : labelCount (arcFullCategory L) a es=
        quota (fun v=>(lab v,assigned v)) (localVertices k m) a := by
      unfold labelCount quota
      have h1 := congrArg (fun l : List (Nat×Signature)=>l.countP (fun b=>decide (b=a))) hcat'
      simp only [List.countP_map,Function.comp_def] at h1
      rw [hp.countP_eq (fun v=>decide ((lab v,assigned v)=a))]
      exact h1.symm
    have hcharge : charge costI assigned (localVertices k m)=(c:Int) := by
      rw [charge_perm _ _ hp,←assigned_charge_exact costI A [] ord hor,←physical_cost_int_eq cost A [] ord,hcost]
    refine ⟨?_,assigned,hcharge,(flowEquiv assigned).mpr ⟨es,hw.mem_allowedArcs cover K prof ha rfl,
      hw.directed,hq,?_⟩⟩
    · rw [←hprof,physical_profile_order lab A cover [] ord]
      change ((ord.filter (coverLabel k ∘ refinedLabel base X)).map lab)=_
      rw [refined_cover_filter base X ord,hcover,mapped_cover_labels base X desired]
    · have hzero : ∀ l : List (TraceArc n), weighted (fun _=>0) l=0 := by
        intro l
        induction l with
        | nil=>rfl
        | cons e es ih=>simp [weighted] at ih ⊢; exact ih
      exact hzero es

#print axioms categoryUniverse_mem
#print axioms quota_zero_outside_categories
#print axioms signatureFlowRow_iff
end ParityAutomaton
