/- SPDX-License-Identifier: MIT -/
import ParityLiteralOrder
import DirectedEuler

set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace DirectedEuler
variable {V E : Type*} (src dst : E→V)

/-- Every directed walk has weakly connected active support from its start. -/
theorem follows_supportConnected {s t : V} {p : List E}
    (h : Follows src dst s t p) : supportConnected src dst p s := by
  intro A hs hclose
  induction p generalizing s with
  | nil => simp
  | cons e p ih =>
    have he : A (src e) := h.1.symm ▸ hs
    have hdst := (hclose e (by simp)).mp he
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨he,hdst⟩
    · exact ih h.2 hdst (fun x hx=>hclose x (List.mem_cons_of_mem _ hx)) a ha
#print axioms follows_supportConnected
end DirectedEuler

namespace ParityFiveState
open St
variable {ι V : Type*} [DecidableEq ι]

/-- An edge occurrence in the finite-state automaton. Repeated occurrences of
the same transition carry the same endpoints, label, and cost. -/
structure Transition (n : ι→ℕ) where
  src : ι→St
  dst : ι→St
  label : ι
  step : Step (n label) (src label) (dst label)
  frame : ∀ j,j≠label → dst j=src j

def Transition.cost {n : ι→ℕ} (B : Bool) (Q : QuotientData ι) (e : Transition n) : ℕ :=
  symbolicCost B Q n e.src e.label

omit [DecidableEq ι] in
/-- Labelled walks are exactly directed trails of transition occurrences with
the prescribed label list and sum of per-transition costs. -/
theorem costWalk_to_edgeList {B : Bool} {Q : QuotientData ι} {n : ι→ℕ} {s w c}
    (h : CostWalk B Q n s w c) :
    ∃ es : List (Transition n),
      DirectedEuler.Follows Transition.src Transition.dst s (fun _=>exhausted) es ∧
      es.map Transition.label=w ∧ (es.map (Transition.cost B Q)).sum=c := by
  induction h with
  | stop => exact ⟨[],rfl,rfl,rfl⟩
  | @cons s t w c i hs ho hw ih =>
    obtain ⟨p,hF,hm,hC⟩ := ih
    let e : Transition n := ⟨s,t,i,hs,ho⟩
    refine ⟨e::p,⟨rfl,hF⟩,?_,?_⟩
    · simp [e,hm]
    · simp [e,Transition.cost,hC]

omit [DecidableEq ι] in
theorem edgeList_to_costWalk (B : Bool) (Q : QuotientData ι) (n : ι→ℕ)
    (s : ι→St) (es : List (Transition n))
    (h : DirectedEuler.Follows Transition.src Transition.dst s (fun _=>exhausted) es) :
    CostWalk B Q n s (es.map Transition.label) (es.map (Transition.cost B Q)).sum := by
  induction es generalizing s with
  | nil =>
    change s=(fun _=>exhausted) at h
    subst s
    exact CostWalk.stop
  | cons e p ih =>
    have hs := h.1
    subst s
    exact CostWalk.cons e.label e.step e.frame (ih _ h.2)

open Classical in
/-- Edge multiplicity feasibility with balance and weak active-support
connectivity. The occurrence list encodes nonnegative integer multiplicities;
the label counts and cost are the corresponding linear constraints. -/
def FlowCertificate (B : Bool) (Q : QuotientData ι) (n : ι→ℕ) (c : ℕ) : Prop :=
  ∃ es : List (Transition n),
    (∀ v,DirectedEuler.imbalance Transition.src Transition.dst es v =
       DirectedEuler.required (fun _ : ι=>untouched) (fun _=>exhausted) v) ∧
    DirectedEuler.supportConnected Transition.src Transition.dst es (fun _=>untouched) ∧
    (∀ i,(es.map Transition.label).count i=n i) ∧
    (es.map (Transition.cost B Q)).sum=c

theorem list_sum_perm {l l' : List ℕ} (h : l.Perm l') : l.sum=l'.sum := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [ih]
  | swap a b l => simp [Nat.add_left_comm]
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

open Classical in
/-- Full graph-independent Euler/Parikh reduction: accepted exact-label
cost walks iff an integer occurrence multiset satisfies balance, connectivity,
label totals, and cost. The nontrivial reverse implication uses the proved
directed Euler trail theorem, not an oracle or numerical certificate. -/
theorem automaton_cost_iff_flow (B : Bool) (Q : QuotientData ι) (n : ι→ℕ) (c : ℕ) :
    (∃ w : List ι,(∀ i,w.count i=n i) ∧ CostWalk B Q n (fun _=>untouched) w c) ↔
      FlowCertificate B Q n c := by
  classical
  constructor
  · rintro ⟨w,hcounts,hW⟩
    obtain ⟨es,hF,hm,hC⟩ := costWalk_to_edgeList hW
    refine ⟨es,DirectedEuler.follows_imbalance _ _ hF,
      DirectedEuler.follows_supportConnected _ _ hF,?_,hC⟩
    intro i
    rw [hm,hcounts]
  · rintro ⟨es,hbal,hconn,hcounts,hC⟩
    obtain ⟨p,hP,hF⟩ := DirectedEuler.directed_euler_trail Transition.src Transition.dst
      (fun _=>untouched) (fun _=>exhausted) es hbal hconn
    have hW := edgeList_to_costWalk B Q n _ p hF
    have hcost : (p.map (Transition.cost B Q)).sum=c :=
      (list_sum_perm (hP.map _)).trans hC
    refine ⟨p.map Transition.label,?_,?_⟩
    · intro i
      exact ((hP.map Transition.label).count_eq i).trans (hcounts i)
    · rwa [hcost] at hW

section Actual
variable (G : SimpleGraph V) [DecidableRel G.Adj] (f : V→ι) (Q : QuotientData ι)

/-- Actual graph ordering exact defect iff the automaton's edge-multiplicity
flow certificate exists. This completes the mathematical reduction used by
the FPT algorithm (the fixed-dimensional ILP complexity theorem is separate). -/
theorem literal_complete_order_cost_iff_flow (hQ : IsGraphQuotient G f Q)
    (B : Bool) (base : List V) (c : ℕ) (hb : CompleteOrder base) (hf : Function.Surjective f) :
    (∃ l : List V,CompleteOrder l ∧ literalCost G B [] l=c) ↔
      FlowCertificate B Q (fun i=>(base.map f).count i) c :=
  (literal_complete_order_cost_iff_automaton G f Q hQ B base c hb hf).trans
    (automaton_cost_iff_flow B Q _ c)

theorem literal_complete_type_exists_iff_flow (hQ : IsGraphQuotient G f Q)
    (B : Bool) (base : List V) (hb : CompleteOrder base) (hf : Function.Surjective f) :
    (∃ l : List V,CompleteOrder l ∧ LiteralValid G B [] l) ↔
      FlowCertificate B Q (fun i=>(base.map f).count i) 0 :=
  (literal_complete_type_exists_iff_automaton G f Q hQ B base hb hf).trans
    (automaton_cost_iff_flow B Q _ 0)
end Actual

#print axioms costWalk_to_edgeList
#print axioms edgeList_to_costWalk
#print axioms automaton_cost_iff_flow
#print axioms literal_complete_order_cost_iff_flow
#print axioms literal_complete_type_exists_iff_flow
end ParityFiveState
