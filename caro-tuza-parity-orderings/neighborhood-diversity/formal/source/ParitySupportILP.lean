/- SPDX-License-Identifier: MIT -/
import ParityIntegerMultiplicity
import Mathlib.Data.Finset.Dedup

set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace ParityFiveState
open St
variable {ι V : Type*} [Fintype ι] [DecidableEq ι]

/-- The whole transition-variable set, whose length is bounded in k alone. -/
def transitionList (n : ι→ℕ) : List (Transition n) :=
  Finset.univ.toList

theorem transitionList_nodup (n : ι→ℕ) : (transitionList n).Nodup :=
  Finset.nodup_toList _

theorem transitionList_complete (n : ι→ℕ) : ∀ e,e∈transitionList n := by
  intro e
  simp [transitionList]

theorem transitionList_length_bound (n : ι→ℕ) :
    (transitionList n).length ≤ 5^(Fintype.card ι)*Fintype.card ι*5 := by
  simpa [transitionList] using transition_card_bound n

/-- Connectivity check on a guessed support, independent of its unknown
integral transition multiplicities. -/
def supportOK (n : ι→ℕ) (S : Finset (Transition n)) : Prop :=
  ∀ A : (ι→St)→Prop,A (fun _=>untouched) →
    (∀ e∈S,A e.src↔A e.dst) →
    ∀ e∈S,A e.src∧A e.dst

open Classical in
/-- All constraints below are linear in the nonnegative integer variables
m_e after the support S is fixed. No connectivity test depends on m. -/
def SupportILP (B : Bool) (Q : QuotientData ι) (n : ι→ℕ) (c : ℕ)
    (S : Finset (Transition n)) (m : Transition n→ℕ) : Prop :=
  letI : DecidableEq (ι→St) := fun a b => Classical.propDecidable (a=b)
  (∀ v,
    (((transitionList n).map (fun e=>if e.src=v then m e else 0)).sum : ℤ) -
      (((transitionList n).map (fun e=>if e.dst=v then m e else 0)).sum : ℤ) =
        DirectedEuler.required (fun _ : ι=>untouched) (fun _=>exhausted) v) ∧
  (∀ i,((transitionList n).map (fun e=>if e.label=i then m e else 0)).sum=n i) ∧
  ((transitionList n).map (fun e=>m e*e.cost B Q)).sum=c ∧
  (∀ e∈S,1≤m e) ∧ (∀ e,e∉S→m e=0)

open Classical in
theorem linear_conditions_iff_support_ILP (B : Bool) (Q : QuotientData ι)
    (n : ι→ℕ) (c : ℕ) :
    (∃ m,LinearConditions B Q n c (transitionList n) m) ↔
      ∃ S : Finset (Transition n),supportOK n S ∧ ∃ m,SupportILP B Q n c S m := by
  classical
  constructor
  · rintro ⟨m,hbal,hconn,hlabel,hcost⟩
    let S : Finset (Transition n) := Finset.univ.filter (fun e=>0<m e)
    have hmem (e : Transition n) : e∈S ↔ 0<m e := by simp [S]
    refine ⟨S,?_,m,hbal,hlabel,hcost,?_,?_⟩
    · intro A hA hclose e he
      exact hconn A hA (fun a ha=>hclose a ((hmem a).mpr ha)) e ((hmem e).mp he)
    · intro e he
      exact (hmem e).mp he
    · intro e he
      have h : ¬0<m e := fun hp=>he ((hmem e).mpr hp)
      omega
  · rintro ⟨S,hconn,m,hbal,hlabel,hcost,hpos,hzero⟩
    have hmem (e : Transition n) : e∈S ↔ 0<m e := by
      constructor
      · exact hpos e
      · intro hp
        by_contra hn
        have := hzero e hn
        omega
    refine ⟨m,hbal,?_,hlabel,hcost⟩
    intro A hA hclose e he
    exact hconn A hA (fun a ha=>hclose a ((hmem a).mp ha)) e ((hmem e).mpr he)

theorem flow_iff_support_ILP (B : Bool) (Q : QuotientData ι) (n : ι→ℕ) (c : ℕ) :
    FlowCertificate B Q n c ↔
      ∃ S : Finset (Transition n),supportOK n S ∧ ∃ m,SupportILP B Q n c S m :=
  (flow_iff_linear_conditions B Q n c (transitionList n) (transitionList_nodup n)
    (transitionList_complete n)).trans (linear_conditions_iff_support_ILP B Q n c)

/-- Final graph-to-finite-support integer-program reduction. For each support
enumerate/check connectivity then solve the displayed linear constraints,
with at most 5^k*k*5 unknowns. Fixed-dimension ILP complexity is the cited
Lenstra theorem; no solver complexity is assumed inside Lean. -/
theorem literal_complete_order_cost_iff_support_ILP (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V→ι) (Q : QuotientData ι) (hQ : IsGraphQuotient G f Q)
    (B : Bool) (base : List V) (c : ℕ) (hb : CompleteOrder base) (hf : Function.Surjective f) :
    (∃ l : List V,CompleteOrder l ∧ literalCost G B [] l=c) ↔
      ∃ S : Finset (Transition (fun i=>(base.map f).count i)),supportOK _ S ∧
        ∃ m,SupportILP B Q _ c S m :=
  (literal_complete_order_cost_iff_flow G f Q hQ B base c hb hf).trans
    (flow_iff_support_ILP B Q _ c)

#print axioms transitionList_length_bound
#print axioms linear_conditions_iff_support_ILP
#print axioms flow_iff_support_ILP
#print axioms literal_complete_order_cost_iff_support_ILP
end ParityFiveState
