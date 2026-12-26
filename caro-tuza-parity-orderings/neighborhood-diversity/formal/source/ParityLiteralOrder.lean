/- SPDX-License-Identifier: MIT -/
import ParityGraphQuotient

set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace ParityFiveState
open St
variable {ι V : Type*} [DecidableEq ι]

/-- Literal Workshop §7 test in a reverse enumeration: earlier neighbors
in the requested forward order are exactly those in l, and later neighbors
are those already removed (seen). -/
def literalLegal (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Bool) (seen : List V) (v : V) (l : List V) : Prop :=
  actualListDegree G v l=0 ∨ actualListDegree G v l%2=1 ∨
    (B=true ∧ ∀ x∈seen,¬G.Adj v x)

omit [DecidableEq ι] in
theorem graphLegal_iff_literal (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Bool) (base seen : List V) (v : V) (l : List V)
    (hP : base.Perm (seen++v::l)) :
    graphLegal G B base v l ↔ literalLegal G B seen v l := by
  have hsum : actualListDegree G v base =
      actualListDegree G v seen + actualListDegree G v l := by
    rw [actualListDegree_perm G v hP]
    simp [actualListDegree]
  have hzero : actualListDegree G v l = actualListDegree G v base ↔
      ∀ x∈seen, ¬G.Adj v x := by
    rw [hsum]
    calc
      _ ↔ actualListDegree G v seen = 0 := by omega
      _ ↔ _ := by simp [actualListDegree]
  simp only [graphLegal,literalLegal,hzero]

/-- Literal defect count; the graph predicate tests the true earlier/later
neighbor condition, not an abstract degree certificate. -/
def literalCost (G : SimpleGraph V) [DecidableRel G.Adj] (B : Bool)
    (seen : List V) : List V→ℕ
  | [] => 0
  | v::l => defectBit (literalLegal G B seen v l) + literalCost G B (v::seen) l

omit [DecidableEq ι] in
theorem graphCost_eq_literalCost (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Bool) (base seen l : List V) (hP : base.Perm (seen++l)) :
    graphCost G B base l = literalCost G B seen l := by
  induction l generalizing seen with
  | nil => rfl
  | cons v l ih =>
    have hP' : base.Perm ((v::seen)++l) := hP.trans List.perm_middle
    rw [graphCost,literalCost,graphLegal_iff_literal G B base seen v l hP,
      ih (v::seen) hP']

/-- Literal validity of every member of the requested forward ordering,
represented by the reverse list. -/
def LiteralValid (G : SimpleGraph V) [DecidableRel G.Adj] (B : Bool)
    (seen : List V) : List V→Prop
  | [] => True
  | v::l => literalLegal G B seen v l ∧ LiteralValid G B (v::seen) l

theorem defectBit_eq_zero {P : Prop} : defectBit P=0 ↔ P := by
  classical
  by_cases h : P <;> simp [defectBit,h]

omit [DecidableEq ι] in
theorem literalCost_zero_iff (G : SimpleGraph V) [DecidableRel G.Adj] (B : Bool)
    (seen l : List V) : literalCost G B seen l=0 ↔ LiteralValid G B seen l := by
  induction l generalizing seen with
  | nil => simp [literalCost,LiteralValid]
  | cons v l ih =>
    simp only [literalCost,LiteralValid,Nat.add_eq_zero_iff,defectBit_eq_zero,ih]

/-- A complete enumeration is an order of all actual vertices exactly once. -/
def CompleteOrder (l : List V) : Prop := l.Nodup ∧ ∀ v : V,v∈l

theorem perm_complete_order {base l : List V} (hb : CompleteOrder base) :
    l.Perm base ↔ CompleteOrder l := by
  constructor
  · intro hp
    exact ⟨hp.nodup_iff.mpr hb.1,fun v=>hp.mem_iff.mpr (hb.2 v)⟩
  · intro hl
    exact List.perm_ext_iff_of_nodup hl.1 hb.1 |>.mpr (fun v=>⟨fun _=>hb.2 v,fun _=>hl.2 v⟩)

theorem positive_class_counts (f : V→ι) (base : List V)
    (hb : CompleteOrder base) (hf : Function.Surjective f) :
    ∀ j,0<(base.map f).count j := by
  intro j
  obtain ⟨v,rfl⟩ := hf j
  exact List.count_pos_iff.mpr (List.mem_map.mpr ⟨v,hb.2 v,rfl⟩)

section Endpoints
variable (G : SimpleGraph V) [DecidableRel G.Adj] (f : V→ι) (Q : QuotientData ι)

/-- Exact actual ordering defect attainable iff a weighted five-state
automaton walk with that cost exists. Strong form: all vertices included
exactly once, no empty quotient classes, and the literal Type B exception. -/
theorem literal_complete_order_cost_iff_automaton (hQ : IsGraphQuotient G f Q)
    (B : Bool) (base : List V) (c : ℕ) (hb : CompleteOrder base) (hf : Function.Surjective f) :
    (∃ l : List V,CompleteOrder l ∧ literalCost G B [] l=c) ↔
      (∃ w : List ι,(∀ j,w.count j=(base.map f).count j) ∧
        CostWalk B Q (fun j=>(base.map f).count j) (fun _=>untouched) w c) := by
  rw [←graph_cost_exists_iff_automaton G f Q hQ B base c hb.1 (positive_class_counts f base hb hf)]
  constructor
  · rintro ⟨l,hl,hC⟩
    have hP := (perm_complete_order hb).mpr hl
    refine ⟨l,hP,?_⟩
    have hp' : base.Perm ([]++l) := by simpa using hP.symm
    exact (graphCost_eq_literalCost G B base [] l hp').trans hC
  · rintro ⟨l,hl,hC⟩
    have hP' : base.Perm ([]++l) := by simpa using hl.symm
    exact ⟨l,(perm_complete_order hb).mp hl,
      (graphCost_eq_literalCost G B base [] l hP').symm.trans hC⟩

/-- Actual existence of a Type-A (B=false) or Type-B (B=true) order,
not merely of a valid label word, is equivalent to an accepted zero-cost
walk. This is the fully formalized graph-to-automaton decision reduction. -/
theorem literal_complete_type_exists_iff_automaton (hQ : IsGraphQuotient G f Q)
    (B : Bool) (base : List V) (hb : CompleteOrder base) (hf : Function.Surjective f) :
    (∃ l : List V,CompleteOrder l ∧ LiteralValid G B [] l) ↔
      (∃ w : List ι,(∀ j,w.count j=(base.map f).count j) ∧
        CostWalk B Q (fun j=>(base.map f).count j) (fun _=>untouched) w 0) := by
  simp only [←literalCost_zero_iff]
  exact literal_complete_order_cost_iff_automaton G f Q hQ B base 0 hb hf

end Endpoints
#print axioms graphLegal_iff_literal
#print axioms graphCost_eq_literalCost
#print axioms literalCost_zero_iff
#print axioms perm_complete_order
#print axioms positive_class_counts
#print axioms literal_complete_order_cost_iff_automaton
#print axioms literal_complete_type_exists_iff_automaton
end ParityFiveState
