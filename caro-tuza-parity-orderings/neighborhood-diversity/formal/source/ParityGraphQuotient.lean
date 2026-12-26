/- SPDX-License-Identifier: MIT -/
import ParityCostWalk
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators
namespace ParityFiveState
open St
variable {ι V : Type*} [DecidableEq ι]

/-- Actual number of neighbors within a list of remaining distinct vertices. -/
def actualListDegree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (l : List V) : ℕ :=
  l.countP (fun x=>decide (G.Adj v x))

/-- Exact twin-partition adjacency specification, including clique and independent
classes, and arbitrary complete/empty cross-class adjacency. -/
def IsGraphQuotient (G : SimpleGraph V) (f : V→ι) (Q : QuotientData ι) : Prop :=
  (∀ i,i∉Q.nbr i) ∧
  ∀ v x, G.Adj v x ↔
    (f v=f x ∧ Q.clique (f v)=true ∧ v≠x) ∨ (f x∈Q.nbr (f v))

theorem sum_counts_cons (N : Finset ι) (i : ι) (w : List ι) :
    (∑ j∈N,(i::w).count j) = (∑ j∈N,w.count j) + if i∈N then 1 else 0 := by
  have h (j : ι) : (i::w).count j = w.count j + if i=j then 1 else 0 := by
    by_cases he : i=j <;> simp [he]
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq]

section Graph
variable (G : SimpleGraph V) [DecidableRel G.Adj] (f : V→ι) (Q : QuotientData ι)

theorem actualListDegree_tail (hQ : IsGraphQuotient G f Q) (v : V) (l : List V) (hv : v∉l) :
    actualListDegree G v l =
      (if Q.clique (f v) then (l.map f).count (f v) else 0) +
        ∑ j∈Q.nbr (f v), (l.map f).count j := by
  induction l with
  | nil => simp [actualListDegree]
  | cons x l ih =>
    have hvl : v∉l := fun h=>hv (List.mem_cons_of_mem _ h)
    have hvx : v≠x := fun h=>hv (by simp [h])
    have hideg := ih hvl
    rw [actualListDegree,List.countP_cons,List.map_cons,sum_counts_cons]
    change (l.countP (fun x=>decide (G.Adj v x)) + (if decide (G.Adj v x) then 1 else 0)) = _
    rw [←actualListDegree,hideg]
    by_cases hsame : f x=f v
    · have hA : G.Adj v x ↔ Q.clique (f v)=true := by
        rw [hQ.2 v x]
        simp [hsame,hQ.1 (f v),hvx]
      cases hc : Q.clique (f v) <;> simp [hA,hc,hsame,hQ.1 (f v)]; omega
    · have hA : G.Adj v x ↔ f x∈Q.nbr (f v) := by
        rw [hQ.2 v x]
        simp [Ne.symm hsame]
      by_cases hN : f x∈Q.nbr (f v)
      · simp [hA,hN,hsame]
        omega
      · simp [hA,hN,hsame]

/-- The predecessor degree read from an actual graph and a live distinct
head vertex is exactly the quotient degree for the current suffix counts. -/
theorem actualListDegree_head (hQ : IsGraphQuotient G f Q) (v : V) (l : List V) (hv : v∉l) :
    actualListDegree G v l = degree (Q.clique (f v)) (Q.nbr (f v))
      (fun j=>((v::l).map f).count j) (f v) := by
  rw [actualListDegree_tail G f Q hQ v l hv]
  unfold degree
  simp only [List.map_cons,sum_counts_cons,List.count_cons_self]
  have hnot := hQ.1 (f v)
  simp [hnot]

omit [DecidableEq ι] in
/-- Actual list degree is invariant under reordering the counted vertices. -/
theorem actualListDegree_perm (v : V) {l l' : List V} (h : l.Perm l') :
    actualListDegree G v l = actualListDegree G v l' := by
  unfold actualListDegree
  exact h.countP_eq _

/-- Order-independent original degree, for any live vertex in a duplicate-free
enumeration. -/
theorem actualListDegree_live (hQ : IsGraphQuotient G f Q) (v : V) (l : List V) (hN : l.Nodup) (hv : v∈l) :
    actualListDegree G v l = degree (Q.clique (f v)) (Q.nbr (f v))
      (fun j=>(l.map f).count j) (f v) := by
  obtain ⟨a,b,rfl,_⟩ := List.eq_append_cons_of_mem hv
  have hP : (v::(a++b)).Perm (a++v::b) := List.perm_middle.symm
  have hN' := hP.nodup_iff.mpr hN
  have hnot := (List.nodup_cons.mp hN').1
  rw [←actualListDegree_perm G v hP]
  have hself : actualListDegree G v (v::(a++b)) = actualListDegree G v (a++b) := by
    simp [actualListDegree]
  rw [hself,actualListDegree_head G f Q hQ v _ hnot]
  congr 1
  funext j
  exact (hP.map f).count_eq j

/-- Actual graph violation condition, using the full original degree to
detect the Type-B exception. -/
def graphLegal (B : Bool) (base : List V) (v : V) (l : List V) : Prop :=
  actualListDegree G v l=0 ∨ actualListDegree G v l%2=1 ∨
    (B=true ∧ actualListDegree G v l=actualListDegree G v base)

def graphCost (B : Bool) (base : List V) : List V→ℕ
  | [] => 0
  | v::l => defectBit (graphLegal G B base v l) + graphCost B base l

theorem graphLegal_eq_quotient (hQ : IsGraphQuotient G f Q) (B : Bool) (base : List V) (v : V) (l : List V)
    (hb : base.Nodup) (hvb : v∈base) (hv : v∉l) :
    graphLegal G B base v l ↔
      actualLegal B Q (fun j=>(base.map f).count j) (fun j=>((v::l).map f).count j) (f v) := by
  unfold graphLegal actualLegal legalA
  rw [actualListDegree_head G f Q hQ v l hv,actualListDegree_live G f Q hQ v base hb hvb]
  exact or_assoc.symm

theorem graphCost_eq_wordCost (hQ : IsGraphQuotient G f Q) (B : Bool) (base l : List V)
    (hb : base.Nodup) (hl : l.Nodup) (hmem : ∀ v∈l,v∈base) :
    graphCost G B base l = wordCost B Q (fun j=>(base.map f).count j) (l.map f) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    have hN := List.nodup_cons.mp hl
    rw [graphCost,List.map_cons,wordCost,ih hN.2 (fun x hx=>hmem x (List.mem_cons_of_mem _ hx))]
    congr 1
    exact defectBit_congr (graphLegal_eq_quotient G f Q hQ B base v l hb
      (hmem v (by simp)) hN.1)

end Graph

omit [DecidableEq ι] in
/-- Generic lifting of a label permutation to a permutation of actual
vertices. Generalizes the earlier complete-multipartite lifting lemma. -/
theorem lift_label_perm (f : V→ι) (w : List ι) (l : List V)
    (h : (l.map f).Perm w) : ∃ z : List V,z.Perm l ∧ z.map f=w := by
  induction w generalizing l with
  | nil =>
    have hl : l=[] := by
      have hh := h.length_eq
      simp at hh
      exact hh
    subst l
    exact ⟨[],List.Perm.nil,rfl⟩
  | cons i w ih =>
    have hi : i∈l.map f := h.mem_iff.mpr (by simp)
    obtain ⟨v,hv,hvi⟩ := List.mem_map.mp hi
    obtain ⟨l₁,l₂,rfl,_⟩ := List.eq_append_cons_of_mem hv
    have hP : (v::(l₁++l₂)).Perm (l₁++v::l₂) := List.perm_middle.symm
    have hM := (hP.map f).trans h
    simp only [List.map_cons,hvi] at hM
    obtain ⟨z,hz,hm⟩ := ih _ hM.cons_inv
    exact ⟨v::z,(hz.cons v).trans hP,by simp [hvi,hm]⟩

section Actual
variable (G : SimpleGraph V) [DecidableRel G.Adj] (f : V→ι) (Q : QuotientData ι)

/-- The actual graph optimum problem is precisely the exact-letter walk
problem of the five-state automaton, for every possible violation total.
This includes recognition (c=0) and optimization, not just witness transfer.
A duplicate-free complete enumeration of the graph gives the real orders. -/
theorem graph_cost_exists_iff_automaton (hQ : IsGraphQuotient G f Q) (B : Bool) (base : List V) (c : ℕ)
    (hb : base.Nodup) (hn : ∀ j,0<(base.map f).count j) :
    (∃ l : List V,l.Perm base ∧ graphCost G B base l=c) ↔
      (∃ w : List ι,(∀ j,w.count j=(base.map f).count j) ∧
        CostWalk B Q (fun j=>(base.map f).count j) (fun _=>untouched) w c) := by
  constructor
  · rintro ⟨l,hP,hC⟩
    have hc : ∀ j,(l.map f).count j=(base.map f).count j := fun j=>(hP.map f).count_eq j
    refine ⟨l.map f,hc,?_⟩
    apply (exact_word_cost_walk_iff B Q _ _ c hn hc).mpr
    rw [←graphCost_eq_wordCost G f Q hQ B base l hb (hP.nodup_iff.mpr hb)
      (fun v hv=>hP.mem_iff.mp hv),hC]
  · rintro ⟨w,hc,hW⟩
    have hP : (base.map f).Perm w :=
      List.perm_iff_count.mpr (fun j=>(hc j).symm)
    obtain ⟨l,hl,he⟩ := lift_label_perm f w base hP
    refine ⟨l,hl,?_⟩
    rw [graphCost_eq_wordCost G f Q hQ B base l hb (hl.nodup_iff.mpr hb)
      (fun v hv=>hl.mem_iff.mp hv),he]
    exact ((exact_word_cost_walk_iff B Q _ w c hn hc).mp hW).symm

end Actual

#print axioms sum_counts_cons
#print axioms actualListDegree_tail
#print axioms actualListDegree_head
#print axioms actualListDegree_live
#print axioms graphLegal_eq_quotient
#print axioms graphCost_eq_wordCost
#print axioms lift_label_perm
#print axioms graph_cost_exists_iff_automaton
end ParityFiveState
