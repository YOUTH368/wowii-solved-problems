/- SPDX-License-Identifier: MIT -/
import ParityTransitionCount

set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace ParityFiveState
open St

section Generic
variable {E A : Type*}

/-- Expand a nonnegative integer vector over an enumeration into its
occurrence list. -/
def expand (m : E→ℕ) : List E→List E
  | [] => []
  | e::l => List.replicate (m e) e ++ expand m l

theorem expand_map_count [DecidableEq A] (m : E→ℕ) (f : E→A) (all : List E) (a : A) :
    ((expand m all).map f).count a =
      (all.map (fun e=>if f e=a then m e else 0)).sum := by
  induction all with
  | nil => rfl
  | cons e l ih =>
    simp [expand,List.count_replicate,ih]

theorem expand_map_sum (m : E→ℕ) (f : E→ℕ) (all : List E) :
    ((expand m all).map f).sum = (all.map (fun e=>m e*f e)).sum := by
  induction all with
  | nil => rfl
  | cons e l ih =>
    simp [expand,ih]

theorem mem_expand_iff (m : E→ℕ) (all : List E) (e : E) :
    e∈expand m all ↔ e∈all ∧ 0<m e := by
  induction all with
  | nil => simp [expand]
  | cons x l ih =>
    simp only [expand,List.mem_append,List.mem_replicate,ih,List.mem_cons]
    constructor
    · rintro (⟨h,rfl⟩|⟨h,hp⟩)
      · exact ⟨Or.inl rfl,Nat.pos_of_ne_zero h⟩
      · exact ⟨Or.inr h,hp⟩
    · rintro ⟨rfl|h,hp⟩
      · exact Or.inl ⟨Nat.ne_of_gt hp,rfl⟩
      · exact Or.inr ⟨h,hp⟩

theorem sum_indicator_nodup [DecidableEq E] (m : E→ℕ) (all : List E) (e : E)
    (hn : all.Nodup) :
    (all.map (fun x=>if x=e then m x else 0)).sum = if e∈all then m e else 0 := by
  induction all with
  | nil => simp
  | cons x l ih =>
    have h := List.nodup_cons.mp hn
    by_cases he : x=e
    · subst x
      simp [h.1,ih h.2]
    · simp [he,Ne.symm he,ih h.2]

theorem expand_count_of_complete [DecidableEq E] (m : E→ℕ) (all : List E)
    (hn : all.Nodup) (ha : ∀ e,e∈all) (e : E) :
    (expand m all).count e=m e := by
  have h := expand_map_count m id all e
  simpa [id, sum_indicator_nodup m all e hn,ha e] using h

theorem expand_count_perm [DecidableEq E] (all es : List E)
    (hn : all.Nodup) (ha : ∀ e,e∈all) :
    (expand (fun e=>es.count e) all).Perm es :=
  List.perm_iff_count.mpr (fun e=>expand_count_of_complete _ all hn ha e)

end Generic

section Automaton
variable {ι : Type*} [DecidableEq ι]

open Classical in
def EdgeConditions (B : Bool) (Q : QuotientData ι) (n : ι→ℕ) (c : ℕ)
    (es : List (Transition n)) : Prop :=
  (∀ v,DirectedEuler.imbalance Transition.src Transition.dst es v =
     DirectedEuler.required (fun _ : ι=>untouched) (fun _=>exhausted) v) ∧
  DirectedEuler.supportConnected Transition.src Transition.dst es (fun _=>untouched) ∧
  (∀ i,(es.map Transition.label).count i=n i) ∧
  (es.map (Transition.cost B Q)).sum=c

open Classical in
theorem edgeConditions_perm {B : Bool} {Q : QuotientData ι} {n : ι→ℕ} {c : ℕ}
    {es es' : List (Transition n)} (hP : es.Perm es') :
    EdgeConditions B Q n c es ↔ EdgeConditions B Q n c es' := by
  classical
  have hconn : DirectedEuler.supportConnected Transition.src Transition.dst es (fun _=>untouched) ↔
      DirectedEuler.supportConnected Transition.src Transition.dst es' (fun _=>untouched) := by
    unfold DirectedEuler.supportConnected
    simp only [hP.mem_iff]
  unfold EdgeConditions
  simp only [DirectedEuler.imbalance_perm _ _ hP,hconn,(hP.map Transition.label).count_eq,
    list_sum_perm (hP.map (Transition.cost B Q))]

open Classical in
/-- Linear equations and connected support in a finite enumeration of the
transition set. The variables are precisely the nonnegative multiplicities.
Restricting to a guessed support makes positivity constraints linear too. -/
def LinearConditions (B : Bool) (Q : QuotientData ι) (n : ι→ℕ) (c : ℕ)
    (all : List (Transition n)) (m : Transition n→ℕ) : Prop :=
  (∀ v,
    ((all.map (fun e=>if e.src=v then m e else 0)).sum : ℤ) -
      ((all.map (fun e=>if e.dst=v then m e else 0)).sum : ℤ) =
        DirectedEuler.required (fun _ : ι=>untouched) (fun _=>exhausted) v) ∧
  (∀ A : (ι→St)→Prop,A (fun _=>untouched) →
    (∀ e,0<m e→(A e.src↔A e.dst)) →
    ∀ e,0<m e→A e.src∧A e.dst) ∧
  (∀ i,(all.map (fun e=>if e.label=i then m e else 0)).sum=n i) ∧
  (all.map (fun e=>m e*e.cost B Q)).sum=c

open Classical in
theorem linearConditions_iff_expand (B : Bool) (Q : QuotientData ι) (n : ι→ℕ)
    (c : ℕ) (all : List (Transition n)) (m : Transition n→ℕ) (ha : ∀ e,e∈all) :
    LinearConditions B Q n c all m ↔ EdgeConditions B Q n c (expand m all) := by
  classical
  unfold LinearConditions EdgeConditions DirectedEuler.imbalance DirectedEuler.supportConnected
  simp only [expand_map_count,expand_map_sum,mem_expand_iff,ha,true_and]

open Classical in
/-- The list-occurrence certificate is exactly a feasible nonnegative
integer vector, with linear balance, label-total and cost equations and
support-connectivity condition. No connectedness gap from flow alone. -/
theorem flow_iff_linear_conditions (B : Bool) (Q : QuotientData ι) (n : ι→ℕ)
    (c : ℕ) (all : List (Transition n)) (hn : all.Nodup) (ha : ∀ e,e∈all) :
    FlowCertificate B Q n c ↔ ∃ m,LinearConditions B Q n c all m := by
  classical
  change (∃ es,EdgeConditions B Q n c es) ↔ _
  constructor
  · rintro ⟨es,hE⟩
    let m : Transition n→ℕ := fun e=>es.count e
    refine ⟨m,(linearConditions_iff_expand B Q n c all m ha).mpr ?_⟩
    exact (edgeConditions_perm (expand_count_perm all es hn ha)).mpr hE
  · rintro ⟨m,hm⟩
    exact ⟨expand m all,(linearConditions_iff_expand B Q n c all m ha).mp hm⟩

end Automaton

#print axioms expand_map_count
#print axioms expand_map_sum
#print axioms expand_count_perm
#print axioms edgeConditions_perm
#print axioms linearConditions_iff_expand
#print axioms flow_iff_linear_conditions
end ParityFiveState
