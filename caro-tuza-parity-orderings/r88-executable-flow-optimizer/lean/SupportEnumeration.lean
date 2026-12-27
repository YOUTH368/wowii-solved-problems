import CountFlow
namespace DirectedEuler

variable {E V T : Type}

/-- Deterministic enumeration of all possible positive edge supports, preserving
    input order. With distinct types each mathematical subset appears once. -/
def allSupports : List E → List (List E)
  | [] => [[]]
  | e::es => allSupports es ++ (allSupports es).map (e::·)

theorem allSupports_length (types : List E) :
    (allSupports types).length=2^types.length := by
  induction types with
  | nil => rfl
  | cons e es ih =>
    simp [allSupports,ih,Nat.pow_succ]
    omega

theorem allSupports_exact (types P : List E) : P∈allSupports types ↔ P.Sublist types := by
  induction types generalizing P with
  | nil => simp [allSupports]
  | cons e es ih =>
    rw [allSupports,List.mem_append,List.mem_map,List.sublist_cons_iff]
    constructor
    · intro h
      rcases h with h| ⟨Q,hQ,he⟩
      · exact Or.inl ((ih P).mp h)
      · exact Or.inr ⟨Q,he.symm,(ih Q).mp hQ⟩
    · intro h
      rcases h with h| ⟨Q,he,hQ⟩
      · exact Or.inl ((ih P).mpr h)
      · exact Or.inr ⟨Q,(ih Q).mpr hQ,he.symm⟩

theorem positiveSupport_enumerated (types : List E) (x : E→Nat) :
    positiveSupport types x ∈ allSupports types :=
  (allSupports_exact _ _).mpr List.filter_sublist

theorem allSupports_nodup (types : List E) (ht : types.Nodup) :
    (allSupports types).Nodup := by
  induction types with
  | nil => simp [allSupports]
  | cons e es ih =>
    obtain ⟨hn,ht'⟩ := List.nodup_cons.mp ht
    unfold allSupports
    apply List.nodup_append.mpr
    refine ⟨ih ht',?_,?_⟩
    · exact List.Pairwise.map (e::·) (fun _ _ h he => h (List.cons.inj he).2) (ih ht')
    · intro P hP Q hQ hEq
      obtain ⟨R,hR,h⟩ := List.mem_map.mp hQ
      have he : e∈P := by rw [hEq,← h]; exact List.mem_cons_self
      exact hn (((allSupports_exact es P).mp hP).subset he)

/-- Linear support constraints: every enumerated variable is positive on the
    chosen support, exactly zero off it. Variables have Nat type. -/
def supportConstraints (types P : List E) (x : E→Nat) : Prop :=
  ∀ e∈types, (e∈P → 1≤x e) ∧ (e∉P → x e=0)

theorem actual_support_constraints (types : List E) (x : E→Nat) :
    supportConstraints types (positiveSupport types x) x := by
  intro e he
  constructor
  · intro h
    have hx := (mem_expandCounts types x e).mp ((mem_positiveSupport types x e).mp h)
    omega
  · intro h
    by_cases hx : x e=0
    · exact hx
    · exfalso
      exact h ((mem_positiveSupport types x e).mpr ((mem_expandCounts types x e).mpr ⟨he,hx⟩))

theorem support_mem_constraints (types P : List E) (x : E→Nat)
    (hP : P∈allSupports types) (h : supportConstraints types P x) :
    ∀ e, e∈P ↔ e∈positiveSupport types x := by
  intro e
  rw [mem_positiveSupport,mem_expandCounts]
  constructor
  · intro he
    have hm : e∈types := ((allSupports_exact types P).mp hP).subset he
    have hp := (h e hm).1 he
    exact ⟨hm,by omega⟩
  · rintro ⟨hm,hx⟩
    classical
    by_cases he : e∈P
    · exact he
    · exact False.elim (hx ((h e hm).2 he))

theorem support_connected_ext (src dst : E→V) (s : V) (xs ys : List E)
    (h : ∀ e, e∈xs ↔ e∈ys) :
    SupportConnected src dst s xs ↔ SupportConnected src dst s ys := by
  constructor
  · intro hc P hs he e hm
    exact hc P hs (fun f hf => he f ((h f).mp hf)) e ((h e).mpr hm)
  · intro hc P hs he e hm
    exact hc P hs (fun f hf => he f ((h f).mpr hf)) e ((h e).mp hm)

theorem support_connected_constraints (src dst : E→V) (s : V)
    (types P : List E) (x : E→Nat)
    (hP : P∈allSupports types) (h : supportConstraints types P x) :
    SupportConnected src dst s P ↔ SupportConnected src dst s (positiveSupport types x) :=
  support_connected_ext src dst s _ _ (support_mem_constraints types P x hP h)

theorem count_bound_by_label [DecidableEq T] (label : E→T) (types : List E) (x : E→Nat)
    (e : E) (he : e∈types) : x e≤linearLabelCount label types x (label e) := by
  induction types with
  | nil => contradiction
  | cons a as ih =>
    rcases List.mem_cons.mp he with h|h
    · subst a
      simp [linearLabelCount]
    · have H := ih h
      unfold linearLabelCount at H ⊢
      simp only [List.map_cons,List.sum_cons]
      omega

/-- Per support, all numerical tests are linear in the integer variables x.
    Connectivity depends only on the enumerated support P, not its counts. -/
def feasibleOnSupport [DecidableEq V] [DecidableEq T] (src dst : E→V)
    (label : E→T) (weight : E→Nat) (types P : List E) (x : E→Nat)
    (s t : V) (multiplicity : T→Nat) (charge : Nat) : Prop :=
  P∈allSupports types ∧ SupportConnected src dst s P ∧ supportConstraints types P x ∧
    (∀ v, linearBalance src dst types x v=delta s v-delta t v) ∧
    (∀ a, linearLabelCount label types x a=multiplicity a) ∧
    (types.map (fun e => x e * weight e)).sum=charge

theorem feasibleOnSupport_variable_bound [DecidableEq V] [DecidableEq T]
    (src dst : E→V) (label : E→T) (weight : E→Nat) (types P : List E)
    (x : E→Nat) (s t : V) (multiplicity : T→Nat) (charge : Nat)
    (h : feasibleOnSupport src dst label weight types P x s t multiplicity charge)
    (e : E) (he : e∈types) : x e≤multiplicity (label e) := by
  rw [← h.2.2.2.2.1 (label e)]
  exact count_bound_by_label label types x e he

/-- Exact positive-support enumeration reduction: a feasible integer assignment
    on one enumerated, weakly connected support is equivalent to an actual
    source-target directed trail with the specified edge multiplicities,
    label counts, and cost. The support search has exactly 2^|types| entries. -/
theorem supportFlow_iff [DecidableEq E] [BEq E] [LawfulBEq E]
    [DecidableEq V] [DecidableEq T] (src dst : E→V)
    (label : E→T) (weight : E→Nat) (types : List E) (x : E→Nat) (ht : types.Nodup)
    (s t : V) (multiplicity : T→Nat) (charge : Nat) :
    (∃ P, feasibleOnSupport src dst label weight types P x s t multiplicity charge) ↔
    ∃ w : List E, (∀ e, edgeCount e w=if e∈types then x e else 0) ∧
      Walk src dst s t w ∧ (∀ a, labelCount label a w=multiplicity a) ∧ weighted weight w=charge := by
  constructor
  · rintro ⟨P,hP,hconn,hv,hb,hm,hc⟩
    apply (countFlow_iff src dst label weight types x ht s t multiplicity charge).mp
    exact ⟨hb,(support_connected_constraints src dst s types P x hP hv).mp hconn,hm,hc⟩
  · intro h
    obtain ⟨hb,hconn,hm,hc⟩ := (countFlow_iff src dst label weight types x ht s t multiplicity charge).mpr h
    exact ⟨positiveSupport types x,positiveSupport_enumerated types x,hconn,
      actual_support_constraints types x,hb,hm,hc⟩

theorem supportFlow_exists_iff [DecidableEq E] [BEq E] [LawfulBEq E]
    [DecidableEq V] [DecidableEq T] (src dst : E→V)
    (label : E→T) (weight : E→Nat) (types : List E) (ht : types.Nodup)
    (s t : V) (multiplicity : T→Nat) (charge : Nat) :
    (∃ P x, feasibleOnSupport src dst label weight types P x s t multiplicity charge) ↔
    ∃ w : List E, (∀ e∈w, e∈types) ∧
      Walk src dst s t w ∧ (∀ a, labelCount label a w=multiplicity a) ∧ weighted weight w=charge := by
  constructor
  · rintro ⟨P,x,h⟩
    obtain ⟨w,he,hw,hm,hc⟩ := (supportFlow_iff src dst label weight types x ht s t multiplicity charge).mp ⟨P,h⟩
    refine ⟨w,?_,hw,hm,hc⟩
    intro e hew
    classical
    by_cases hm' : e∈types
    · exact hm'
    · have hz : edgeCount e w=0 := by simp only [he e,if_neg hm']
      have hzero := List.countP_eq_zero.mp hz e hew
      simp at hzero
  · rintro ⟨w,hw,htrail,hm,hc⟩
    let x := fun e => edgeCount e w
    have he : ∀ e, edgeCount e w = if e∈types then x e else 0 := by
      intro e
      classical
      by_cases h : e∈types
      · simp [h,x]
      · rw [if_neg h]
        apply List.countP_eq_zero.mpr
        intro a ha hEq
        have h' : a=e := of_decide_eq_true hEq
        subst a
        exact h (hw e ha)
    obtain ⟨P,hP⟩ := (supportFlow_iff src dst label weight types x ht s t multiplicity charge).mpr
      ⟨w,he,htrail,hm,hc⟩
    exact ⟨P,x,hP⟩

#print axioms allSupports_length
#print axioms allSupports_exact
#print axioms allSupports_nodup
#print axioms positiveSupport_enumerated
#print axioms actual_support_constraints
#print axioms support_mem_constraints
#print axioms support_connected_constraints
#print axioms count_bound_by_label
#print axioms feasibleOnSupport_variable_bound
#print axioms supportFlow_iff
#print axioms supportFlow_exists_iff
end DirectedEuler
