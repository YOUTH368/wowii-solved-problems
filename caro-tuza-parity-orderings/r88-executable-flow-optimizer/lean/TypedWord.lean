import AutomatonObjective
namespace ParityAutomaton

theorem lift_label_perm {α : Type} (lab : α → Nat) (vs : List α) (w : List Nat)
    (h : (vs.map lab).Perm w) :
    ∃ order : List α, vs.Perm order ∧ order.map lab = w := by
  induction w generalizing vs with
  | nil =>
    have hnil : vs.map lab = [] := h.symm.nil_eq.symm
    have hv : vs=[] := List.map_eq_nil_iff.mp hnil
    subst vs
    exact ⟨[], List.Perm.nil, rfl⟩
  | cons a as ih =>
    have ha : a ∈ vs.map lab := h.mem_iff.mpr List.mem_cons_self
    obtain ⟨v,hv,hl⟩ := List.mem_map.mp ha
    obtain ⟨before,after,he⟩ := List.mem_iff_append.mp hv
    subst vs
    have hp : (before ++ v :: after).Perm (v :: (before ++ after)) := List.perm_middle
    have hm := hp.map lab
    have h' := hm.symm.trans h
    simp only [List.map_cons,hl] at h'
    obtain ⟨rest, hr, he⟩ := ih _ h'.cons_inv
    exact ⟨v::rest, hp.trans (hr.cons v), by simp [hl,he]⟩

theorem lift_exact_multiplicities {α : Type} (lab : α → Nat) (vs : List α) (w : List Nat)
    (h : ∀ t, count t (vs.map lab) = count t w) :
    ∃ order : List α, vs.Perm order ∧ order.map lab = w := by
  apply lift_label_perm lab vs w
  apply List.perm_iff_count.mpr
  intro t
  simpa only [List.count_eq_countP,count] using h t

theorem exact_multiplicities_iff {α : Type} (lab : α → Nat) (vs : List α) (w : List Nat) :
    (∀ t, count t (vs.map lab) = count t w) ↔
    ∃ order : List α, vs.Perm order ∧ order.map lab = w := by
  constructor
  · exact lift_exact_multiplicities lab vs w
  · rintro ⟨order,hp,he⟩ t
    rw [← he]
    exact (hp.map lab).countP_eq (fun a => a == t)

def homogeneous {α : Type} (lab : α → Nat) (A : α → α → Bool) (H : Nat → Nat → Bool) : Prop :=
  ∀ v u, v ≠ u → A v u = H (lab v) (lab u)

theorem physical_neighbors {α : Type} (lab : α → Nat) (A : α → α → Bool)
    (H : Nat → Nat → Bool) (hh : homogeneous lab A H)
    (v : α) (xs : List α) (hx : v ∉ xs) :
    xs.countP (A v) = (xs.map lab).countP (H (lab v)) := by
  rw [List.countP_map]
  apply List.countP_congr
  intro u hu
  have hne : v ≠ u := fun h => hx (h ▸ hu)
  simp [hh v u hne]

def physicalCharge {α : Type} (C : Nat → Bool) (B : Bool)
    (A : α → α → Bool) (lab : α → Nat) (past future : List α) (v : α) : Nat :=
  if C (lab v) && numericDefect B (past.countP (A v)) (future.countP (A v))
    then 1 else 0

def physicalObjective {α : Type} (C : Nat → Bool) (B : Bool)
    (A : α → α → Bool) (lab : α → Nat) (past : List α) : List α → Nat
  | [] => 0
  | a::as => physicalCharge C B A lab past as a +
      physicalObjective C B A lab (past++[a]) as

theorem physical_charge_exact {α : Type} (lab : α → Nat) (A : α → α → Bool)
    (H : Nat → Nat → Bool) (hh : homogeneous lab A H) (C : Nat → Bool) (B : Bool)
    (v : α) (past future : List α) (hp : v ∉ past) (hf : v ∉ future) :
    physicalCharge C B A lab past future v =
      actualCharge C B H (past.map lab) (future.map lab) (lab v) := by
  rw [physicalCharge,actualCharge,physical_neighbors lab A H hh v past hp,
    physical_neighbors lab A H hh v future hf]

theorem physical_objective_exact {α : Type} (lab : α → Nat) (A : α → α → Bool)
    (H : Nat → Nat → Bool) (hh : homogeneous lab A H) (C : Nat → Bool) (B : Bool)
    (past future : List α) (hp : (past++future).Nodup) :
    physicalObjective C B A lab past future =
      actualObjective C B H (past.map lab) (future.map lab) := by
  induction future generalizing past with
  | nil => rfl
  | cons v vs ih =>
    have hp' := List.nodup_append.mp hp
    have hvpast : v ∉ past := fun h => (hp'.2.2 v h v List.mem_cons_self) rfl
    have hvfuture : v ∉ vs := (List.nodup_cons.mp hp'.2.1).1
    have hn : ((past ++ [v]) ++ vs).Nodup := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hp
    rw [physicalObjective,physical_charge_exact lab A H hh C B v past vs hvpast hvfuture,
      ih _ hn,List.map_append,List.map_cons,List.map_nil]
    rfl

theorem lift_word_objective {α : Type} (lab : α → Nat) (A : α → α → Bool)
    (H : Nat → Nat → Bool) (hh : homogeneous lab A H) (C : Nat → Bool) (B : Bool)
    (vertices : List α) (w : List Nat) (hn : vertices.Nodup)
    (hm : ∀ t, count t (vertices.map lab) = count t w) :
    ∃ order : List α, vertices.Perm order ∧ order.map lab = w ∧
      physicalObjective C B A lab [] order = actualObjective C B H [] w := by
  obtain ⟨order,hp,he⟩ := lift_exact_multiplicities lab vertices w hm
  have hN : order.Nodup := hp.nodup_iff.mp hn
  refine ⟨order,hp,he,?_⟩
  have h := physical_objective_exact lab A H hh C B [] order (by simpa using hN)
  simpa [he] using h

theorem lift_automaton_cost {α : Type} (lab : α → Nat) (A : α → α → Bool)
    (H : Nat → Nat → Bool) (hh : homogeneous lab A H) (C : Nat → Bool) (B : Bool)
    (L : Nat → List Nat) (hL : exactLists H L)
    (vertices : List α) (w : List Nat) (q : State) (c : Nat)
    (hn : vertices.Nodup) (hm : ∀ t, count t (vertices.map lab) = count t w)
    (hPast : pastExact q []) (hTrace : CostTrace C B L q w c) :
    ∃ order : List α, vertices.Perm order ∧ order.map lab = w ∧
      physicalObjective C B A lab [] order = c := by
  obtain ⟨order,hp,he,hO⟩ := lift_word_objective lab A H hh C B vertices w hn hm
  exact ⟨order,hp,he,hO.trans (hTrace.objective H hL [] hPast).symm⟩

theorem physical_automaton_cost {α : Type} (lab : α → Nat) (A : α → α → Bool)
    (H : Nat → Nat → Bool) (hh : homogeneous lab A H) (C : Nat → Bool) (B : Bool)
    (L : Nat → List Nat) (hL : exactLists H L)
    (order : List α) (hn : order.Nodup) :
    CostTrace C B L (concrete [] (order.map lab)) (order.map lab)
      (physicalObjective C B A lab [] order) := by
  have h := physical_objective_exact lab A H hh C B [] order (by simpa using hn)
  rw [h]
  exact concrete_costTrace C B H L hL [] (order.map lab)

#print axioms lift_exact_multiplicities
#print axioms exact_multiplicities_iff
#print axioms physical_neighbors
#print axioms physical_charge_exact
#print axioms physical_objective_exact
#print axioms lift_word_objective
#print axioms lift_automaton_cost
#print axioms physical_automaton_cost
end ParityAutomaton
