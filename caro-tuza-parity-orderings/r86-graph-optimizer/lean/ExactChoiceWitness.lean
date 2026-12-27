import ExactMinPlus

namespace ExactMinPlus
variable {S W : Type}

/-- One entry is selected from every row, with its physical witness retained. -/
inductive RowChoices : List (List (Entry S W)) → List (Entry S W) → Prop
  | nil : RowChoices [] []
  | cons {row : List (Entry S W)} {rows : List (List (Entry S W))}
      {a : Entry S W} {as : List (Entry S W)} :
      a∈row → RowChoices rows as → RowChoices (row::rows) (a::as)

theorem choices_length {rows : List (List (Entry S W))} {as : List (Entry S W)}
    (h : RowChoices rows as) : as.length = rows.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem raw_iff_choices (combine : S → S → S) (start : List (Entry S W))
    (rows : List (List (Entry S W))) (z : Entry S W) :
    z∈raw combine start rows ↔
      ∃ x∈start, ∃ choices : List (Entry S W),
        RowChoices rows choices ∧ choices.foldl (advance combine) x=z := by
  induction rows generalizing start with
  | nil =>
    constructor
    · intro hz
      exact ⟨z,hz,[],RowChoices.nil,rfl⟩
    · rintro ⟨x,hx,as,has,he⟩
      cases has
      simpa using he ▸ hx
  | cons row rows ih =>
    constructor
    · intro hz
      obtain ⟨v,hv,as,has,he⟩ := (ih (expand combine start row)).mp hz
      obtain ⟨x,hx,a,ha,he'⟩ := (expand_member combine start row v).mp hv
      refine ⟨x,hx,a::as,RowChoices.cons ha has,?_⟩
      simp [List.foldl_cons,he',he]
    · rintro ⟨x,hx,as,has,he⟩
      cases has with
      | cons ha htail =>
        apply (ih (expand combine start row)).mpr
        exact ⟨advance combine x _,(expand_member combine start row _).mpr ⟨x,hx,_,ha,rfl⟩,_,htail,he⟩

theorem chosen_witness_fold (combine : S → S → S)
    (start : Entry S W) (as : List (Entry S W)) :
    (as.foldl (advance combine) start).witness =
      start.witness++(as.map Entry.witness).flatten := by
  induction as generalizing start with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons,ih,advance,List.map_cons,List.flatten_cons]
    rw [List.append_assoc]

theorem chosen_cost_fold (combine : S → S → S)
    (start : Entry S W) (as : List (Entry S W)) :
    (as.foldl (advance combine) start).cost =
      start.cost+(as.map Entry.cost).sum := by
  induction as generalizing start with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons,ih,advance,List.map_cons,List.sum_cons]
    omega

theorem chosen_signature_fold (combine : S → S → S)
    (start : Entry S W) (as : List (Entry S W)) :
    (as.foldl (advance combine) start).signature =
      (as.map Entry.signature).foldl combine start.signature := by
  induction as generalizing start with
  | nil => rfl
  | cons a as ih => simp [ih,advance]

/-- Reconstruct actual per-component choices from the globally optimal returned
entry, including their concatenated witness and sum of costs. -/
theorem optimizer_choice_witness [DecidableEq S] (combine : S → S → S)
    (penalty : S → Nat) (start : Entry S W) (rows : List (List (Entry S W)))
    (z : Entry S W)
    (hz : chooseMinimum penalty (dp combine [start] rows)=some z) :
    ∃ as : List (Entry S W), RowChoices rows as ∧
      z.witness = start.witness++(as.map Entry.witness).flatten ∧
      z.cost = start.cost+(as.map Entry.cost).sum ∧
      z.signature = (as.map Entry.signature).foldl combine start.signature ∧
      ∀ bs : List (Entry S W), RowChoices rows bs →
        z.cost+penalty z.signature ≤
          start.cost+(bs.map Entry.cost).sum+
              penalty ((bs.map Entry.signature).foldl combine start.signature) := by
  obtain ⟨hm,hopt⟩ := (optimizer_exact combine penalty [start] rows).2 z hz
  obtain ⟨x,hx,as,ha,he⟩ := (raw_iff_choices combine [start] rows z).mp hm
  have hx' : x=start := by simpa using hx
  subst x
  refine ⟨as,ha,?_,?_,?_,?_⟩
  · rw [← he,chosen_witness_fold]
  · rw [← he,chosen_cost_fold]
  · rw [← he,chosen_signature_fold]
  · intro bs hb
    have hm' : bs.foldl (advance combine) start ∈ raw combine [start] rows :=
      (raw_iff_choices combine [start] rows _).mpr ⟨start,List.mem_cons_self,bs,hb,rfl⟩
    have h := hopt _ hm'
    simpa only [chosen_cost_fold,chosen_signature_fold] using h

#print axioms choices_length
#print axioms raw_iff_choices
#print axioms chosen_witness_fold
#print axioms chosen_cost_fold
#print axioms chosen_signature_fold
#print axioms optimizer_choice_witness
end ExactMinPlus
