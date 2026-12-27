import BoundarySummary

/-! Graph-order witness glue: duplicate-free merge and preservation of prefix/suffix
neighbor counts after selecting a child's vertices. -/
namespace ParityTreeDP

theorem nodup_of_cover_filters {α : Type} [BEq α] [LawfulBEq α]
    (l : List α) (p q : α → Bool)
    (hc : ∀ a ∈ l, p a = true ∨ q a = true)
    (hp : (l.filter p).Nodup) (hq : (l.filter q).Nodup) : l.Nodup := by
  rw [List.nodup_iff_count_le_one] at hp hq ⊢
  intro a
  by_cases hm : a ∈ l
  · rcases hc a hm with h | h
    · rw [← List.count_filter (l := l) h]; exact hp a
    · rw [← List.count_filter (l := l) h]; exact hq a
  · simp [List.count_eq_zero_of_not_mem hm]

theorem filter_take_before {α : Type} [BEq α] [LawfulBEq α]
    (l : List α) (p : α → Bool) (v : α) (hv : p v = true) :
    (l.filter p).takeWhile (fun x => x != v) =
      (l.takeWhile (fun x => x != v)).filter p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = v
    · subst x
      simp [hv]
    · cases h : p x <;> simp [h, hx, ih]

theorem filter_drop_after {α : Type} [BEq α] [LawfulBEq α]
    (l : List α) (p : α → Bool) (v : α) (hv : p v = true) :
    ((l.filter p).dropWhile (fun x => x != v)).drop 1 =
      ((l.dropWhile (fun x => x != v)).drop 1).filter p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = v
    · subst x
      simp [hv]
    · cases h : p x <;> simp [h, hx, ih]

theorem filter_countP_of_subset {α : Type} (l : List α) (p e : α → Bool)
    (h : ∀ x, e x = true → p x = true) : (l.filter p).countP e = l.countP e := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases he : e x = true
    · simp [he, h x he, ih]
    · cases hp : p x <;> simp [hp, he, ih]

theorem preserve_incoming {α : Type} [BEq α] [LawfulBEq α]
    (l : List α) (p e : α → Bool) (v : α) (hv : p v = true)
    (h : ∀ x, e x = true → p x = true) :
    ((l.filter p).takeWhile (fun x => x != v)).countP e =
      (l.takeWhile (fun x => x != v)).countP e := by
  rw [filter_take_before l p v hv, filter_countP_of_subset _ p e h]

theorem preserve_outgoing {α : Type} [BEq α] [LawfulBEq α]
    (l : List α) (p e : α → Bool) (v : α) (hv : p v = true)
    (h : ∀ x, e x = true → p x = true) :
    (((l.filter p).dropWhile (fun x => x != v)).drop 1).countP e =
      ((l.dropWhile (fun x => x != v)).drop 1).countP e := by
  rw [filter_drop_after l p v hv, filter_countP_of_subset _ p e h]

#print axioms nodup_of_cover_filters
#print axioms filter_take_before
#print axioms filter_drop_after
#print axioms filter_countP_of_subset
#print axioms preserve_incoming
#print axioms preserve_outgoing
end ParityTreeDP
