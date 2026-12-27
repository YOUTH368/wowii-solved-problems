/- SPDX-License-Identifier: MIT -/
import ProjectionMerge
namespace ProjectionMerge

abbrev Row (α : Type) := (α → Bool) × List α

def unionMask {α : Type} (c : α → Bool) (rows : List (Row α)) (a : α) : Bool :=
  c a || rows.any (fun r => r.1 a)

theorem unionMask_true {α : Type} (c : α → Bool) (rows : List (Row α)) (a : α) :
    unionMask c rows a = true ↔ c a = true ∨ ∃ r ∈ rows, r.1 a = true := by
  simp [unionMask, List.any_eq_true]

theorem filter_nested {α : Type} (p q : α → Bool) (xs : List α)
    (h : ∀ a, p a = true → q a = true) :
    (xs.filter q).filter p = xs.filter p := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro a _
  cases hp : p a
  · simp
  · simp [h a hp]

/-- Compatible local orders with a common cover subsequence and no
overlap outside the cover admit a single physical global order.
Every requested projection is exact, and the global order has no repeats
and includes exactly the union of the prescribed vertex sets. -/
theorem family_merge {α : Type} (c : α → Bool) (cover : List α)
    (rows : List (Row α)) (hc : cover.Nodup)
    (hcc : ∀ a ∈ cover, c a = true)
    (hrows : ∀ r ∈ rows, r.2.Nodup ∧ r.2.filter c = cover ∧
      (∀ a ∈ r.2, r.1 a = true) ∧ (∀ a, c a = true → r.1 a = true))
    (hpair : rows.Pairwise (fun r s => ∀ a, r.1 a = true → s.1 a = true → c a = true)) :
    ∃ zs : List α, zs.Nodup ∧ zs.filter c = cover ∧
      (∀ r ∈ rows, zs.filter r.1 = r.2) ∧
      (∀ a, a ∈ zs ↔ a ∈ cover ∨ ∃ r ∈ rows, a ∈ r.2) := by
  induction rows with
  | nil =>
    refine ⟨cover,hc,List.filter_eq_self.mpr hcc,by simp,?_⟩
    intro a
    simp
  | cons r rows ih =>
    have hr := hrows r List.mem_cons_self
    have htail := fun s hs => hrows s (List.mem_cons_of_mem _ hs)
    have hpair' := List.pairwise_cons.mp hpair
    obtain ⟨ys,hynd,hyc,hyrows,hym⟩ := ih htail hpair'.2
    let q := unionMask c rows
    have hyq : ∀ a ∈ ys, q a = true := by
      intro a ha
      apply (unionMask_true c rows a).mpr
      rcases (hym a).mp ha with ha | ⟨s,hs,ha⟩
      · exact Or.inl (hcc a ha)
      · exact Or.inr ⟨s,hs,(htail s hs).2.2.1 a ha⟩
    have hcq : ∀ a, c a = true → q a = true := fun a ha =>
      (unionMask_true c rows a).mpr (Or.inl ha)
    have hpq : ∀ a, r.1 a = true → q a = true → c a = true := by
      intro a hp hq
      rcases (unionMask_true c rows a).mp hq with h | ⟨s,hs,h⟩
      · exact h
      · exact hpair'.1 s hs a hp h
    have hxproj : r.2.filter q = cover := by
      rw [← hr.2.1]
      apply List.filter_congr
      intro a ha
      cases h : q a
      · cases hc' : c a
        · rfl
        · have := hcq a hc'
          simp [h] at this
      · exact (hpq a (hr.2.2.1 a ha) h).symm
    have hyproj : ys.filter r.1 = cover := by
      rw [← hyc]
      apply List.filter_congr
      intro a ha
      cases h : r.1 a
      · cases hc' : c a
        · rfl
        · have := hr.2.2.2 a hc'
          simp [h] at this
      · exact (hpq a h (hyq a ha)).symm
    obtain ⟨zs,hzn,hzp,hzq,hzm⟩ := merge_nodup r.1 q r.2 ys hr.2.2.1 hyq
      (hxproj.trans hyproj.symm) hr.1 hynd
    refine ⟨zs,hzn,?_,?_,?_⟩
    · rw [← filter_nested c r.1 zs hr.2.2.2,hzp,hr.2.1]
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hzp
      · have hsq : ∀ a, s.1 a = true → q a = true := fun a ha =>
          (unionMask_true c rows a).mpr (Or.inr ⟨s,hs,ha⟩)
        rw [← filter_nested s.1 q zs hsq,hzq,hyrows s hs]
    · intro a
      rw [hzm,hym]
      constructor
      · intro ha
        rcases ha with ha | ha | ⟨s,hs,ha⟩
        · exact Or.inr ⟨r,List.mem_cons_self,ha⟩
        · exact Or.inl ha
        · exact Or.inr ⟨s,List.mem_cons_of_mem _ hs,ha⟩
      · intro ha
        rcases ha with ha | ⟨s,hs,ha⟩
        · exact Or.inr (Or.inl ha)
        · rcases List.mem_cons.mp hs with rfl | hs
          · exact Or.inl ha
          · exact Or.inr (Or.inr ⟨s,hs,ha⟩)

#print axioms unionMask_true
#print axioms filter_nested
#print axioms family_merge
end ProjectionMerge
