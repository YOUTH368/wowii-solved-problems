/- SPDX-License-Identifier: MIT -/
import ExecutableMerge

namespace ProjectionMerge

/-- Actual executable common-cover merge over all supplied local words. -/
def zipperFamily {α : Type} (c : α→Bool) (cover : List α) : List (Row α) → List α
  | [] => cover
  | r::rows => zipperMerge r.1 (unionMask c rows) r.2 (zipperFamily c cover rows)

theorem zipperFamily_exact {α : Type} (c : α → Bool) (cover : List α)
    (rows : List (Row α)) (hc : cover.Nodup)
    (hcc : ∀ a ∈ cover, c a = true)
    (hrows : ∀ r ∈ rows, r.2.Nodup ∧ r.2.filter c = cover ∧
      (∀ a ∈ r.2, r.1 a = true) ∧ (∀ a, c a = true → r.1 a = true))
    (hpair : rows.Pairwise (fun r s => ∀ a, r.1 a = true → s.1 a = true → c a = true)) :
    let zs := zipperFamily c cover rows
    zs.Nodup ∧ zs.filter c = cover ∧
      (∀ r ∈ rows, zs.filter r.1 = r.2) ∧
      (∀ a, a ∈ zs ↔ a ∈ cover ∨ ∃ r ∈ rows, a ∈ r.2) := by
  induction rows with
  | nil =>
    exact ⟨hc,List.filter_eq_self.mpr hcc,by simp,by simp [zipperFamily]⟩
  | cons r rows ih =>
    have hr := hrows r List.mem_cons_self
    have htail := fun s hs => hrows s (List.mem_cons_of_mem _ hs)
    have hpair' := List.pairwise_cons.mp hpair
    let ys := zipperFamily c cover rows
    obtain ⟨hynd,hyc,hyrows,hym⟩ := ih htail hpair'.2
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
    let zs := zipperMerge r.1 q r.2 ys
    obtain ⟨hzn,hzp,hzq,hzm⟩ := zipperMerge_nodup r.1 q r.2 ys hr.2.2.1 hyq
      (hxproj.trans hyproj.symm) hr.1 hynd
    change zs.Nodup ∧ zs.filter c = cover ∧
      (∀ s ∈ r::rows, zs.filter s.1 = s.2) ∧
      (∀ a, a ∈ zs ↔ a ∈ cover ∨ ∃ s ∈ r::rows, a ∈ s.2)
    refine ⟨hzn,?_,?_,?_⟩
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

#print axioms zipperFamily_exact
end ProjectionMerge
