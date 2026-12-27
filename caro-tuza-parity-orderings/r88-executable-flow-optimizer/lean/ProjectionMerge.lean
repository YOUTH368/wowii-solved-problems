/- SPDX-License-Identifier: MIT -/
import Lean

namespace ProjectionMerge
/-- Two words can be amalgamated exactly when their common projections agree.
The union word contains no symbols outside the two projections. -/
theorem merge_exists {α : Type} (p q : α → Bool) (xs ys : List α)
    (hx : ∀ a ∈ xs, p a = true) (hy : ∀ a ∈ ys, q a = true)
    (h : xs.filter q = ys.filter p) :
    ∃ zs : List α, zs.filter p = xs ∧ zs.filter q = ys ∧
      ∀ a ∈ zs, p a = true ∨ q a = true := by
  induction xs generalizing ys with
  | nil =>
    refine ⟨ys, h.symm, ?_, ?_⟩
    · apply List.filter_eq_self.mpr
      exact hy
    · intro a ha
      exact Or.inr (hy a ha)
  | cons x xs ih =>
    have hpx := hx x List.mem_cons_self
    have hxs : ∀ a ∈ xs, p a = true := fun a ha => hx a (List.mem_cons_of_mem _ ha)
    cases hqx : q x with
    | false =>
      have h' : xs.filter q = ys.filter p := by simpa [hqx] using h
      obtain ⟨zs,hzp,hzq,hz⟩ := ih ys hxs hy h'
      refine ⟨x::zs, by simp [hpx,hzp], by simp [hqx,hzq], ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inl hpx
      · exact hz a ha
    | true =>
      induction ys with
      | nil => simp [hqx] at h
      | cons y ys iy =>
        have hqy := hy y List.mem_cons_self
        have hys : ∀ a ∈ ys, q a = true := fun a ha => hy a (List.mem_cons_of_mem _ ha)
        cases hpy : p y with
        | false =>
          have h' : (x::xs).filter q = ys.filter p := by simpa [hpy] using h
          obtain ⟨zs,hzp,hzq,hz⟩ := iy hys h'
          refine ⟨y::zs, by simp [hpy,hzp], by simp [hqy,hzq], ?_⟩
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact Or.inr hqy
          · exact hz a ha
        | true =>
          have h' : x = y ∧ xs.filter q = ys.filter p := by simpa [hqx,hpy] using h
          obtain ⟨zs,hzp,hzq,hz⟩ := ih ys hxs hys h'.2
          refine ⟨x::zs, by simp [hpx,hzp], by simp [hqy,hzq,h'.1], ?_⟩
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact Or.inl hpx
          · exact hz a ha

theorem nodup_from_projections {α : Type} (p q : α → Bool) (zs : List α)
    (hs : ∀ a ∈ zs, p a = true ∨ q a = true)
    (hp : (zs.filter p).Nodup) (hq : (zs.filter q).Nodup) :
    zs.Nodup := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    have hz := hs z List.mem_cons_self
    have hs' : ∀ a ∈ zs, p a = true ∨ q a = true :=
      fun a ha => hs a (List.mem_cons_of_mem _ ha)
    have hpp : (zs.filter p).Nodup := by
      cases h : p z <;> simp_all
    have hqq : (zs.filter q).Nodup := by
      cases h : q z <;> simp_all
    apply List.nodup_cons.mpr
    refine ⟨?_,ih hs' hpp hqq⟩
    intro hm
    rcases hz with hz | hz
    · have hn : z ∉ zs.filter p := by simpa [hz] using (List.nodup_cons.mp (by simpa [hz] using hp : (z::zs.filter p).Nodup)).1
      exact hn (List.mem_filter.mpr ⟨hm,hz⟩)
    · have hn : z ∉ zs.filter q := by simpa [hz] using (List.nodup_cons.mp (by simpa [hz] using hq : (z::zs.filter q).Nodup)).1
      exact hn (List.mem_filter.mpr ⟨hm,hz⟩)

/-- The amalgamation of two compatible physical vertex orders is itself
a physical order (no repeated vertex) and contains exactly their union. -/
theorem merge_nodup {α : Type} (p q : α → Bool) (xs ys : List α)
    (hx : ∀ a ∈ xs, p a = true) (hy : ∀ a ∈ ys, q a = true)
    (h : xs.filter q = ys.filter p) (hnx : xs.Nodup) (hny : ys.Nodup) :
    ∃ zs : List α, zs.Nodup ∧ zs.filter p = xs ∧ zs.filter q = ys ∧
      ∀ a, a ∈ zs ↔ a ∈ xs ∨ a ∈ ys := by
  obtain ⟨zs,hp,hq,hs⟩ := merge_exists p q xs ys hx hy h
  refine ⟨zs, nodup_from_projections p q zs hs (hp ▸ hnx) (hq ▸ hny), hp,hq,?_⟩
  intro a
  constructor
  · intro ha
    rcases hs a ha with ha' | ha'
    · exact Or.inl (hp ▸ List.mem_filter.mpr ⟨ha,ha'⟩)
    · exact Or.inr (hq ▸ List.mem_filter.mpr ⟨ha,ha'⟩)
  · intro ha
    rcases ha with ha | ha
    · exact (List.mem_filter.mp (hp.symm ▸ ha)).1
    · exact (List.mem_filter.mp (hq.symm ▸ ha)).1

#print axioms merge_exists
#print axioms nodup_from_projections
#print axioms merge_nodup
end ProjectionMerge
