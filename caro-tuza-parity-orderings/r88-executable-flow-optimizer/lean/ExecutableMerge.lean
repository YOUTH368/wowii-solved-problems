/- SPDX-License-Identifier: MIT -/
import FamilyMerge

namespace ProjectionMerge

/-- Deterministic two-projection merge. If the common subsequences agree,
every retained common symbol is consumed once in both inputs. Fuel is a
structural termination device; the wrapper uses exactly the combined lengths. -/
def zipperAux {α : Type} (p q : α → Bool) : Nat → List α → List α → List α
  | 0, _, _ => []
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, x::xs, y::ys =>
    if q x then
      if p y then x :: zipperAux p q n xs ys
      else y :: zipperAux p q n (x::xs) ys
    else x :: zipperAux p q n xs (y::ys)

def zipperMerge {α : Type} (p q : α → Bool) (xs ys : List α) : List α :=
  zipperAux p q (xs.length+ys.length) xs ys

theorem zipperAux_exact {α : Type} (p q : α → Bool)
    (n : Nat) (xs ys : List α) (hn : xs.length+ys.length≤n)
    (hx : ∀ a∈xs, p a=true) (hy : ∀ a∈ys, q a=true)
    (hc : xs.filter q=ys.filter p) :
    let zs := zipperAux p q n xs ys
    zs.filter p=xs ∧ zs.filter q=ys ∧
      ∀ a∈zs, p a=true ∨ q a=true := by
  induction n generalizing xs ys with
  | zero =>
    have hx' : xs=[] := List.eq_nil_of_length_eq_zero (by omega)
    have hy' : ys=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs; subst ys
    simp [zipperAux]
  | succ n ih =>
    cases xs with
    | nil =>
      refine ⟨hc.symm,List.filter_eq_self.mpr hy,?_⟩
      intro a ha
      exact Or.inr (hy a ha)
    | cons x xs =>
      cases ys with
      | nil =>
        refine ⟨List.filter_eq_self.mpr hx,hc,?_⟩
        intro a ha
        exact Or.inl (hx a ha)
      | cons y ys =>
        have hpx := hx x List.mem_cons_self
        have hqy := hy y List.mem_cons_self
        have hxs := fun a ha => hx a (List.mem_cons_of_mem _ ha)
        have hys := fun a ha => hy a (List.mem_cons_of_mem _ ha)
        cases hqx : q x with
        | false =>
          have hlen : xs.length+(y::ys).length≤n := by
            simp only [List.length_cons] at hn ⊢
            omega
          have hcomp : xs.filter q=(y::ys).filter p := by simpa [hqx] using hc
          obtain ⟨h1,h2,h3⟩ := ih xs (y::ys) hlen hxs hy hcomp
          simp only [zipperAux,hqx,Bool.false_eq_true,if_false]
          refine ⟨by simp [hpx,h1],by simp [hqx,h2],?_⟩
          intro a ha
          rcases List.mem_cons.mp ha with rfl|ha
          · exact Or.inl hpx
          · exact h3 a ha
        | true =>
          cases hpy : p y with
          | false =>
            have hlen : (x::xs).length+ys.length≤n := by
              simp only [List.length_cons] at hn ⊢
              omega
            have hcomp : (x::xs).filter q=ys.filter p := by simpa [hpy] using hc
            obtain ⟨h1,h2,h3⟩ := ih (x::xs) ys hlen hx hys hcomp
            simp only [zipperAux,hqx,if_true,hpy,Bool.false_eq_true,if_false]
            refine ⟨by simp [hpy,h1],by simp [hqy,h2],?_⟩
            intro a ha
            rcases List.mem_cons.mp ha with rfl|ha
            · exact Or.inr hqy
            · exact h3 a ha
          | true =>
            have hboth : x=y ∧ xs.filter q=ys.filter p := by simpa [hqx,hpy] using hc
            have hlen : xs.length+ys.length≤n := by
              simp only [List.length_cons] at hn
              omega
            obtain ⟨h1,h2,h3⟩ := ih xs ys hlen hxs hys hboth.2
            simp only [zipperAux,hqx,hpy,if_true]
            refine ⟨by simp [hpx,h1],by simp [hboth.1,hqy,h2],?_⟩
            intro a ha
            rcases List.mem_cons.mp ha with rfl|ha
            · exact Or.inl hpx
            · exact h3 a ha

theorem zipperMerge_exact {α : Type} (p q : α → Bool) (xs ys : List α)
    (hx : ∀ a∈xs, p a=true) (hy : ∀ a∈ys, q a=true)
    (hc : xs.filter q=ys.filter p) :
    let zs := zipperMerge p q xs ys
    zs.filter p=xs ∧ zs.filter q=ys ∧
      ∀ a∈zs, p a=true ∨ q a=true :=
  zipperAux_exact p q _ xs ys (Nat.le_refl _) hx hy hc

theorem zipperMerge_nodup {α : Type} (p q : α → Bool) (xs ys : List α)
    (hx : ∀ a∈xs, p a=true) (hy : ∀ a∈ys, q a=true)
    (hc : xs.filter q=ys.filter p) (hnx : xs.Nodup) (hny : ys.Nodup) :
    let zs := zipperMerge p q xs ys
    zs.Nodup ∧ zs.filter p=xs ∧ zs.filter q=ys ∧
      ∀ a, a∈zs ↔ a∈xs ∨ a∈ys := by
  dsimp
  obtain ⟨hp,hq,hs⟩ := zipperMerge_exact p q xs ys hx hy hc
  have hzp : ((zipperMerge p q xs ys).filter p).Nodup := by rw [hp]; exact hnx
  have hzq : ((zipperMerge p q xs ys).filter q).Nodup := by rw [hq]; exact hny
  refine ⟨nodup_from_projections p q _ hs hzp hzq,hp,hq,?_⟩
  intro a
  constructor
  · intro ha
    rcases hs a ha with h|h
    · exact Or.inl (hp ▸ List.mem_filter.mpr ⟨ha,h⟩)
    · exact Or.inr (hq ▸ List.mem_filter.mpr ⟨ha,h⟩)
  · intro ha
    rcases ha with h|h
    · exact (List.mem_filter.mp (hp.symm ▸ h)).1
    · exact (List.mem_filter.mp (hq.symm ▸ h)).1

#print axioms zipperAux_exact
#print axioms zipperMerge_exact
#print axioms zipperMerge_nodup
end ProjectionMerge
