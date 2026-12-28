/- SPDX-License-Identifier: MIT -/
import BlowupComponents
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Sum
namespace BlowupBounds
open SimpleGraph BlowupComponents
noncomputable section

def nonisoComp {A : Type*} (H : SimpleGraph A) : Set H.ConnectedComponent :=
  {c | ∃ a∈c.supp, ¬Isolated H a}

def isoVerts {A V : Type*} (H : SimpleGraph A) (f : V→A) : Set V :=
  {v | Isolated H (f v)}

theorem odd_lower {A V : Type*} [Finite A] [Finite V] (H : SimpleGraph A) (f : V→A) :
    (isoVerts H f).ncard ≤ (H.comap f).oddComponents.ncard := by
  let g : isoVerts H f → (H.comap f).oddComponents := fun x =>
    ⟨(H.comap f).connectedComponentMk x.val, by
      change Odd ((H.comap f).connectedComponentMk x.val).supp.ncard
      rw [iso_lift_supp H x.prop,Set.ncard_singleton]
      decide⟩
  apply Nat.card_le_card_of_injective g
  intro x y he
  have h : (H.comap f).connectedComponentMk x.val = (H.comap f).connectedComponentMk y.val :=
    congrArg Subtype.val he
  apply Subtype.ext
  exact isolated_reachable (fun a => x.prop (f a)) (ConnectedComponent.eq.mp h)

theorem comp_upper {A V : Type*} [Finite A] [Finite V] (H : SimpleGraph A)
    {f : V→A} (hf : Function.Surjective f) :
    Nat.card (H.comap f).ConnectedComponent ≤
      (isoVerts H f).ncard + (nonisoComp H).ncard := by
  classical
  let G := H.comap f
  let v : G.ConnectedComponent → V := fun c => (c.nonempty_supp).choose
  have hv (c : G.ConnectedComponent) : G.connectedComponentMk (v c)=c :=
    (c.nonempty_supp).choose_spec
  let g : G.ConnectedComponent → (isoVerts H f) ⊕ (nonisoComp H) := fun c =>
    if h : Isolated H (f (v c)) then Sum.inl ⟨v c,h⟩
    else Sum.inr ⟨H.connectedComponentMk (f (v c)),
      ⟨f (v c),rfl,h⟩⟩
  have hinj : Function.Injective g := by
    intro c d he
    by_cases hc : Isolated H (f (v c)) <;>
      by_cases hd : Isolated H (f (v d))
    · simp only [g,dif_pos hc,dif_pos hd,Sum.inl.injEq] at he
      have he' : v c = v d := congrArg Subtype.val he
      rw [← hv c,← hv d,he']
    · simp [g,hc,hd] at he
    · simp [g,hc,hd] at he
    · simp only [g,dif_neg hc,dif_neg hd,Sum.inr.injEq] at he
      have hr := reach_noniso H hf hc (ConnectedComponent.eq.mp (congrArg Subtype.val he))
      exact (hv c).symm.trans ((ConnectedComponent.eq.mpr hr).trans (hv d))
  let : Fintype (isoVerts H f) := Fintype.ofFinite _
  let : Fintype (nonisoComp H) := Fintype.ofFinite _
  have h := Nat.card_le_card_of_injective g hinj
  rw [Nat.card_sum, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h
  exact h

theorem odd_upper {A V : Type*} [Finite A] [Finite V] (H : SimpleGraph A)
    {f : V→A} (hf : Function.Surjective f) :
    (H.comap f).oddComponents.ncard ≤
      (isoVerts H f).ncard + (nonisoComp H).ncard := by
  have h : (H.comap f).oddComponents.ncard ≤ Nat.card (H.comap f).ConnectedComponent := by
    rw [← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  exact h.trans (comp_upper H hf)

theorem noniso_bound {A : Type*} [Finite A] (H : SimpleGraph A) :
    (nonisoComp H).ncard ≤ Nat.card A := by
  classical
  let f : nonisoComp H → A := fun c => c.prop.choose
  have hf (c : nonisoComp H) : H.connectedComponentMk (f c)=c.val :=
    c.prop.choose_spec.1
  apply Nat.card_le_card_of_injective f
  intro a b h
  apply Subtype.ext
  rw [← hf a,← hf b,h]

#print axioms odd_lower
#print axioms comp_upper
#print axioms odd_upper
#print axioms noniso_bound
end
end BlowupBounds
