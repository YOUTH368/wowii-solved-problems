/- SPDX-License-Identifier: MIT -/
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Set.Card
namespace TutteBarrier
open SimpleGraph
noncomputable section

theorem odd_iso {V U : Type*} [Finite V] [Finite U]
    {G : SimpleGraph V} {H : SimpleGraph U} (e : G ≃g H) :
    G.oddComponents.ncard = H.oddComponents.ncard := by
  have hcard (c : G.ConnectedComponent) :
      c.supp.ncard = (e.connectedComponentEquiv c).supp.ncard := by
    simp only [← Nat.card_coe_set_eq]
    exact Nat.card_congr (c.isoEquivSupp e)
  let f : G.oddComponents ≃ H.oddComponents :=
    e.connectedComponentEquiv.subtypeEquiv (fun c => by
      change Odd c.supp.ncard ↔ Odd (e.connectedComponentEquiv c).supp.ncard
      rw [hcard])
  simp only [← Nat.card_coe_set_eq]
  exact Nat.card_congr f

/-- A deletion in an induced graph can be identified with the host graph
induced on the surviving vertices. -/
def remaining {V : Type*} (X : Set V) (u : Set X) : Set V :=
  Subtype.val '' uᶜ

def remainingIso {V : Type*} (G : SimpleGraph V) (X : Set V) (u : Set X) :
    ((⊤ : (G.induce X).Subgraph).deleteVerts u).coe ≃g
      G.induce (remaining X u) where
  toFun a := ⟨a.val.val, ⟨a.val,a.prop.2,rfl⟩⟩
  invFun a :=
    ⟨⟨a.val, by obtain ⟨b,hb,he⟩ := a.prop; exact he ▸ b.prop⟩,
      by obtain ⟨b,hb,he⟩ := a.prop
         have h : b = ⟨a.val,by exact he ▸ b.prop⟩ := Subtype.ext he
         exact ⟨by trivial, h ▸ hb⟩⟩
  left_inv a := by ext; rfl
  right_inv a := by ext; rfl
  map_rel_iff' := by simp; aesop

theorem remaining_card {V : Type*} [Finite V] (X : Set V) (u : Set X) :
    (remaining X u).ncard + u.ncard = X.ncard := by
  rw [remaining, Set.ncard_image_of_injective _ Subtype.val_injective,
    add_comm, Set.ncard_add_ncard_compl]
  simp

theorem remaining_subset {V : Type*} (X : Set V) (u : Set X) : remaining X u ⊆ X := by
  rintro a ⟨b,_,rfl⟩
  exact b.prop

theorem remaining_surj {V : Type*} {X W : Set V} (h : W⊆X) :
    ∃ u : Set X, remaining X u = W := by
  refine ⟨{a | a.val ∉ W},?_⟩
  ext a
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact Classical.not_not.mp hb
  · intro ha
    exact ⟨⟨a,h ha⟩,Classical.not_not.mpr ha,rfl⟩

def barrier {V : Type*} (G : SimpleGraph V) (W : Set V) : ℕ :=
  W.ncard + (G.induce W).oddComponents.ncard

theorem tutte_induced {V : Type*} [Finite V] (G : SimpleGraph V) (X : Set V) :
    (∃ M : (G.induce X).Subgraph, M.IsPerfectMatching) ↔
      ∀ W⊆X, barrier G W ≤ X.ncard := by
  rw [SimpleGraph.tutte]
  simp only [IsTutteViolator,not_lt]
  constructor
  · intro h W hW
    obtain ⟨u,hu⟩ := remaining_surj hW
    have hc := remaining_card X u
    have ho := odd_iso (remainingIso G X u)
    have h' := h u
    rw [ho,hu] at h'
    rw [hu] at hc
    unfold barrier
    omega
  · intro h u
    have hc := remaining_card X u
    have ho := odd_iso (remainingIso G X u)
    have h' := h _ (remaining_subset X u)
    rw [ho]
    unfold barrier at h'
    omega

#print axioms odd_iso
#print axioms remaining_card
#print axioms remaining_surj
#print axioms tutte_induced
end
end TutteBarrier
