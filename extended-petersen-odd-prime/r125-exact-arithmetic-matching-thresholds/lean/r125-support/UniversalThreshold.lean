/- SPDX-License-Identifier: MIT -/
import TutteBarrier
namespace UniversalThreshold
open SimpleGraph TutteBarrier
noncomputable section

theorem barrier_even {V : Type*} [Finite V] (G : SimpleGraph V) (W : Set V) :
    Even (barrier G W) := by
  have hh := odd_ncard_oddComponents (G.induce W)
  rw [Nat.card_coe_set_eq] at hh
  unfold barrier
  rw [Nat.even_iff]
  rw [Nat.odd_iff,Nat.odd_iff] at hh
  omega

theorem barrier_unit {V : Type*} [Finite V] (G : SimpleGraph V)
    {W : Set V} {u : V} (hu : u∈W) (h : G.IsUniversal u)
    {K : ℕ} (hK : Even K) (hcard : W.ncard≤K) : barrier G W≤K := by
  have h' : (G.induce W).IsUniversal (⟨u,hu⟩ : W) := by
    intro v hv
    apply h
    intro he
    exact hv (Subtype.ext he)
  have hconn := (Connected.of_isUniversal h').preconnected
  let := hconn.subsingleton_connectedComponent
  have hh : (G.induce W).oddComponents.ncard ≤ 1 :=
    Set.ncard_le_one_iff_subsingleton.mpr (fun a _ b _ => Subsingleton.elim a b)
  have he := barrier_even G W
  unfold barrier at he ⊢
  obtain ⟨a,ha⟩ := he
  obtain ⟨b,hb⟩ := hK
  omega

theorem isolated_odd_pos {V : Type*} [Finite V] (G : SimpleGraph V)
    (x : V) (hx : ∀ y, ¬G.Adj x y) : 0<G.oddComponents.ncard := by
  have hsup : (G.connectedComponentMk x).supp = {x} := by
    ext y
    constructor
    · intro hy
      have hr : G.Reachable y x := ConnectedComponent.eq.mp hy
      by_contra! hn
      obtain ⟨z,hz⟩ := hr.symm.nonempty_neighborSet_left (Ne.symm hn)
      exact hx z hz
    · intro hy
      have he : y=x := hy
      subst y
      exact rfl
  apply (Set.ncard_pos).mpr
  refine ⟨G.connectedComponentMk x,?_⟩
  change Odd (G.connectedComponentMk x).supp.ncard
  rw [hsup,Set.ncard_singleton]
  decide

theorem full_nonunit_barrier {V : Type*} [Finite V] (G : SimpleGraph V)
    (B : Set V) {x : V} (hx : x∈B) (hisol : ∀ y∈B, ¬G.Adj x y) :
    B.ncard < barrier G B := by
  have hp := isolated_odd_pos (G.induce B) (⟨x,hx⟩ : B) (fun y => hisol y y.prop)
  unfold barrier
  omega

/-- Exact universal matching threshold from an attained nonunit barrier.
The hypothesis is on the actual induced graph barrier, not a numerical proxy. -/
theorem universal_even {V : Type*} [Finite V] (G : SimpleGraph V)
    (B : Set V) (D K : ℕ) (hunit : ∀ x∉B, G.IsUniversal x)
    {x : V} (hx : x∈B) (hisol : ∀ y∈B, ¬G.Adj x y)
    (hupper : ∀ W⊆B, barrier G W≤D) (hatt : ∃ W⊆B, barrier G W=D)
    (hK : Even K) (hK0 : 0<K) (hKN : K≤Nat.card V) :
    (∀ X : Set V, X.ncard=K → ∃ M : (G.induce X).Subgraph, M.IsPerfectMatching) ↔ D≤K := by
  have hDB : B.ncard < D := (full_nonunit_barrier G B hx hisol).trans_le (hupper B (by rfl))
  constructor
  · intro h
    by_cases hKB : K≤B.ncard
    · have hs : ({x}:Set V)⊆B := Set.singleton_subset_iff.mpr hx
      obtain ⟨X,h1,h2,h3⟩ := Set.exists_subsuperset_card_eq hs (by simpa only [Set.ncard_singleton] using (by omega : 1≤K)) hKB
      have hbar := full_nonunit_barrier G X (h1 (by simp)) (fun y hy => hisol y (h2 hy))
      have h' := (tutte_induced G X).mp (h X h3) X (by rfl)
      omega
    · obtain ⟨W,hW,hD⟩ := hatt
      have hwc : W.ncard≤K := (Set.ncard_le_ncard hW).trans (by omega)
      obtain ⟨X,h1,_,h3⟩ := Set.exists_subsuperset_card_eq (Set.subset_univ W) hwc (by simpa using hKN)
      have h' := (tutte_induced G X).mp (h X h3) W h1
      omega
  · intro h X hX
    apply (tutte_induced G X).mpr
    intro W hW
    by_cases hh : W⊆B
    · exact (hupper W hh).trans (hX ▸ h)
    · obtain ⟨u,hu,hub⟩ := Set.not_subset.mp hh
      rw [hX]
      exact barrier_unit G hu (hunit u hub) hK (hX ▸ Set.ncard_le_ncard hW)

#print axioms barrier_even
#print axioms barrier_unit
#print axioms isolated_odd_pos
#print axioms full_nonunit_barrier
#print axioms universal_even
end
end UniversalThreshold
