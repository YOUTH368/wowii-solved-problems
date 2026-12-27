/- SPDX-License-Identifier: MIT -/
import CompositeFullRowList
import CompositeTwistBaseCover

namespace CompositeBaseToFull
open CompositeFullRowExpansion CompositeFullRowList CompositeFixedIntervals
open CompositeTwistBase CompositeTwistBaseCover CompositeCyclicList EPGOrbit

def baseColor {m : ℕ} (b : Bool) (t : ZMod m) (e : Sym2 (ZMod m)) : Prop :=
  if b then BaseSecond t e else BaseFirst t e

theorem J_false_iff {m : ℕ} [NeZero m] (hm : 3 ≤ m) (j : ZMod m) :
    J false m j.val ↔ j=0 ∨ j=1 := by
  unfold J
  simp only [Bool.false_eq_true,if_false]
  have hv := j.val_lt
  have h1 : (1:ZMod m).val=1 := ZMod.val_one'' (by omega)
  constructor
  · intro h
    have he : j.val=0 ∨ j.val=1 := by omega
    rcases he with he|he
    · exact Or.inl ((ZMod.val_eq_zero _).mp he)
    · right; apply ZMod.val_injective; rw [he,h1]
  · rintro (rfl|rfl)
    · simp; omega
    · rw [h1]; omega

theorem J_true_iff {m : ℕ} [NeZero m] (hm : 3 ≤ m) (j : ZMod m) :
    J true m j.val ↔ j≠0 ∧ j≠1 := by
  have h := J_false_iff hm j
  have hv := j.val_lt
  unfold J at *
  simp only [Bool.false_eq_true,if_false,if_true] at *
  constructor
  · intro h2
    have hn : ¬(j=0∨j=1) := by
      intro he
      have h3 := h.mpr he
      omega
    exact ⟨fun he => hn (Or.inl he),fun he => hn (Or.inr he)⟩
  · intro h2
    have hn : ¬(j.val < m ∧ j.val ≤ 1) := by
      intro he
      rcases h.mp he with he|he
      · exact h2.1 he
      · exact h2.2 he
    omega

theorem baseColor_class {m : ℕ} [NeZero m] (hm : 3 ≤ m) (b : Bool)
    (t x y : ZMod m) (he : baseColor b t s(x,y)) : BaseClass b m t x y := by
  cases b
  · change BaseFirst t s(x,y) at he
    rcases he with ⟨j,h0,ht,he⟩|⟨j,hj,he⟩
    · left
      rw [orbitEdge,Sym2.eq_iff] at he
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl ⟨rfl,h0,ht⟩
      · exact Or.inr ⟨rfl,h0,ht⟩
    · right
      rw [orbitEdge,Sym2.eq_iff] at he
      exact ⟨j,(J_false_iff hm j).mpr hj,he.imp id And.symm⟩
  · change BaseSecond t s(x,y) at he
    rcases he with ⟨j,hj,he⟩|⟨j,h0,h1,he⟩
    · left
      rw [orbitEdge,Sym2.eq_iff] at he
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl ⟨rfl,hj⟩
      · exact Or.inr ⟨rfl,hj⟩
    · right
      rw [orbitEdge,Sym2.eq_iff] at he
      exact ⟨j,(J_true_iff hm j).mpr ⟨h0,h1⟩,he.imp id And.symm⟩

/-- The base cycles and exact origin coverage yield two full bounded
coordinate lists with no omitted or repeated vertices. -/
theorem base_to_full_lists (m R : ℕ) [NeZero m] (hm : 3 ≤ m)
    (hR : R%2=0) (hR0 : 0<R) (t : ZMod m)
    (ht1 : t≠1) (htn1 : t≠-1) (ht : t≠-t)
    (C D : ZMod m→ZMod m) (hc : Function.Bijective C) (hd : Function.Bijective D)
    (hC : ∀ z, BaseFirst t s(C z,C (z+1)))
    (hD : ∀ z, BaseSecond t s(D z,D (z+1)))
    (hOriginC : ∀ j : ZMod m, j=0∨j=1 → ∃ z,s(C z,C (z+1))=orbitEdge t j)
    (hOriginD : ∀ j : ZMod m, j≠0→j≠1→∃ z,s(D z,D (z+1))=orbitEdge t j) :
    ∀ b : Bool, ∃ W : List (V m), ∃ a : V m,
      W.Nodup ∧ (∀ x,x∈W ↔ Good m R x) ∧
      W.head?=some a ∧ (W++[a]).IsChain (fullClass b m R t) := by
  intro b
  let F := if b then D else C
  have hF : Function.Bijective F := by cases b; exact hc; exact hd
  have hbase : ∀ z, BaseClass b m t (F z) (F (z+1)) := by
    intro z
    apply baseColor_class hm
    cases b <;> simp [F,baseColor,hC,hD]
  have hOrigin (j : ZMod m) (hj : J b m j.val) : ∃ z,s(F z,F (z+1))=orbitEdge t j := by
    cases b
    · exact hOriginC j ((J_false_iff hm _).mp hj)
    · obtain ⟨h0,h1⟩ := (J_true_iff hm _).mp hj
      exact hOriginD j h0 h1
  obtain ⟨L,σ,a,hN,hS,hhead,hChain,hClasses,hσ,hNoTwo⟩ :=
    enumeration_to_list m hm F hF (BaseClass b m t) hbase
  have hCover : ∀ j : ZMod m, J b m j.val → ∃ x, goes t σ x j := by
    intro j hj
    obtain ⟨z,hz⟩ := hOrigin j hj
    refine ⟨F z,?_⟩
    rw [goes,hσ]
    rw [orbitEdge,Sym2.eq_iff] at hz
    exact hz.imp id And.symm
  obtain ⟨W,hW,hGood,hhead,hchain⟩ :=
    full_row_list b m R t σ hm hR hR0 ht1 htn1 ht hNoTwo hCover hClasses L a hN hS hhead hChain
  exact ⟨W,.inl a,hW,hGood,hhead,hchain⟩

#print axioms J_false_iff
#print axioms J_true_iff
#print axioms baseColor_class
#print axioms base_to_full_lists
end CompositeBaseToFull
