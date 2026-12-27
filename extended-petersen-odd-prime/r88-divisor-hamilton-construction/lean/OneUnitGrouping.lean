/- SPDX-License-Identifier: MIT -/
import CompositeFourPrimeGrouping
import Mathlib.Data.Nat.Totient

namespace OneUnitGrouping
open Finset

/-- One endpoint of every pair is coprime to the modulus, as is the
optional reserve. This is stronger than pairwise combined gcd = 1. -/
def Grouping (n : ℕ) (X : Finset ℕ) (eps : ℕ) : Prop :=
  ∃ R A B : Finset ℕ, R⊆X ∧ R.card=eps ∧
    (∀ a∈R, n.Coprime a) ∧ A∪B=X\R ∧ Disjoint A B ∧
    ∃ _e : A≃B, ∀ b∈B, n.Coprime b

theorem unit_grouping_of_count (n : ℕ) (X : Finset ℕ) (k : ℕ)
    (hk : X.card=k) (h : (X.filter (fun a => ¬ n.Coprime a)).card ≤ k/2) :
    Grouping n X (k%2) := by
  classical
  let U := X.filter (fun a => n.Coprime a)
  let N := X.filter (fun a => ¬ n.Coprime a)
  have hc : U.card + N.card = k := by
    rw [← hk]
    exact card_filter_add_card_filter_not _
  have hN : N.card ≤ k/2 := h
  have hU : k%2 + k/2 ≤ U.card := by omega
  obtain ⟨R,hRU,hRc⟩ := exists_subset_card_eq (show k%2 ≤ U.card by omega)
  have hRX : R⊆X := hRU.trans (filter_subset _ _)
  let V := U\R
  have hV : V.card = U.card-k%2 := by rw [show V=U\R from rfl,card_sdiff_of_subset hRU,hRc]
  obtain ⟨B,hBV,hBc⟩ := exists_subset_card_eq (show k/2 ≤ V.card by omega)
  have hBX : B⊆X\R := fun b hb => by
    obtain ⟨hbU,hbR⟩ := mem_sdiff.mp (hBV hb)
    exact mem_sdiff.mpr ⟨(mem_filter.mp hbU).1,hbR⟩
  let A := (X\R)\B
  have hAB : A∪B=X\R := sdiff_union_of_subset hBX
  have hd : Disjoint A B := disjoint_left.mpr fun a ha hb => (mem_sdiff.mp ha).2 hb
  have hAc : A.card=k/2 := by
    rw [show A=(X\R)\B from rfl,card_sdiff_of_subset hBX,card_sdiff_of_subset hRX,hk,hRc,hBc]
    omega
  let e : A≃B := Finset.equivOfCardEq (hAc.trans hBc.symm)
  refine ⟨R,A,B,hRX,hRc,?_,hAB,hd,e,?_⟩
  · intro a ha
    exact (mem_filter.mp (hRU ha)).2
  · intro b hb
    exact (mem_filter.mp (mem_sdiff.mp (hBV hb)).1).2

theorem count_of_unit_grouping (n : ℕ) (X : Finset ℕ) (k : ℕ)
    (hk : X.card=k) (h : Grouping n X (k%2)) :
    (X.filter (fun a => ¬ n.Coprime a)).card ≤ k/2 := by
  obtain ⟨R,A,B,hRX,hRc,hR,hAB,hd,e,hB⟩ := h
  have hABc : A.card+B.card = k-k%2 := by
    rw [← card_union_of_disjoint hd,hAB,card_sdiff_of_subset hRX,hk,hRc]
  have hce : A.card=B.card := by simpa only [Fintype.card_coe] using Fintype.card_congr e
  have hAc : A.card=k/2 := by omega
  have hsub : X.filter (fun a => ¬ n.Coprime a) ⊆ A := by
    intro a ha
    obtain ⟨haX,hna⟩ := mem_filter.mp ha
    have hnR : a∉R := fun h => hna (hR a h)
    have hh : a∈A∪B := hAB.symm ▸ mem_sdiff.mpr ⟨haX,hnR⟩
    rcases mem_union.mp hh with ha|hb
    · exact ha
    · exact (hna (hB a hb)).elim
  exact (card_le_card hsub).trans (by omega)

theorem unit_grouping_iff_count (n : ℕ) (X : Finset ℕ) (k : ℕ)
    (hk : X.card=k) :
    Grouping n X (k%2) ↔ (X.filter (fun a => ¬ n.Coprime a)).card ≤ k/2 :=
  ⟨count_of_unit_grouping n X k hk,unit_grouping_of_count n X k hk⟩

theorem universal_grouping_sufficient (k : ℕ)
    (h : ((Icc 1 (2*k)).filter (fun a => ¬ (4*k+1).Coprime a)).card ≤ k/2)
    (X : Finset ℕ) (hk : X.card=k) (hX : X⊆Icc 1 (2*k)) :
    Grouping (4*k+1) X (k%2) := by
  apply unit_grouping_of_count _ _ _ hk
  exact (card_le_card (filter_subset_filter _ hX)).trans h

#print axioms unit_grouping_of_count
#print axioms count_of_unit_grouping
#print axioms unit_grouping_iff_count
#print axioms universal_grouping_sufficient
end OneUnitGrouping
