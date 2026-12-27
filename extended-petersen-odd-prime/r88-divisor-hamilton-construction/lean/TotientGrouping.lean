/- SPDX-License-Identifier: MIT -/
import OneUnitGrouping

namespace OneUnitGrouping
open Finset

/-- Exact reflected decomposition of all units modulo 4k+1 into the
positive folded half and its reflection. -/
theorem folded_unit_count (k : ℕ) (hk : 0<k) :
    2*((Icc 1 (2*k)).filter (fun a => (4*k+1).Coprime a)).card =
      (4*k+1).totient := by
  classical
  let n := 4*k+1
  let U := (Icc 1 (2*k)).filter (fun a => n.Coprime a)
  let V := U.image (fun a => n-a)
  have hc : V.card = U.card := by
    apply card_image_of_injOn
    intro a ha b hb he
    have ha' := (mem_Icc.mp (mem_filter.mp (show a∈U from ha)).1).2
    have hb' := (mem_Icc.mp (mem_filter.mp (show b∈U from hb)).1).2
    dsimp [n] at he
    omega
  have hd : Disjoint U V := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨b,hbm,rfl⟩ := mem_image.mp hb
    have ha' := (mem_Icc.mp (mem_filter.mp ha).1).2
    have hb' := (mem_Icc.mp (mem_filter.mp hbm).1).2
    dsimp [n] at ha'
    omega
  have hcover : U∪V = (range n).filter (fun a => n.Coprime a) := by
    ext a
    constructor
    · intro ha
      rcases mem_union.mp ha with ha|ha
      · obtain ⟨hi,hc⟩ := mem_filter.mp ha
        have hlt : a<n := by have := (mem_Icc.mp hi).2; dsimp [n]; omega
        exact mem_filter.mpr ⟨mem_range.mpr hlt,hc⟩
      · obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
        obtain ⟨hi,hc⟩ := mem_filter.mp hb
        obtain ⟨hlo,hhi⟩ := mem_Icc.mp hi
        have hbn : b≤n := by dsimp [n]; omega
        have hlt : n-b<n := by omega
        exact mem_filter.mpr ⟨mem_range.mpr hlt,(Nat.coprime_self_sub_right hbn).mpr hc⟩
    · intro ha
      obtain ⟨hlt,hc⟩ := mem_filter.mp ha
      have hlt' := mem_range.mp hlt
      have hpos : 0<a := by
        by_contra! hz
        have he : a=0 := by omega
        subst a
        have h1 : n=1 := by simpa using hc
        dsimp [n] at h1
        omega
      by_cases hlo : a≤2*k
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hlo⟩,hc⟩)
      · apply mem_union_right _
        apply mem_image.mpr
        have hle : a≤n := by omega
        refine ⟨n-a,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by dsimp [n] at *; omega⟩,
          (Nat.coprime_self_sub_right hle).mpr hc⟩,by omega⟩
  have ht := congrArg Finset.card hcover
  rw [card_union_of_disjoint hd,hc,← Nat.totient_eq_card_coprime n] at ht
  change 2*U.card=n.totient
  omega

theorem folded_nonunit_count (k : ℕ) (hk : 0<k) :
    2*((Icc 1 (2*k)).filter (fun a => ¬ (4*k+1).Coprime a)).card +
      (4*k+1).totient = 4*k := by
  have hu := folded_unit_count k hk
  have h := card_filter_add_card_filter_not
    (s:=Icc 1 (2*k)) (fun a => (4*k+1).Coprime a)
  rw [Nat.card_Icc] at h
  omega

/-- Exact numeric threshold equivalent to the universal one-unit supply
condition: no restriction on the number of distinct prime factors. -/
theorem folded_count_iff_totient (k : ℕ) (hk : 0<k) :
    ((Icc 1 (2*k)).filter (fun a => ¬ (4*k+1).Coprime a)).card ≤ k/2 ↔
      3*k+k%2 ≤ (4*k+1).totient := by
  have h := folded_nonunit_count k hk
  omega

theorem totient_grouping (k : ℕ) (hk : 0<k)
    (h : 3*k+k%2 ≤ (4*k+1).totient)
    (X : Finset ℕ) (hX : X⊆Icc 1 (2*k)) (hcard : X.card=k) :
    Grouping (4*k+1) X (k%2) :=
  universal_grouping_sufficient k ((folded_count_iff_totient k hk).mpr h) X hcard hX

/-- The threshold is also necessary if every k-subset is to admit a
grouping in which each pair contains a unit. This does not say that a
graph outside the threshold cannot factor by other means. -/
theorem universal_grouping_necessary (k : ℕ) (hk : 0<k)
    (H : ∀ X : Finset ℕ, X⊆Icc 1 (2*k) → X.card=k → Grouping (4*k+1) X (k%2)) :
    ((Icc 1 (2*k)).filter (fun a => ¬ (4*k+1).Coprime a)).card ≤ k/2 := by
  classical
  let S := Icc 1 (2*k)
  let N := S.filter (fun a => ¬ (4*k+1).Coprime a)
  by_contra! h
  change k/2 < N.card at h
  have hN : k/2+1≤N.card := by omega
  obtain ⟨A,hAN,hAc⟩ := exists_subset_card_eq hN
  have hAS : A⊆S := hAN.trans (filter_subset _ _)
  have hSc : S.card=2*k := by
    simp only [S,Nat.card_Icc]
    omega
  have hBsize : k-(k/2+1) ≤ (S\A).card := by
    rw [card_sdiff_of_subset hAS,hSc,hAc]
    omega
  obtain ⟨B,hB,hBc⟩ := exists_subset_card_eq hBsize
  let X := A∪B
  have hXS : X⊆S := union_subset hAS (hB.trans sdiff_subset)
  have hd : Disjoint A B := disjoint_left.mpr fun a ha hb => (mem_sdiff.mp (hB hb)).2 ha
  have hXc : X.card=k := by
    rw [show X=A∪B from rfl,card_union_of_disjoint hd,hAc,hBc]
    omega
  have hsub : A⊆X.filter (fun a => ¬ (4*k+1).Coprime a) := by
    intro a ha
    exact mem_filter.mpr ⟨mem_union_left _ ha,(mem_filter.mp (hAN ha)).2⟩
  have hh := count_of_unit_grouping (4*k+1) X k hXc (H X hXS hXc)
  have hc := card_le_card hsub
  omega

theorem universal_grouping_iff_totient (k : ℕ) (hk : 0<k) :
    (∀ X : Finset ℕ, X⊆Icc 1 (2*k) → X.card=k → Grouping (4*k+1) X (k%2)) ↔
      3*k+k%2≤(4*k+1).totient := by
  constructor
  · intro h
    exact (folded_count_iff_totient k hk).mp (universal_grouping_necessary k hk h)
  · intro h X hX hc
    exact totient_grouping k hk h X hX hc

#print axioms folded_unit_count
#print axioms folded_nonunit_count
#print axioms folded_count_iff_totient
#print axioms totient_grouping
#print axioms universal_grouping_necessary
#print axioms universal_grouping_iff_totient
end OneUnitGrouping
