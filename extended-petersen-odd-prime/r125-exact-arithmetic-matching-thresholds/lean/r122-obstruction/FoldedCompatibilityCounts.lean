/- SPDX-License-Identifier: MIT -/
import CompositeSupportBridge
import Mathlib.Data.Nat.Totient
namespace FoldedCompatibilityCounts
open Finset CompositeSupportBridge CompositeFoldedCounts

theorem coprime_reflect {d n x : ℕ} (hd : d ∣ n) (hx : x≤n) :
    d.Coprime (n-x) ↔ d.Coprime x := by
  have hg : d.gcd (n-x) = d.gcd x := by
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      have ha := Nat.dvd_trans (Nat.gcd_dvd_left d (n-x)) hd
      have hb := Nat.dvd_sub ha (Nat.gcd_dvd_right d (n-x))
      simpa only [Nat.sub_sub_self hx] using hb
    · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      exact Nat.dvd_sub (Nat.dvd_trans (Nat.gcd_dvd_left d x) hd) (Nat.gcd_dvd_right d x)
  simp only [Nat.coprime_iff_gcd_eq_one, hg]

theorem full_count {d n : ℕ} (hd : d ∣ n) :
    ((range n).filter (fun a => d.Coprime a)).card = (n/d)*d.totient := by
  by_cases h0 : d=0
  · subst d
    have hn : n=0 := Nat.zero_dvd.mp hd
    simp [hn]
  obtain ⟨q,rfl⟩ := hd
  have hp : Function.Periodic (fun a => d.Coprime a) d := by
    intro a
    exact propext Nat.coprime_add_self_right
  have h := count_periods (fun a => d.Coprime a) d hp q 0
  rw [Nat.count_eq_card_filter_range] at h
  simp only [Nat.add_zero, Nat.count_zero, Nat.add_zero] at h
  rw [Nat.count_eq_card_filter_range] at h
  rw [← Nat.totient_eq_card_coprime] at h
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h0)]
  exact h

theorem folded_count {d m : ℕ} (hd : d ∣ (2*m+1)) (hd1 : 1<d) :
    2 * ((Icc 1 m).filter (fun a => d.Coprime a)).card =
      ((range (2*m+1)).filter (fun a => d.Coprime a)).card := by
  let n := 2*m+1
  let A := (Icc 1 m).filter (fun a => d.Coprime a)
  let B := A.image (fun a => n-a)
  have hB : B.card=A.card := by
    apply card_image_of_injOn
    intro a ha b hb he
    have ha' := (mem_Icc.mp (mem_filter.mp ha).1).2
    have hb' := (mem_Icc.mp (mem_filter.mp hb).1).2
    dsimp [n] at he
    omega
  have hdis : Disjoint A B := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨b,hb,he⟩ := mem_image.mp hb
    have ha' := (mem_Icc.mp (mem_filter.mp ha).1).2
    have hb' := (mem_Icc.mp (mem_filter.mp hb).1).2
    dsimp [n] at he
    omega
  have hun : A∪B = (range n).filter (fun a => d.Coprime a) := by
    ext a
    simp only [mem_union,mem_filter,mem_range]
    constructor
    · rintro (ha|ha)
      · have hh := (mem_Icc.mp (mem_filter.mp ha).1)
        exact ⟨by dsimp [n]; omega, (mem_filter.mp ha).2⟩
      · obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
        have hh := (mem_Icc.mp (mem_filter.mp hb).1)
        exact ⟨by dsimp [n]; omega, (coprime_reflect hd (by omega)).mpr (mem_filter.mp hb).2⟩
    · rintro ⟨ha,hc⟩
      have ha0 : 0<a := by
        by_contra! hh
        have hzero : a=0 := by omega
        subst a
        simp at hc
        omega
      by_cases hm : a ≤ m
      · exact Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨ha0,hm⟩,hc⟩)
      · right
        apply mem_image.mpr
        refine ⟨n-a, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩, (coprime_reflect hd (by omega)).mpr hc⟩, ?_⟩
        · omega
        · dsimp [n] at *
          omega
        · omega
  have hsum := card_union_of_disjoint hdis
  rw [hun,hB] at hsum
  change 2*A.card = _
  exact (by omega : 2*A.card = ((range n).filter (fun a => d.Coprime a)).card)

theorem folded_totient {d m : ℕ} (hd : d ∣ (2*m+1)) (hd1 : 1<d) :
    2 * ((Icc 1 m).filter (fun a => d.Coprime a)).card = ((2*m+1)/d)*d.totient :=
  (folded_count hd hd1).trans (full_count hd)

#print axioms coprime_reflect
#print axioms full_count
#print axioms folded_count
#print axioms folded_totient
end FoldedCompatibilityCounts
