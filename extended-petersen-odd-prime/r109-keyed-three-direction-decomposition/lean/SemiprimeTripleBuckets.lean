/- SPDX-License-Identifier: MIT -/
import ThreePrimeReserveArithmetic

namespace SemiprimeTripleBuckets
open Finset

def threes (X : Finset ℕ) := X.filter (fun a => 3∣a)
def others (X : Finset ℕ) := X.filter (fun a => ¬3∣a)
def units (X : Finset ℕ) (q : ℕ) := (others X).filter (fun a => ¬q∣a)

theorem divisor_count (k p : ℕ) (X : Finset ℕ) (hX : X⊆Icc 1 (2*k)) :
    (X.filter (fun a=>p∣a)).card≤2*k/p := by
  have he : Icc 1 (2*k)=Ioc 0 (2*k) := by ext a; simp [Nat.one_le_iff_ne_zero]
  rw [he] at hX
  exact (card_le_card (filter_subset_filter _ hX)).trans_eq
    (Nat.Ioc_filter_dvd_card_eq_div _ _)

theorem arithmetic_slack (k q a b : ℕ) (hq : 0<q) (hn : 4*k+1=3*q)
    (hcard : a+b=k) (ha : a≤2*k/3) : a+1≤2*b ∧ 2*k/q≤1 := by
  have hmod : k%3=2 := by omega
  constructor
  · omega
  · have h : 2*k/q<2 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
    omega

theorem unit_count (k q : ℕ) (X : Finset ℕ) (hq : 0<q)
    (hn : 4*k+1=3*q) (hX : X⊆Icc 1 (2*k)) (hcard : X.card=k) :
    (others X).card ≤ (units X q).card+1 ∧ (threes X).card+1≤2*(others X).card := by
  have ha := divisor_count k 3 X hX
  have hsum := card_filter_add_card_filter_not (s:=X) (fun a=>3∣a)
  rw [hcard] at hsum
  change (threes X).card+(others X).card=k at hsum
  change (threes X).card≤2*k/3 at ha
  obtain ⟨hs,hqle⟩ := arithmetic_slack k q _ _ hq hn hsum ha
  have hb := divisor_count k q (others X) ((filter_subset _ _).trans hX)
  have hc := card_filter_add_card_filter_not (s:=others X) (fun a=>q∣a)
  change ((others X).filter (fun a=>q∣a)).card+(units X q).card=(others X).card at hc
  exact ⟨by omega,hs⟩

/-- Two disjoint buckets of 3-divisible lengths and one true-unit bucket,
all of size equal to the overload, with equal remaining bucket sizes. -/
theorem overload_buckets (k q : ℕ) (X : Finset ℕ) (hq : 0<q)
    (hn : 4*k+1=3*q) (hX : X⊆Icc 1 (2*k)) (hcard : X.card=k)
    (hover : (others X).card < (threes X).card) :
    ∃ A D U : Finset ℕ,
      A⊆threes X ∧ D⊆threes X\A ∧ U⊆units X q ∧
      A.card=(threes X).card-(others X).card ∧
      D.card=A.card ∧ U.card=A.card ∧
      (threes X\(A∪D)).card=(others X\U).card := by
  classical
  let t := (threes X).card-(others X).card
  obtain ⟨hu,hs⟩ := unit_count k q X hq hn hX hcard
  have htA : t≤(threes X).card := by dsimp [t]; omega
  have htU : t≤(units X q).card := by dsimp [t]; omega
  obtain ⟨A,hA,hAc⟩ := exists_subset_card_eq htA
  have htD : t≤(threes X\A).card := by
    rw [card_sdiff_of_subset hA,hAc]
    dsimp [t]; omega
  obtain ⟨D,hD,hDc⟩ := exists_subset_card_eq htD
  obtain ⟨U,hU,hUc⟩ := exists_subset_card_eq htU
  have hAD : Disjoint A D := by
    apply disjoint_left.mpr
    intro x hx hz
    exact (mem_sdiff.mp (hD hz)).2 hx
  have hADsub : A∪D⊆threes X := union_subset hA (hD.trans sdiff_subset)
  have hUsub : U⊆others X := hU.trans (filter_subset _ _)
  refine ⟨A,D,U,hA,hD,hU,hAc,hDc.trans hAc.symm,hUc.trans hAc.symm,?_⟩
  rw [card_sdiff_of_subset hADsub,card_union_of_disjoint hAD,
    card_sdiff_of_subset hUsub,hAc,hDc,hUc]
  dsimp [t]; omega

#print axioms divisor_count
#print axioms arithmetic_slack
#print axioms unit_count
#print axioms overload_buckets
end SemiprimeTripleBuckets
